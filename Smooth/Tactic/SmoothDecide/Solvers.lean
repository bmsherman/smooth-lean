module

public import Smooth.Lang.Eval
public meta import Smooth.Lang.Eval
public import Smooth.Lang.Elab
public meta import Smooth.Lang.Elab
public import Smooth.Cert.Basic
public meta import Smooth.Cert.Basic
public import Smooth.Cert.Generate
public meta import Smooth.Cert.Generate
public import Smooth.Tactic.Reify
public meta import Smooth.Tactic.Reify
public meta import Smooth.Tactic.Rat
public import Smooth.Tactic.Reflect
public meta import Smooth.Tactic.Reflect
public import Smooth.Lang.Typed
public meta import Smooth.Lang.Typed
public meta import Lean
public meta import Lean.Meta.Native
public meta import Smooth.Tactic.SmoothDecide.TermNorm
public meta import Smooth.Tactic.SmoothDecide.Regularity

/-!
# Escalating Solvers, Diagnostics, and Tactics (`Smooth.Tactic.SmoothDecide.Solvers`)

Escalating `EvalConfig` search, dynamic certificate synthesis, failure diagnostics & bound
suggestions, and the user-facing `smooth_decide`, `smooth_decide!`, `smooth_bound`, and
`#smooth_eval` commands.
-/

namespace Smooth.Tactic

public meta section

open Lean Meta Elab Term Tactic Command
open Smooth Smooth.Lang Smooth.Cert
open FloatLib.Numerics.Interval

/-! ### Escalating Config Search & Verification -/

/-- Default sequence of escalating `EvalConfig`s tested in `MetaM` before running the kernel. -/
def defaultEscalationConfigs (includeHuge : Bool := false) : List EvalConfig :=
  let base : List EvalConfig :=
    [ { prec := 16, quadDepth := 2, quadOrder := 4, optSteps := 2, rootSteps := 12,
        gaussOrder := 4, gaussRadius := 4, gaussDepth := 3, poissonTerms := 16 }
    , { prec := 16, quadDepth := 2, quadOrder := 4, optSteps := 4, rootSteps := 12,
        gaussOrder := 4, gaussRadius := 4, gaussDepth := 3, poissonTerms := 16 }
    , { prec := 16, quadDepth := 2, quadOrder := 4, optSteps := 8, rootSteps := 16,
        gaussOrder := 4, gaussRadius := 4, gaussDepth := 3, poissonTerms := 16 }
    , { prec := 16, quadDepth := 2, quadOrder := 4, optSteps := 16, rootSteps := 16,
        gaussOrder := 6, gaussRadius := 4, gaussDepth := 4, poissonTerms := 16 }
    , { prec := 20, quadDepth := 3, quadOrder := 4, optSteps := 24, rootSteps := 24,
        gaussOrder := 6, gaussRadius := 5, gaussDepth := 4, poissonTerms := 24 }
    , { prec := 24, quadDepth := 2, quadOrder := 4, optSteps := 32, rootSteps := 32,
        gaussOrder := 6, gaussRadius := 6, gaussDepth := 5, poissonTerms := 32 }
    , { prec := 24, quadDepth := 3, quadOrder := 6, optSteps := 32, rootSteps := 32,
        gaussOrder := 6, gaussRadius := 6, gaussDepth := 5, poissonTerms := 32 }
    , { prec := 28, quadDepth := 4, quadOrder := 6, optSteps := 32, rootSteps := 32,
        gaussOrder := 6, gaussDepth := 5, poissonTerms := 48 }
    , { prec := 32, quadDepth := 4, quadOrder := 6, optSteps := 48, rootSteps := 48,
        gaussOrder := 6, gaussDepth := 5, poissonTerms := 48 }
    , { prec := 36, quadDepth := 5, quadOrder := 8, optSteps := 64, rootSteps := 64,
        gaussOrder := 8, gaussDepth := 5, poissonTerms := 64 }
    , { prec := 48, quadDepth := 6, quadOrder := 8, optSteps := 96, rootSteps := 96,
        gaussOrder := 8, gaussDepth := 6, poissonTerms := 96 }
    ]
  if includeHuge then
    base ++ [{ prec := 64, quadDepth := 6, quadOrder := 10, optSteps := 128, rootSteps := 128,
               gaussOrder := 8, gaussRadius := 8, gaussDepth := 6,
               poissonTerms := 128, gammaRadius := 24, gammaDepth := 5 }]
  else base

private def findPassingConfig (configs : List EvalConfig) (mkCheck : Expr → Expr) :
    MetaM (Option (EvalConfig × Expr × Expr)) := do
  for cfg in configs do
    let cfgExpr := mkEvalConfigExpr cfg
    let chkExpr := mkCheck cfgExpr
    if ← evalBoolExpr chkExpr then
      return some (cfg, cfgExpr, chkExpr)
  return none

private def hasNestedIntegral (e : Expr) : Bool :=
  (e.find? fun sub =>
    sub.isAppOfArity ``Term.integral01 2 &&
      (sub.appArg!.find? (·.isConstOf ``Term.integral01)).isSome).isSome

/-- Kernel work for nested quadrature grows quickly with Taylor order and depth, while compiled
    search does not reveal that cost. Automatic search therefore uses these low-order candidates
    for nested integrals. An explicit configuration is always honored. -/
private def nestedIntegralConfigs : List EvalConfig :=
  [ { prec := 16, quadDepth := 2, quadOrder := 1 }
  , { prec := 24, quadDepth := 2, quadOrder := 1 }
  , { prec := 24, quadDepth := 3, quadOrder := 1 }
  , { prec := 24, quadDepth := 2, quadOrder := 2 } ]

private def boundedConfigsFor (term : Expr) (configs : List EvalConfig) : List EvalConfig :=
  if configs.length > 1 && hasNestedIntegral term then nestedIntegralConfigs else configs

private def diagnoseIntervalWith (cfg : EvalConfig) (termExpr : Expr) (isSBool : Bool) :
    MetaM (SInterval × String) := do
  let cfgExpr := mkEvalConfigExpr cfg
  let evalApp := mkApp2 (mkConst (if isSBool then ``evalClosedSBool else ``evalClosed)) cfgExpr termExpr
  let iv ← evalSIntervalExpr evalApp
  return (iv, formatSInterval cfg.prec iv)

private def diagnoseInterval (cfg : EvalConfig) (termExpr : Expr) (isSBool : Bool) : MetaM String :=
  return (← diagnoseIntervalWith cfg termExpr isSBool).2

/-- Finite endpoints of an interval as rationals. -/
private def intervalRats (p : Nat) (I : SInterval) : Option Rat × Option Rat :=
  let ofBound : EBound → Option Rat
    | .finite z => some (BinaryGrid.toRat p z)
    | _ => none
  (ofBound I.lo, ofBound I.hi)

/-- Explain which side of a requested bound the computed enclosure fails to meet. -/
private def boundDiagnosis (p : Nat) (I : SInterval) (qLo? qHi? : Option Rat) : String :=
  let (lo?, hi?) := intervalRats p I
  let below : Bool := match hi?, qLo? with
    | some hi, some qLo => decide (hi < qLo)
    | _, _ => false
  let above : Bool := match lo?, qHi? with
    | some lo, some qHi => decide (qHi < lo)
    | _, _ => false
  if below then
    "\nThe goal appears false: the whole enclosure lies below the requested lower bound."
  else if above then
    "\nThe goal appears false: the whole enclosure lies above the requested upper bound."
  else
    let loBlocked : Bool := match lo?, qLo? with
      | some lo, some qLo => decide (lo < qLo)
      | none, some _ => true
      | _, _ => false
    let hiBlocked : Bool := match hi?, qHi? with
      | some hi, some qHi => decide (qHi < hi)
      | none, some _ => true
      | _, _ => false
    let side :=
      if loBlocked && hiBlocked then "both endpoints"
      else if loBlocked then "the lower endpoint"
      else if hiBlocked then "the upper endpoint"
      else "no endpoint"
    s!"\nBlocking: {side} of the enclosure. Try a larger `prec`, `quadDepth`, or `optSteps`; " ++
      "`smooth_bound?` reports the tightest bound it can prove."

/-! ### Certificate Search Budgets

With explicit options the tactics run one configuration, and that configuration's `optSteps` and
`rootSteps` bound certificate search. The automatic schedule uses the defaults below. -/

private def explicitConfig? : List EvalConfig → Option EvalConfig
  | [cfg] => some cfg
  | _ => none

private def maxCertSteps (configs : List EvalConfig) : Nat :=
  ((explicitConfig? configs).map (·.optSteps)).getD 512

private def rootCertSteps (configs : List EvalConfig) : Nat :=
  ((explicitConfig? configs).map (·.rootSteps)).getD 32

private def firstRootScanDepth (configs : List EvalConfig) : Nat :=
  ((explicitConfig? configs).map (Nat.min 8 ·.rootSteps)).getD 8

/-- Largest derivative order tried when the first derivative of a root function may vanish. -/
private def rootDerivOrderLimit (configs : List EvalConfig) : Nat :=
  ((explicitConfig? configs).map (Nat.min 8 ·.rootSteps)).getD 8

/-! ### Core Tactic Solvers -/

private def trySolveDynamicMax01? (configs : List EvalConfig) (native : Bool)
    (tf : Expr) (qLo qHi : Rat) : MetaM (Option Expr) := do
  let qLoExpr := mkRatExpr qLo
  let qHiExpr := mkRatExpr qHi
  let precs : List Nat :=
    if configs.length == 1 then [(configs.headD {}).prec]
    else [13, 16, 20, 24, 28]
  for p in precs do
    let pLit := mkNatLit p
    let fIApp := mkApp2 (mkConst ``termFunI) pLit tf
    let f1App := mkApp2 (mkConst ``termJet1) pLit tf
    let genApp := mkAppN (mkConst ``Smooth.Cert.genMax01Cert) #[pLit, mkNatLit (maxCertSteps configs), fIApp, f1App]
    if let some cert ← evalOptionMaxCert genApp then
      let certExpr := mkMax01CertExpr cert
      let chkExpr := mkAppN (mkConst ``checkMax01InIcc) #[certExpr, tf, qLoExpr, qHiExpr]
      if ← evalBoolExpr chkExpr then
        let hreg ← proveTermRegular (mkEvalConfigExpr { prec := cert.p }) tf
        let hchk ← mkBoolTrueProof native chkExpr
        return some (mkAppN (mkConst ``mem_Icc_of_checkMax01InIcc)
          #[certExpr, tf, qLoExpr, qHiExpr, hreg, hchk])
  return none

private def trySolveDynamicMin01? (configs : List EvalConfig) (native : Bool)
    (tf : Expr) (qLo qHi : Rat) : MetaM (Option Expr) := do
  let negTf := mkApp (mkConst ``negRealFn) tf
  let nLoExpr := mkRatExpr (-qHi)
  let nHiExpr := mkRatExpr (-qLo)
  let qLoExpr := mkRatExpr qLo
  let qHiExpr := mkRatExpr qHi
  let precs : List Nat :=
    if configs.length == 1 then [(configs.headD {}).prec]
    else [13, 16, 20, 24, 28]
  for p in precs do
    let pLit := mkNatLit p
    let fIApp := mkApp2 (mkConst ``termFunI) pLit negTf
    let f1App := mkApp2 (mkConst ``termJet1) pLit negTf
    let genApp := mkAppN (mkConst ``Smooth.Cert.genMax01Cert) #[pLit, mkNatLit (maxCertSteps configs), fIApp, f1App]
    if let some cert ← evalOptionMaxCert genApp then
      let certExpr := mkMax01CertExpr cert
      let chkExpr := mkAppN (mkConst ``checkMax01InIcc) #[certExpr, negTf, nLoExpr, nHiExpr]
      if ← evalBoolExpr chkExpr then
        let hreg ← proveTermRegular (mkEvalConfigExpr { prec := cert.p }) negTf
        let hchk ← mkBoolTrueProof native chkExpr
        return some (mkAppN (mkConst ``mem_Icc_of_checkMin01InIcc)
          #[certExpr, tf, qLoExpr, qHiExpr, hreg, hchk])
  return none

private def trySolveDynamicFirstRoot? (configs : List EvalConfig) (native : Bool)
    (tf : Expr) (qLo qHi : Rat) : MetaM (Option Expr) := do
  let qLoExpr := mkRatExpr qLo
  let qHiExpr := mkRatExpr qHi
  let precs : List Nat :=
    if configs.length == 1 then [(configs.headD {}).prec]
    else [14, 16, 20, 24, 28]
  for p in precs do
    let pLit := mkNatLit p
    let fIApp := mkApp2 (mkConst ``termFunI) pLit tf
    let dfIApp := mkApp2 (mkConst ``termDerivI) pLit tf
    let genApp := mkAppN (mkConst ``Smooth.Cert.genFirstRootCert)
      #[pLit, mkNatLit (firstRootScanDepth configs), mkNatLit (rootCertSteps configs), fIApp, dfIApp]
    if let some cert ← evalOptionRootCert genApp then
      let certExpr := mkRoot01CertExpr cert
      let chkExpr := mkAppN (mkConst ``checkFirstRootInIcc) #[certExpr, tf, qLoExpr, qHiExpr]
      if ← evalBoolExpr chkExpr then
        let hreg ← proveTermRegular (mkEvalConfigExpr { prec := cert.p }) tf
        let fDen := mkApp4 (mkConst ``Term.denote) mkNilSTy
          (mkApp2 (mkConst ``STy.fn) (mkConst ``STy.real) (mkConst ``STy.real)) tf mkDenoteEnvNil
        let contTy ← do
          let r0 ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Real), some (mkNatLit 0), none]
          let r1 ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Real), some (mkNatLit 1), none]
          let icc ← mkAppM ``Set.Icc #[r0, r1]
          mkAppM ``ContinuousOn #[fDen, icc]
        let contMVar ← mkFreshExprMVar contTy
        dischargeContinuousOnReflective native (mkEvalConfigExpr { prec := cert.p }) tf contMVar.mvarId!
        let hcont ← instantiateMVars contMVar
        let hchk ← mkBoolTrueProof native chkExpr
        return some (mkAppN (mkConst ``mem_Icc_of_checkFirstRootInIcc)
          #[certExpr, tf, qLoExpr, qHiExpr, hreg, hcont, hchk])
  return none

private def solveClosedBound (configs : List EvalConfig) (native : Bool)
    (tx _hx : Expr) (qLo qHi : Rat) (mkTargetProof : Expr → Expr → Expr) : MetaM Expr := do
  let (txWork, hden?) ← match ← normalizeClosedTerm? (mkConst ``STy.real) tx with
    | some (txNorm, hden) => pure (txNorm, some hden)
    | none => pure (tx, none)
  let qLoExpr := mkRatExpr qLo
  let qHiExpr := mkRatExpr qHi
  let wrapMem (hmem : Expr) : MetaM Expr := do
    let hmem' ← match hden? with
      | some hden =>
          let loCast ← mkRatCastReal qLoExpr
          let hiCast ← mkRatCastReal qHiExpr
          pure (mkAppN (mkConst ``mem_Icc_of_denote_eq) #[txWork, tx, loCast, hiCast, hden, hmem])
      | none => pure hmem
    return mkTargetProof (mkProj ``And 0 hmem') (mkProj ``And 1 hmem')
  let txRed := (← instantiateMVars txWork).consumeMData
  let fn := txRed.getAppFn
  let args := txRed.getAppArgs
  if fn.isConstOf ``Term.max01 && args.size == 2 then
    if let some hmem ← trySolveDynamicMax01? configs native args[1]! qLo qHi then
      return ← wrapMem hmem
  else if fn.isConstOf ``Term.min01 && args.size == 2 then
    if let some hmem ← trySolveDynamicMin01? configs native args[1]! qLo qHi then
      return ← wrapMem hmem
  else if fn.isConstOf ``Term.firstRoot && args.size == 2 then
    if let some hmem ← trySolveDynamicFirstRoot? configs native args[1]! qLo qHi then
      return ← wrapMem hmem
  let mkCheck (cfgExpr : Expr) : Expr :=
    mkAppN (mkConst ``checkClosedBound) #[cfgExpr, txWork, qLoExpr, qHiExpr]
  let configs := boundedConfigsFor txWork configs
  let some (_, cfgExpr, chkExpr) ← findPassingConfig configs mkCheck
    | let lastCfg := configs.getLastD {}
      let (iv, ivStr) ← diagnoseIntervalWith lastCfg txWork false
      throwError "smooth_decide failed to certify bound [{ratToDecimalString qLo}, {ratToDecimalString qHi}]; computed enclosure at prec {lastCfg.prec}: {ivStr}{boundDiagnosis lastCfg.prec iv (some qLo) (some qHi)}"
  let hreg ← proveTermRegular cfgExpr txWork native
  let hchk ← mkBoolTrueProof native chkExpr
  let hmem := mkAppN (mkConst ``mem_Icc_of_checkClosedBound) #[cfgExpr, txWork, qLoExpr, qHiExpr, hreg, hchk]
  wrapMem hmem

private def solveClosedLower (configs : List EvalConfig) (native : Bool)
    (tx hx lo : Expr) (qLo : Rat) (hLoEq : Expr) : MetaM Expr := do
  let (txWork, hden?) ← match ← normalizeClosedTerm? (mkConst ``STy.real) tx with
    | some (txNorm, hden) => pure (txNorm, some hden)
    | none => pure (tx, none)
  let qLoExpr := mkRatExpr qLo
  let mkCheck (cfgExpr : Expr) : Expr :=
    mkApp3 (mkConst ``checkClosedLower) cfgExpr txWork qLoExpr
  let configs := boundedConfigsFor txWork configs
  let some (_, cfgExpr, chkExpr) ← findPassingConfig configs mkCheck
    | let lastCfg := configs.getLastD {}
      let (iv, ivStr) ← diagnoseIntervalWith lastCfg txWork false
      throwError "smooth_decide failed to certify lower bound {ratToDecimalString qLo} ≤ ...; computed enclosure at prec {lastCfg.prec}: {ivStr}{boundDiagnosis lastCfg.prec iv (some qLo) none}"
  let hreg ← proveTermRegular cfgExpr txWork native
  let hchk ← mkBoolTrueProof native chkExpr
  let hle := mkAppN (mkConst ``le_of_checkClosedLower) #[cfgExpr, txWork, qLoExpr, hreg, hchk]
  let hx' ← match hden? with
    | some hden => mkEqTrans hden hx
    | none => pure hx
  let x := (← inferType hx).appArg!
  return mkAppN (mkConst ``reify_lower_rat_of_bound) #[txWork, qLoExpr, lo, x, hLoEq, hx', hle]

private def solveClosedUpper (configs : List EvalConfig) (native : Bool)
    (tx hx hi : Expr) (qHi : Rat) (hHiEq : Expr) : MetaM Expr := do
  let (txWork, hden?) ← match ← normalizeClosedTerm? (mkConst ``STy.real) tx with
    | some (txNorm, hden) => pure (txNorm, some hden)
    | none => pure (tx, none)
  let qHiExpr := mkRatExpr qHi
  let mkCheck (cfgExpr : Expr) : Expr :=
    mkApp3 (mkConst ``checkClosedUpper) cfgExpr txWork qHiExpr
  let configs := boundedConfigsFor txWork configs
  let some (_, cfgExpr, chkExpr) ← findPassingConfig configs mkCheck
    | let lastCfg := configs.getLastD {}
      let (iv, ivStr) ← diagnoseIntervalWith lastCfg txWork false
      throwError "smooth_decide failed to certify upper bound ... ≤ {ratToDecimalString qHi}; computed enclosure at prec {lastCfg.prec}: {ivStr}{boundDiagnosis lastCfg.prec iv none (some qHi)}"
  let hreg ← proveTermRegular cfgExpr txWork native
  let hchk ← mkBoolTrueProof native chkExpr
  let hle := mkAppN (mkConst ``le_of_checkClosedUpper) #[cfgExpr, txWork, qHiExpr, hreg, hchk]
  let hx' ← match hden? with
    | some hden => mkEqTrans hden hx
    | none => pure hx
  let x := (← inferType hx).appArg!
  return mkAppN (mkConst ``reify_upper_rat_of_bound) #[txWork, qHiExpr, x, hi, hHiEq, hx', hle]

private def solveClosedSBoolPos (configs : List EvalConfig) (native : Bool)
    (term proof : Expr) : MetaM Expr := do
  let (termWork, hden?) ← match ← normalizeClosedTerm? (mkConst ``STy.sbool) term with
    | some (tNorm, hden) => pure (tNorm, some hden)
    | none => pure (term, none)
  let mkCheck (cfgExpr : Expr) : Expr :=
    mkApp2 (mkConst ``checkClosedSBoolPos) cfgExpr termWork
  let configs := boundedConfigsFor termWork configs
  let some (_, cfgExpr, chkExpr) ← findPassingConfig configs mkCheck
    | let lastCfg := configs.getLastD {}
      let ivStr ← diagnoseInterval lastCfg termWork true
      throwError "smooth_decide failed to certify positivity of smooth boolean; computed enclosure at prec {lastCfg.prec}: {ivStr}"
  let hreg ← proveTermRegular cfgExpr termWork native
  let hchk ← mkBoolTrueProof native chkExpr
  let hpos := mkAppN (mkConst ``pos_of_checkClosedSBoolPos) #[cfgExpr, termWork, hreg, hchk]
  let hpos' := match hden? with
    | some hden => mkAppN (mkConst ``pos_of_denote_eq) #[termWork, term, hden, hpos]
    | none => hpos
  return mkApp proof hpos'

private def floorRatInt (q : Rat) : Int :=
  if q.den == 1 then q.num
  else if q.num ≥ 0 then q.num / q.den
  else -(((q.num.natAbs + q.den - 1) / q.den : Nat) : Int)

private def ceilRatInt (q : Rat) : Int :=
  if q.den == 1 then q.num
  else if q.num ≥ 0 then (((q.num.natAbs + q.den - 1) / q.den : Nat) : Int)
  else -((q.num.natAbs / q.den : Nat) : Int)

private def solveUniqueRoot (configs : List EvalConfig) (native : Bool)
    (info : UniqueRootInfo) (pf : Expr) : MetaM Expr := do
  let (qLo, hLoEq) ← match (info.loRat?, info.loEqProof?) with
    | (some q, some h) => pure (q, h)
    | _ =>
        let some res ← extractRatExpr info.lo
          | throwError "smooth_decide: cannot extract rational lower bound for unique root:{indentExpr info.lo}"
        pure res
  let (qHi, hHiEq) ← match (info.hiRat?, info.hiEqProof?) with
    | (some q, some h) => pure (q, h)
    | _ =>
        let some res ← extractRatExpr info.hi
          | throwError "smooth_decide: cannot extract rational upper bound for unique root:{indentExpr info.hi}"
        pure res
  if qHi < qLo then
    throwError "smooth_decide: empty interval [{qLo}, {qHi}] for unique root"
  let fnTy := mkApp2 (mkConst ``STy.fn) (mkConst ``STy.real) (mkConst ``STy.real)
  let (tfWork, hden?) ← match ← normalizeClosedTerm? fnTy info.fTerm with
    | some (tfNorm, hden) => pure (tfNorm, some hden)
    | none => pure (info.fTerm, none)
  let qLoExpr := mkRatExpr qLo
  let qHiExpr := mkRatExpr qHi
  let loCast ← mkRatCastReal qLoExpr
  let hiCast ← mkRatCastReal qHiExpr
  let precs : List Nat :=
    if configs.length == 1 then [(configs.headD {}).prec]
    else [14, 16, 18, 20, 22, 24, 28, 32]
  let fDen := mkApp4 (mkConst ``Term.denote) mkNilSTy fnTy tfWork mkDenoteEnvNil
  let finish (certPrec : Nat) (mkUnique : Expr → Expr → Expr → Expr → Expr) (chkExpr : Expr) :
      MetaM Expr := do
    let hreg ← proveTermRegular (mkEvalConfigExpr { prec := certPrec }) tfWork
    let iccTy ← mkAppM ``Set.Icc #[loCast, hiCast]
    let contTy ← mkAppM ``ContinuousOn #[fDen, iccTy]
    let contMVar ← mkFreshExprMVar contTy
    dischargeContinuousOnGoal contMVar.mvarId!
    let hcont ← instantiateMVars contMVar
    let iooTy ← mkAppM ``Set.Ioo #[loCast, hiCast]
    let diffTy ← mkAppM ``DifferentiableOn #[mkConst ``Real, fDen, iooTy]
    let diffMVar ← mkFreshExprMVar diffTy
    dischargeDifferentiableOnGoal diffMVar.mvarId!
    let hdiff ← instantiateMVars diffMVar
    let hchk ← mkBoolTrueProof native chkExpr
    let huniqBounds := mkAppN (mkConst ``uniqueRoot_bounds_congr)
      #[fDen, qLoExpr, qHiExpr, info.lo, info.hi, hLoEq, hHiEq, mkUnique hreg hcont hdiff hchk]
    let huniqFinal := match hden? with
      | some hden => mkAppN (mkConst ``uniqueRoot_of_denote_eq)
          #[tfWork, info.fTerm, info.lo, info.hi, hden, huniqBounds]
      | none => huniqBounds
    return mkApp pf huniqFinal
  let gridBounds (p : Nat) : Int × Int × Int × Int :=
    let scale : Rat := ((2 ^ p : Nat) : Rat)
    (ceilRatInt (qLo * scale), floorRatInt (qHi * scale),
      floorRatInt (qLo * scale), ceilRatInt (qHi * scale))
  for p in precs do
    let (gLo, gHi, uLo, uHi) := gridBounds p
    if gLo ≤ gHi then
      let pLit := mkNatLit p
      let fIApp := mkApp2 (mkConst ``termFunI) pLit tfWork
      let dfIApp := mkApp2 (mkConst ``termDerivI) pLit tfWork
      let genApp := mkAppN (mkConst ``Smooth.Cert.genCutRootCert)
        #[pLit, mkNatLit (rootCertSteps configs), fIApp, dfIApp, toExpr gLo, toExpr gHi]
      if let some cert ← evalOptionRootCert genApp then
        let certExpr := mkRoot01CertExpr cert
        let chkExpr := mkAppN (mkConst ``checkUniqueRootInIcc)
          #[certExpr, tfWork, qLoExpr, qHiExpr, toExpr uLo, toExpr uHi]
        if ← evalBoolExpr chkExpr then
          return ← finish cert.p (fun hreg hcont hdiff hchk =>
            mkAppN (mkConst ``uniqueRoot_of_checkUniqueRootInIcc)
              #[certExpr, tfWork, qLoExpr, qHiExpr, toExpr uLo, toExpr uHi,
                hreg, hcont, hdiff, hchk]) chkExpr
  -- The first derivative may vanish: use a weak sign for `f'` and a strict higher derivative.
  for p in precs do
    let (gLo, gHi, uLo, uHi) := gridBounds p
    if gLo ≤ gHi then
      let genApp := mkAppN (mkConst ``genUniqueRootOrderCert)
        #[mkNatLit p, mkNatLit (rootCertSteps configs), tfWork, toExpr gLo, toExpr gHi,
          toExpr uLo, toExpr uHi]
      if let some cert ← evalOptionRootCert genApp then
        let certExpr := mkRoot01CertExpr cert
        for k in List.range' 2 (rootDerivOrderLimit configs - 1) do
          let args := #[certExpr, mkNatLit k, tfWork, qLoExpr, qHiExpr, toExpr uLo, toExpr uHi]
          let chkExpr := mkAppN (mkConst ``checkUniqueRootByOrderInIcc) args
          if ← evalBoolExpr chkExpr then
            return ← finish cert.p (fun hreg hcont hdiff hchk =>
              mkAppN (mkConst ``uniqueRoot_of_checkUniqueRootByOrderInIcc)
                (args ++ #[hreg, hcont, hdiff, hchk])) chkExpr
  throwError "smooth_decide failed to synthesize unique-root certificate on [{ratToDecimalString qLo}, {ratToDecimalString qHi}]"

private def tryMatchSingleSideLe? (P : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr P with
  | LE.le α _ a b =>
      if ← isDefEq α (mkConst ``Real) then return some (a, b) else return none
  | GE.ge α _ a b =>
      if ← isDefEq α (mkConst ``Real) then return some (b, a) else return none
  | _ => return none

private def trySolveSpecialProp? (configs : List EvalConfig) (native : Bool) (P : Expr) :
    MetaM (Option Expr) := do
  match_expr P with
  | Membership.mem _ _ _ s x =>
      match_expr s with
      | Set.Ioo _ _ lo hi =>
          let (tlo, hlo) ← reifyRealExpr [] mkDenoteEnvNil lo
          let (tx, hx) ← reifyRealExpr [] mkDenoteEnvNil x
          let (thi, hhi) ← reifyRealExpr [] mkDenoteEnvNil hi
          let lt1 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tlo tx
          let lt2 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tx thi
          let term := mkApp3 (mkConst ``Term.sAnd) mkNilSTy lt1 lt2
          let pf := mkAppN (mkConst ``reify_mem_Ioo_of_pos)
            #[mkNilSTy, mkDenoteEnvNil, tlo, tx, thi, lo, x, hi, hlo, hx, hhi]
          return some (← solveClosedSBoolPos configs native term pf)
      | Set.Ioc _ _ lo hi =>
          let (tlo, hlo) ← reifyRealExpr [] mkDenoteEnvNil lo
          let (tx, hx) ← reifyRealExpr [] mkDenoteEnvNil x
          let (thi, hhi) ← reifyRealExpr [] mkDenoteEnvNil hi
          let lt1 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tlo tx
          let lt2 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tx thi
          let term := mkApp3 (mkConst ``Term.sAnd) mkNilSTy lt1 lt2
          let pf := mkAppN (mkConst ``reify_mem_Ioc_of_pos)
            #[mkNilSTy, mkDenoteEnvNil, tlo, tx, thi, lo, x, hi, hlo, hx, hhi]
          return some (← solveClosedSBoolPos configs native term pf)
      | Set.Ico _ _ lo hi =>
          let (tlo, hlo) ← reifyRealExpr [] mkDenoteEnvNil lo
          let (tx, hx) ← reifyRealExpr [] mkDenoteEnvNil x
          let (thi, hhi) ← reifyRealExpr [] mkDenoteEnvNil hi
          let lt1 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tlo tx
          let lt2 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tx thi
          let term := mkApp3 (mkConst ``Term.sAnd) mkNilSTy lt1 lt2
          let pf := mkAppN (mkConst ``reify_mem_Ico_of_pos)
            #[mkNilSTy, mkDenoteEnvNil, tlo, tx, thi, lo, x, hi, hlo, hx, hhi]
          return some (← solveClosedSBoolPos configs native term pf)
      | _ => return none
  | Ne α a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let (ta, ha) ← reifyRealExpr [] mkDenoteEnvNil a
      let (tb, hb) ← reifyRealExpr [] mkDenoteEnvNil b
      let lt1 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy ta tb
      let lt2 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tb ta
      let term := mkApp3 (mkConst ``Term.sOr) mkNilSTy lt1 lt2
      let pf := mkAppN (mkConst ``reify_ne_of_pos) #[mkNilSTy, mkDenoteEnvNil, ta, tb, a, b, ha, hb]
      return some (← solveClosedSBoolPos configs native term pf)
  | _ => return none

/-- Solve a bound goal (`x ∈ Set.Icc lo hi`, `lo ≤ x ∧ x ≤ hi`, `lo ≤ x`, `x ≤ hi`, etc.). -/
def smoothBoundCore (configs : List EvalConfig) (native : Bool) (P : Expr) : MetaM Expr := do
  let P := (← instantiateMVars P).consumeMData
  -- 1. One-sided bounds: `lo ≤ x` or `x ≤ hi` (or `≥`)
  if let some (a, b) ← tryMatchSingleSideLe? P then
    if let some (qLo, hLoEq) ← extractRatExpr a then
      if (← extractRatExpr b).isNone then
        let (tb, hb) ← reifyRealExpr [] mkDenoteEnvNil b
        return ← solveClosedLower configs native tb hb a qLo hLoEq
    if let some (qHi, hHiEq) ← extractRatExpr b then
      let (ta, ha) ← reifyRealExpr [] mkDenoteEnvNil a
      return ← solveClosedUpper configs native ta ha b qHi hHiEq
    if let some (qLo, hLoEq) ← extractRatExpr a then
      let (tb, hb) ← reifyRealExpr [] mkDenoteEnvNil b
      return ← solveClosedLower configs native tb hb a qLo hLoEq
    let res ← reifySBoolExpr [] mkDenoteEnvNil P
    return ← solveClosedSBoolPos configs native res.term res.proof
  -- 2. Two-sided `Set.Icc` / `lo ≤ x ∧ x ≤ hi`
  let gr ← reifyPropGoal P
  if gr.kind == .realIcc then
    if let (some qLo, some qHi) := (gr.loRat?, gr.hiRat?) then
      return ← solveClosedBound configs native gr.term gr.proof qLo qHi
        (fun hlo hhi => mkApp2 gr.proof hlo hhi)
    if let (some loExpr, some hiExpr) := (gr.lo?, gr.hi?) then
      if let (some (qLo, hLoEq), some (qHi, hHiEq)) ←
          pure (← extractRatExpr loExpr, ← extractRatExpr hiExpr) then
        return ← solveClosedBound configs native gr.term gr.proof qLo qHi fun hlo hhi =>
          let val := mkApp4 (mkConst ``Term.denote) mkNilSTy (mkConst ``STy.real) gr.term mkDenoteEnvNil
          let hlo' := mkAppN (mkConst ``reify_rat_le_of_eq) #[mkRatExpr qLo, loExpr, val, hLoEq, hlo]
          let hhi' := mkAppN (mkConst ``reify_le_rat_of_eq) #[mkRatExpr qHi, hiExpr, val, hHiEq, hhi]
          mkApp2 gr.proof hlo' hhi'
    let res ← reifySBoolExpr [] mkDenoteEnvNil P
    return ← solveClosedSBoolPos configs native res.term res.proof
  -- 3. Swapped conjunction `x ≤ hi ∧ lo ≤ x`
  match_expr P with
  | And p1 p2 =>
      if let (some (x1, hi), some (lo, x2)) := (← tryMatchSingleSideLe? p1, ← tryMatchSingleSideLe? p2) then
        if ← isDefEq x1 x2 then
          let (tx, hx) ← reifyRealExpr [] mkDenoteEnvNil x1
          if let (some (qLo, hLoEq), some (qHi, hHiEq)) := (← extractRatExpr lo, ← extractRatExpr hi) then
            return ← solveClosedBound configs native tx hx qLo qHi fun hlo hhi =>
              let hp1 := mkAppN (mkConst ``reify_upper_rat_of_bound) #[tx, mkRatExpr qHi, x1, hi, hHiEq, hx, hhi]
              let hp2 := mkAppN (mkConst ``reify_lower_rat_of_bound) #[tx, mkRatExpr qLo, lo, x1, hLoEq, hx, hlo]
              mkAppN (mkConst ``And.intro) #[p1, p2, hp1, hp2]
          let res ← reifySBoolExpr [] mkDenoteEnvNil P
          return ← solveClosedSBoolPos configs native res.term res.proof
  | _ => pure Unit.unit
  throwError "smooth_bound: expected a bound goal (x ∈ Set.Icc lo hi, lo ≤ x ∧ x ≤ hi, lo ≤ x, or x ≤ hi), got{indentExpr P}"

/-- Main solver for `smooth_decide` and `smooth_decide!`. -/
def smoothDecideCore (configs : List EvalConfig) (native : Bool) (P : Expr) : MetaM Expr := do
  let P := (← instantiateMVars P).consumeMData
  -- 1. Check one-sided bounds first (allows boundary equality via checkLowerRat / checkUpperRat)
  if let some (a, b) ← tryMatchSingleSideLe? P then
    if let some (qLo, hLoEq) ← extractRatExpr a then
      if (← extractRatExpr b).isNone then
        let (tb, hb) ← reifyRealExpr [] mkDenoteEnvNil b
        return ← solveClosedLower configs native tb hb a qLo hLoEq
    if let some (qHi, hHiEq) ← extractRatExpr b then
      let (ta, ha) ← reifyRealExpr [] mkDenoteEnvNil a
      return ← solveClosedUpper configs native ta ha b qHi hHiEq
    if let some (qLo, hLoEq) ← extractRatExpr a then
      let (tb, hb) ← reifyRealExpr [] mkDenoteEnvNil b
      return ← solveClosedLower configs native tb hb a qLo hLoEq
  -- 2. Check open/half-open intervals and `≠`
  if let some pf ← trySolveSpecialProp? configs native P then
    return pf
  -- 3. General reification via `reifyPropGoal`
  let gr ← reifyPropGoal P
  match gr.kind with
  | .realIcc =>
      if let (some qLo, some qHi) := (gr.loRat?, gr.hiRat?) then
        return ← solveClosedBound configs native gr.term gr.proof qLo qHi
          (fun hlo hhi => mkApp2 gr.proof hlo hhi)
      if let (some loExpr, some hiExpr) := (gr.lo?, gr.hi?) then
        if let (some (qLo, hLoEq), some (qHi, hHiEq)) ←
            pure (← extractRatExpr loExpr, ← extractRatExpr hiExpr) then
          return ← solveClosedBound configs native gr.term gr.proof qLo qHi fun hlo hhi =>
            let val := mkApp4 (mkConst ``Term.denote) mkNilSTy (mkConst ``STy.real) gr.term mkDenoteEnvNil
            let hlo' := mkAppN (mkConst ``reify_rat_le_of_eq) #[mkRatExpr qLo, loExpr, val, hLoEq, hlo]
            let hhi' := mkAppN (mkConst ``reify_le_rat_of_eq) #[mkRatExpr qHi, hiExpr, val, hHiEq, hhi]
            mkApp2 gr.proof hlo' hhi'
      let res ← reifySBoolExpr [] mkDenoteEnvNil P
      return ← solveClosedSBoolPos configs native res.term res.proof
  | .uniqueRoot =>
      let some info := gr.uniqueRoot?
        | throwError "smooth_decide: internal error missing UniqueRootInfo"
      return ← solveUniqueRoot configs native info gr.proof
  | _ =>
      return ← solveClosedSBoolPos configs native gr.term gr.proof

/-! ### Failure Diagnostics and Bound Suggestions -/

/-- For `∀ x ∈ Set.Icc a b, Q x`, search a dyadic grid for a point where the evaluator certifies
    that `Q` has a negative score. This is a diagnostic, not a proof that the goal is false. -/
private def findCounterexample? (P : Expr) : MetaM (Option Rat) := do
  let .forallE _ dom body _ := P | return none
  unless dom.isConstOf ``Real do return none
  let .forallE _ mem Q _ := body | return none
  unless mem.isAppOf ``Membership.mem && mem.getAppNumArgs ≥ 2 do return none
  let setE := mem.appFn!.appArg!
  unless setE.isAppOfArity ``Set.Icc 4 && !setE.hasLooseBVars do return none
  if Q.hasLooseBVar 0 then return none
  let some (qa, _) ← extractRatExpr setE.appFn!.appArg! | return none
  let some (qb, _) ← extractRatExpr setE.appArg! | return none
  let Q' := Q.lowerLooseBVars 1 1
  let cells : Nat := 32
  let cfgExpr := mkEvalConfigExpr { prec := 24 }
  for i in [0:cells + 1] do
    let q : Rat := qa + (qb - qa) * ((i : Rat) / (cells : Rat))
    let x ← mkRatCastReal (mkRatExpr q)
    let found ← (do
      let res ← reifySBoolExpr [] mkDenoteEnvNil (Q'.instantiate1 x)
      let iv ← evalSIntervalExpr (mkApp2 (mkConst ``evalClosedSBool) cfgExpr res.term)
      pure (!iv.isEmpty && iv.isNeg)) <|> pure false
    if found then return some q
  return none

/-- A note explaining whether a failed goal appears false. -/
private def refutationNote (P : Expr) : MetaM String := do
  let P := (← instantiateMVars P).consumeMData
  if let some q ← findCounterexample? P then
    return s!"\nCounterexample candidate: x = {ratToDecimalString q 12} " ++
      "(the evaluator gives the body a negative score there)."
  let negative ← (do
    let gr ← reifyPropGoal P
    if gr.kind == .realIcc || gr.kind == .uniqueRoot then return false
    let cfgExpr := mkEvalConfigExpr { prec := 24 }
    let iv ← evalSIntervalExpr (mkApp2 (mkConst ``evalClosedSBool) cfgExpr gr.term)
    pure (!iv.isEmpty && iv.isNeg)) <|> pure false
  return if negative then "\nThe goal appears false: its smooth Boolean score is negative." else ""

/-- Run a solver, adding a refutation diagnostic to any failure. -/
private def withRefutationNote (P : Expr) (solve : MetaM Expr) : MetaM Expr := do
  try solve
  catch ex =>
    let original ← ex.toMessageData.toString
    if (original.splitOn "appears false").length > 1 then throw ex
    let note ← (refutationNote P) <|> pure ""
    if note.isEmpty then throw ex
    throwError "{ex.toMessageData}{note}"

private def decimalFloor (d : Nat) (q : Rat) : Rat :=
  (floorRatInt (q * ((10 ^ d : Nat) : Rat)) : Rat) / ((10 ^ d : Nat) : Rat)

private def decimalCeil (d : Nat) (q : Rat) : Rat :=
  (ceilRatInt (q * ((10 ^ d : Nat) : Rat)) : Rat) / ((10 ^ d : Nat) : Rat)

/-- The narrowest finite enclosure over the candidate configurations. -/
private def bestEnclosure (configs : List EvalConfig) (term : Expr) : MetaM (Option (Rat × Rat)) := do
  let mut best : Option (Rat × Rat) := none
  for cfg in boundedConfigsFor term configs do
    let iv ← evalSIntervalExpr (mkApp2 (mkConst ``evalClosed) (mkEvalConfigExpr cfg) term)
    if iv.isEmpty then continue
    if let (some lo, some hi) := intervalRats cfg.prec iv then
      match best with
      | some (bLo, bHi) => if hi - lo < bHi - bLo then best := some (lo, hi)
      | none => best := some (lo, hi)
  return best

/-- The tightest decimal bound on a closed real term that passes the kernel, with its digits. -/
private def tightestProvedBound (configs : List EvalConfig) (term proof : Expr) :
    MetaM (Option (Rat × Rat × Nat)) := do
  let termWork ← match ← normalizeClosedTerm? (mkConst ``STy.real) term with
    | some (tNorm, _) => pure tNorm
    | none => pure term
  let some (lo, hi) ← bestEnclosure configs termWork | return none
  let width := hi - lo
  let mut digits : Nat := 0
  while digits < 30 && width * ((10 ^ (digits + 1) : Nat) : Rat) ≤ 1 do
    digits := digits + 1
  for offset in [0:digits + 1] do
    let d := digits - offset
    let qLo := decimalFloor d lo
    let qHi := decimalCeil d hi
    let passed ← withoutModifyingEnv do
      try
        discard <| solveClosedBound configs false term proof qLo qHi (fun hlo _ => hlo)
        pure true
      catch _ => pure false
    if passed then return some (qLo, qHi, d)
  return none

/-- The closed real expression a bound goal constrains. -/
private def boundGoalTerm? (P : Expr) : MetaM (Option (Expr × Expr)) := do
  let P := (← instantiateMVars P).consumeMData
  if let some (a, b) ← tryMatchSingleSideLe? P then
    let target := if (← extractRatExpr a).isSome then b else a
    return some (← reifyRealExpr [] mkDenoteEnvNil target)
  let gr ← reifyPropGoal P
  if gr.kind == .realIcc then return some (gr.term, gr.proof)
  return none

private def boundSuggestion (configs : List EvalConfig) (term proof : Expr) : MetaM String := do
  match ← tightestProvedBound configs term proof with
  | some (qLo, qHi, d) =>
      return s!"Tightest kernel-checked decimal bound: " ++
        s!"Set.Icc ({ratToDecimalString qLo d} : ℝ) {ratToDecimalString qHi d}"
  | none => return "No finite kernel-checked bound was found."

/-! ### User-Facing Tactics & Command -/

declare_config_elab elabEvalConfig Smooth.Lang.EvalConfig

private def elabEvalConfigInTerm (cfgStx : TSyntax ``Lean.Parser.Tactic.optConfig) :
    TermElabM EvalConfig := do
  let ref ← IO.mkRef ({} : EvalConfig)
  let dummyMVar ← mkFreshExprMVar none
  discard <| Lean.Elab.Tactic.run dummyMVar.mvarId! do
    ref.set (← elabEvalConfig cfgStx)
  ref.get

private def resolveConfigs (cfgStx : TSyntax ``Lean.Parser.Tactic.optConfig)
    (includeHuge : Bool := false) : TacticM (List EvalConfig) := do
  let hasUserArgs := !cfgStx.raw.getArgs.all (·.getArgs.isEmpty)
  if hasUserArgs then
    let cfg ← elabEvalConfig cfgStx
    return [cfg]
  else
    return defaultEscalationConfigs includeHuge

/-- Prove real-analysis inequalities, interval bounds, calculus/integral enclosures, unique roots,
    extrema, expectations, and compact quantified propositions by kernel-checked interval/Taylor-jet
    reflection.

    Supports optional configuration overrides such as
    `smooth_decide (prec := 32) (quadDepth := 5) (quadOrder := 6) (optSteps := 64)`. -/
syntax (name := smoothDecideTactic) "smooth_decide" Lean.Parser.Tactic.optConfig : tactic

/-- Native-compiled variant of `smooth_decide` using `native_decide` (`Lean.ofReduceBool`) for
    heavy numerical workloads. -/
syntax (name := smoothDecideBangTactic) "smooth_decide!" Lean.Parser.Tactic.optConfig : tactic

/-- Specialized tactic for proving real interval bounds (`x ∈ Set.Icc lo hi`, `lo ≤ x ∧ x ≤ hi`,
    `lo ≤ x`, `x ≤ hi`) by kernel-checked interval reflection. -/
syntax (name := smoothBoundTactic) "smooth_bound" Lean.Parser.Tactic.optConfig : tactic

/-- Prove a bound goal as `smooth_bound` does, then report the tightest decimal bound on the same
    expression that the kernel accepts. -/
syntax (name := smoothBoundSuggestTactic) "smooth_bound?" Lean.Parser.Tactic.optConfig : tactic

/-- Report the tightest kernel-checked decimal enclosure of a closed real expression. -/
syntax (name := smoothBoundCmd) "#smooth_bound " Lean.Parser.Tactic.optConfig term : command

/-- Evaluate a closed `Smooth.Lang.Term [] .real` or `Term [] .sbool` (for instance
    `#smooth_eval smooth[ sqrt 2 ]`) and log the computed interval. The enclosure guarantee
    of `eval_sound` requires regularity proofs, which this command does not check. -/
syntax (name := smoothEvalCmd) "#smooth_eval " Lean.Parser.Tactic.optConfig term : command

elab_rules : tactic
  | `(tactic| smooth_decide $cfgStx:optConfig) => withMainContext do
      let configs ← resolveConfigs cfgStx (includeHuge := false)
      closeMainGoalUsing `smooth_decide fun goal _ =>
        withRefutationNote goal (smoothDecideCore configs false goal)

elab_rules : tactic
  | `(tactic| smooth_decide! $cfgStx:optConfig) => withMainContext do
      let configs ← resolveConfigs cfgStx (includeHuge := true)
      closeMainGoalUsing `smooth_decide! fun goal _ =>
        withRefutationNote goal (smoothDecideCore configs true goal)

elab_rules : tactic
  | `(tactic| smooth_bound $cfgStx:optConfig) => withMainContext do
      let configs ← resolveConfigs cfgStx (includeHuge := false)
      closeMainGoalUsing `smooth_bound fun goal _ =>
        withRefutationNote goal (smoothBoundCore configs false goal)

elab_rules : tactic
  | `(tactic| smooth_bound? $cfgStx:optConfig) => withMainContext do
      let configs ← resolveConfigs cfgStx (includeHuge := false)
      let goal ← getMainTarget
      if let some (term, proof) ← boundGoalTerm? goal then
        logInfo (← boundSuggestion configs term proof)
      closeMainGoalUsing `smooth_bound? fun goal _ =>
        withRefutationNote goal (smoothBoundCore configs false goal)

elab_rules : command
  | `(command| #smooth_bound $cfgStx:optConfig $eStx:term) => liftTermElabM do
      let hasUserArgs := !cfgStx.raw.getArgs.all (·.getArgs.isEmpty)
      let configs : List EvalConfig ←
        if hasUserArgs then pure [← elabEvalConfigInTerm cfgStx]
        else pure (defaultEscalationConfigs false)
      let e ← Term.elabTermEnsuringType eStx (mkConst ``Real)
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      let (term, proof) ← reifyRealExpr [] mkDenoteEnvNil e
      logInfo (← boundSuggestion configs term proof)

elab_rules : command
  | `(command| #smooth_eval $cfgStx:optConfig $tStx:term) => liftTermElabM do
      let hasUserArgs := !cfgStx.raw.getArgs.all (·.getArgs.isEmpty)
      let cfg : EvalConfig ← if hasUserArgs then elabEvalConfigInTerm cfgStx else pure {}
      let tm ← Term.elabTerm tStx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let tm ← instantiateMVars tm
      let tmTy ← whnf (← inferType tm)
      let realTermTy := mkApp2 (mkConst ``Smooth.Lang.Term) mkNilSTy (mkConst ``STy.real)
      let sboolTermTy := mkApp2 (mkConst ``Smooth.Lang.Term) mkNilSTy (mkConst ``STy.sbool)
      let isReal ← isDefEq tmTy realTermTy
      unless isReal || (← isDefEq tmTy sboolTermTy) do
        throwError "#smooth_eval: expected a closed `Term [] .real` or `Term [] .sbool`, got{indentExpr tmTy}"
      let cfgExpr := mkEvalConfigExpr cfg
      let tmEval ← expandTermToConstructors tm
      let evaluator := if isReal then ``evalClosed else ``evalClosedSBool
      let iv ← evalSIntervalExpr (mkApp2 (mkConst evaluator) cfgExpr tmEval)
      let result := s!"#smooth_eval (prec := {cfg.prec}): computed interval {formatSInterval cfg.prec iv} (regularity unchecked)"
      if isReal then
        logInfo result
      else
        let status :=
          if iv.isEmpty then "empty"
          else if iv.isPos then "positive"
          else if iv.isNeg then "negative"
          else "undetermined (contains 0)"
        logInfo m!"{result} [sbool score: {status}]"


end

end Smooth.Tactic
