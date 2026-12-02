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

/-!
# Automated Regularity Proof Synthesis (`Smooth.Tactic.SmoothDecide.Regularity`)

Automatic synthesis of `TermRegular` proofs via the fast `IsPureTerm` path, reflective jet
covers, Mathlib `fun_prop`/`continuity`, and structural recursion over `Smooth.Lang.Term`.
-/

namespace Smooth.Tactic

public meta section

open Lean Meta Elab Term Tactic Command
open Smooth Smooth.Lang Smooth.Cert
open FloatLib.Numerics.Interval

private def runTacticSyntaxOnMVar (mvar : MVarId) (tac : Syntax) : MetaM (List MVarId) :=
  Term.TermElabM.run' <| Term.withoutErrToSorry <|
    Lean.Elab.Tactic.run mvar (Lean.Elab.Tactic.evalTactic tac)

private def tryEvalTacticOnMVar (mvar : MVarId) (tac : Syntax) : MetaM Bool := do
  let saved ← saveState
  let oldMsgs ← Core.getMessageLog
  Core.setMessageLog {}
  try
    let goals ← runTacticSyntaxOnMVar mvar tac
    let newMsgs ← Core.getMessageLog
    if goals.isEmpty && !newMsgs.hasErrors then
      Core.setMessageLog (oldMsgs ++ newMsgs)
      return true
    restoreState saved
    Core.setMessageLog oldMsgs
    return false
  catch _ =>
    restoreState saved
    Core.setMessageLog oldMsgs
    return false

private def hasParamContOp (e : Expr) : Bool :=
  (e.find? fun sub =>
    sub.isConstOf ``sSup || sub.isConstOf ``sInf || sub.isConstOf ``intervalIntegral).isSome

private partial def dischargeContinuousOnStep (g : MVarId) : MetaM Unit := do
  let gType ← instantiateMVars (← g.getType)
  let tac ← `(tactic|
      (try dsimp only);
      first
      | fun_prop
      | fun_prop (disch := (try intro _ hx; try simp only [Set.mem_prod, Set.mem_Icc] at hx); (try norm_num at *); first | positivity | linarith | nlinarith)
      | fun_prop [Smooth.Tactic.continuousOn_erf_denote])
  if ← tryEvalTacticOnMVar g tac.raw then
    return
  if !hasParamContOp gType then
    if ← tryEvalTacticOnMVar g (← `(tactic| continuity)).raw then
      return
    throwError "dischargeContinuousOnStep failed:{indentExpr gType}"
  for lemmaName in [``continuousOn_sInf01_param, ``continuousOn_sSup01_param, ``continuousOn_integral01_param] do
    let savedLoop ← saveState
    try
      let lemmaExpr ← mkConstWithFreshMVarLevels lemmaName
      let subgoals ← g.apply lemmaExpr
      for sg in subgoals do
        dischargeContinuousOnStep sg
      return
    catch _ =>
      restoreState savedLoop
  for wrapper in [``ContinuousOn.neg, ``ContinuousOn.add, ``ContinuousOn.sub,
      ``ContinuousOn.mul, ``ContinuousOn.inf, ``ContinuousOn.sup] do
    let savedWrap ← saveState
    try
      let lemmaExpr ← mkConstWithFreshMVarLevels wrapper
      let subgoals ← g.apply lemmaExpr
      for sg in subgoals do
        dischargeContinuousOnStep sg
      return
    catch _ =>
      restoreState savedWrap
  for contName in [``Real.continuous_sqrt, ``Real.continuous_sin, ``Real.continuous_cos,
      ``Real.continuous_exp, ``continuous_abs] do
    let savedCont ← saveState
    try
      let contExpr ← mkConstWithFreshMVarLevels contName
      let lemmaExpr ← mkAppM ``Continuous.comp_continuousOn #[contExpr]
      let subgoals ← g.apply lemmaExpr
      for sg in subgoals do
        dischargeContinuousOnStep sg
      return
    catch _ =>
      restoreState savedCont
  let savedMin ← saveState
  try
    let tacMin ← `(tactic| refine Continuous.comp_continuousOn (Continuous.min continuous_fst continuous_snd) (.prodMk ?_ ?_))
    let subgoals ← runTacticSyntaxOnMVar g tacMin.raw
    for sg in subgoals do
      dischargeContinuousOnStep sg
    return
  catch _ =>
    restoreState savedMin
  let savedMax ← saveState
  try
    let tacMax ← `(tactic| refine Continuous.comp_continuousOn (Continuous.max continuous_fst continuous_snd) (.prodMk ?_ ?_))
    let subgoals ← runTacticSyntaxOnMVar g tacMax.raw
    for sg in subgoals do
      dischargeContinuousOnStep sg
    return
  catch _ =>
    restoreState savedMax
  throwError "dischargeContinuousOnStep failed:{indentExpr gType}"

partial def dischargeContinuousOnGoal (mvar : MVarId) : MetaM Unit := do
  let saved ← saveState
  try
    let simpTac ← `(tactic|
      (try simp only [
        Smooth.Lang.Term.denote,
        Smooth.Lang.UnaryOp.denote,
        Smooth.Lang.BinaryOp.denote,
        Smooth.Lang.DenoteEnv.lookup,
        Smooth.Lang.denote_wk,
        Smooth.Lang.DenoteEnv.wk,
        Smooth.Lang.denote_wkClosed,
        Smooth.Tactic.ratCast_mkRat,
        Int.ofNat_eq_natCast,
        Int.negSucc_eq,
        Int.cast_neg,
        Int.cast_add,
        Int.cast_one,
        Int.cast_natCast,
        Nat.cast_ofNat,
        Function.comp_apply
      ]))
    let goals ← runTacticSyntaxOnMVar mvar simpTac.raw
    for g in goals do
      dischargeContinuousOnStep g
    return
  catch _ =>
    restoreState saved
  throwError "proveTermRegular: failed to discharge ContinuousOn side condition:{indentExpr (← mvar.getType)}"

def dischargeDifferentiableOnGoal (mvar : MVarId) : MetaM Unit := do
  let tac ← `(tactic|
      (try simp only [
        Smooth.Lang.Term.denote,
        Smooth.Lang.UnaryOp.denote,
        Smooth.Lang.BinaryOp.denote,
        Smooth.Lang.DenoteEnv.lookup,
        Smooth.Lang.denote_wk,
        Smooth.Lang.DenoteEnv.wk,
        Smooth.Lang.denote_wkClosed,
        Smooth.Tactic.ratCast_mkRat,
        Function.comp_apply
      ]);
      first
      | fun_prop
      | fun_prop (disch := (try intro _ hx; try simp only [Set.mem_Ioo] at hx); (try norm_num at *); first | positivity | linarith | nlinarith))
  if ← tryEvalTacticOnMVar mvar tac.raw then
    return
  throwError "proveTermRegular: failed to discharge DifferentiableOn side condition:{indentExpr (← mvar.getType)}"

private def dischargeMonoOrAntiOnGoal (mvar : MVarId) : MetaM Unit := do
  let tacMono ← `(tactic|
      (try simp only [
        Smooth.Lang.Term.denote,
        Smooth.Lang.UnaryOp.denote,
        Smooth.Lang.BinaryOp.denote,
        Smooth.Lang.DenoteEnv.lookup,
        Smooth.Lang.denote_wk,
        Smooth.Lang.DenoteEnv.wk,
        Smooth.Lang.denote_wkClosed,
        Smooth.Tactic.ratCast_mkRat,
        Function.comp_apply
      ]);
      left;
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) <;>
        first
        | fun_prop
        | fun_prop (disch := (try intro _ hx; try simp only [Set.mem_Icc, interior_Icc, Set.mem_Ioo] at hx); (try norm_num at *); first | positivity | linarith | nlinarith)
        | (intro x hx; simp only [interior_Icc, Set.mem_Ioo] at hx; (try rw [deriv_sub] <;> try fun_prop); (try simp); (try norm_num at *); first | positivity | linarith [Real.neg_one_le_sin x, Real.sin_le_one x, Real.neg_one_le_cos x, Real.cos_le_one x]))
  if ← tryEvalTacticOnMVar mvar tacMono.raw then
    return
  let tacAnti ← `(tactic|
      (try simp only [
        Smooth.Lang.Term.denote,
        Smooth.Lang.UnaryOp.denote,
        Smooth.Lang.BinaryOp.denote,
        Smooth.Lang.DenoteEnv.lookup,
        Smooth.Lang.denote_wk,
        Smooth.Lang.DenoteEnv.wk,
        Smooth.Lang.denote_wkClosed,
        Smooth.Tactic.ratCast_mkRat,
        Function.comp_apply
      ]);
      right;
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) <;>
        first
        | fun_prop
        | fun_prop (disch := (try intro _ hx; try simp only [Set.mem_Icc, interior_Icc, Set.mem_Ioo] at hx); (try norm_num at *); first | positivity | linarith | nlinarith)
        | (intro x hx; simp only [interior_Icc, Set.mem_Ioo] at hx; (try rw [deriv_sub] <;> try fun_prop); (try simp); (try norm_num at *); linarith [Real.neg_one_le_sin x, Real.sin_le_one x, Real.neg_one_le_cos x, Real.cos_le_one x]))
  if ← tryEvalTacticOnMVar mvar tacAnti.raw then
    return
  throwError "proveTermRegular: failed to discharge MonotoneOn/AntitoneOn side condition:{indentExpr (← mvar.getType)}"

private def dischargeRootExistsGoal (mvar : MVarId) : MetaM Unit := do
  let tac ← `(tactic|
      (try simp only [
        Smooth.Lang.Term.denote,
        Smooth.Lang.UnaryOp.denote,
        Smooth.Lang.BinaryOp.denote,
        Smooth.Lang.DenoteEnv.lookup,
        Smooth.Lang.denote_wk,
        Smooth.Lang.DenoteEnv.wk,
        Smooth.Lang.denote_wkClosed,
        Smooth.Tactic.ratCast_mkRat,
        Int.ofNat_eq_natCast,
        Int.negSucc_eq,
        Int.cast_neg,
        Int.cast_add,
        Int.cast_one,
        Int.cast_natCast,
        Nat.cast_ofNat,
        Function.comp_apply
      ]);
      first
      | exact ⟨1, ⟨zero_le_one, le_rfl⟩, by
          (try simp only [sub_nonpos, Real.cos_zero, Real.sin_zero, Real.exp_zero, Real.log_one]);
          (try norm_num);
          all_goals (first
          | positivity
          | exact Real.cos_le_one 1
          | linarith [Real.cos_le_one 1, Real.neg_one_le_cos 1, Real.sin_le_one 1, Real.neg_one_le_sin 1]
          | linarith [Real.exp_one_lt_d9]
          | nlinarith)⟩
      | exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
          (try simp only [sub_nonpos, Real.cos_zero, Real.sin_zero, Real.exp_zero, Real.log_one]);
          (try norm_num);
          all_goals (first
          | positivity
          | exact Real.cos_le_one 0
          | linarith [Real.cos_le_one 0, Real.neg_one_le_cos 0, Real.sin_le_one 0, Real.neg_one_le_sin 0]
          | nlinarith)⟩
      | exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
          (try simp only [sub_nonpos]);
          (try norm_num);
          all_goals (first
          | positivity
          | linarith [Real.cos_le_one (1 / 2), Real.neg_one_le_cos (1 / 2), Real.sin_le_one (1 / 2), Real.neg_one_le_sin (1 / 2)]
          | nlinarith)⟩
      | exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, by
          (try simp only [sub_nonpos]);
          (try norm_num);
          all_goals (first
          | positivity
          | nlinarith)⟩
      | exact ⟨3 / 4, ⟨by norm_num, by norm_num⟩, by
          (try simp only [sub_nonpos]);
          (try norm_num);
          all_goals (first
          | positivity
          | nlinarith)⟩
      | exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩, by
          (try simp only [sub_nonpos]);
          (try norm_num);
          all_goals (first
          | positivity
          | nlinarith)⟩
      | exact ⟨2 / 3, ⟨by norm_num, by norm_num⟩, by
          (try simp only [sub_nonpos]);
          (try norm_num);
          all_goals (first
          | positivity
          | nlinarith)⟩)
  if ← tryEvalTacticOnMVar mvar tac.raw then
    return
  throwError "proveTermRegular: failed to discharge root existence side condition:{indentExpr (← mvar.getType)}"

private def mkKernelBoolTrueProof (chkExpr : Expr) : MetaM Expr := do
  let expectedType ← mkEq chkExpr (mkConst ``Bool.true)
  let lemmaLevels := (collectLevelParams {} expectedType).params.toList
  let hRefl ← mkEqRefl (mkConst ``Bool.true)
  let lemmaName ← withOptions (Elab.async.set · false) do
    mkAuxLemma lemmaLevels expectedType hRefl
  return Lean.mkConst lemmaName (lemmaLevels.map .param)

private partial def collectRealVarsInContext (tailΓ : Expr) (wrapThere : Expr → Expr) :
    MetaM (List Expr) := do
  let tailΓ ← whnf tailΓ
  match_expr tailΓ with
  | List.nil _ => return []
  | List.cons _ σ rest =>
      let mut acc : List Expr := []
      if ← isDefEq σ (mkConst ``STy.real) then
        acc := acc.concat (wrapThere (mkApp2 (mkConst ``Member.here) (mkConst ``STy.real) rest))
      let tailVars ← collectRealVarsInContext rest
        (fun e => wrapThere (mkApp4 (mkConst ``Member.there) (mkConst ``STy.real) σ rest e))
      return acc ++ tailVars
  | _ => return []

/-- Tactic closing `IntegralSmoothCond` from `n` introduced local smoothness hypotheses.
    The parameter neighborhood is `U₀ ∩ (U₁ ∩ ... ∩ univ)`, one factor per captured variable. -/
private def mkIntegralSmoothCondTactic (n : Nat) : MetaM (TSyntax `tactic) := do
  let name (pre : String) (i : Nat) : Ident := mkIdent (.mkSimple s!"{pre}{i}")
  let idxs := (List.range n).toArray
  let hlocs := idxs.map (name "_hloc")
  let nbhd : Term ← idxs.foldrM (init := ← `(Set.univ)) fun i acc => do
    let U := name "_U" i
    `($U:ident ∩ $acc)
  let nbhdMem : Term ← idxs.foldrM (init := ← `(Filter.univ_mem)) fun i acc => do
    let hU := name "_hU" i
    `(Filter.inter_mem $hU:ident $acc)
  let mut steps : Array (TSyntax `tactic) := #[]
  if n > 0 then
    steps := steps.push (← `(tactic| intro $[$hlocs:ident]*))
  for i in idxs do
    let hloc := name "_hloc" i
    let U := name "_U" i
    let hU := name "_hU" i
    let hcd := name "_hcd" i
    steps := steps.push (← `(tactic| rcases $hloc:ident with ⟨$U:ident, $hU:ident, $hcd:ident⟩))
  steps := steps.push (← `(tactic|
    refine ⟨Set.univ, $nbhd, isOpen_univ, Set.subset_univ _, $nbhdMem, ?_⟩))
  for i in idxs do
    let mut hsub ← `(Set.inter_subset_left)
    for _ in [:i] do
      hsub ← `(Set.Subset.trans Set.inter_subset_right $hsub)
    let hcdProd := name "_hcdProd" i
    let hcd := name "_hcd" i
    let U := name "_U" i
    steps := steps.push (← `(tactic|
      have $hcdProd:ident :=
        Smooth.Lang.localContDiff_snd_prod_univ
          (ContDiffOn.mono $hcd (show $nbhd ⊆ $U:ident from $hsub))))
  steps := steps.push (← `(tactic|
    simp only [
      Smooth.Lang.Term.denote, Smooth.Lang.UnaryOp.denote, Smooth.Lang.BinaryOp.denote,
      Smooth.Lang.DenoteEnv.lookup, Smooth.Lang.denote_wk, Smooth.Lang.DenoteEnv.wk,
      Smooth.Lang.denote_wkClosed, Smooth.Tactic.ratCast_mkRat, Function.comp_apply
    ]))
  steps := steps.push (← `(tactic|
    first
    | fun_prop
    | fun_prop (disch := (try intro _ hx; try simp only [Set.mem_prod, Set.mem_univ, true_and] at hx); (try norm_num at *); first | positivity | linarith | nlinarith)))
  let seq ← `(tacticSeq| $[$steps]*)
  `(tactic| ($seq))

private def dischargeIntegralSmoothCondGoal (cfgExpr fExpr : Expr) (gs : MVarId) : MetaM Unit := do
  let (fvs, isBodyMVar) ← gs.introN 7
  let dFv := fvs[0]!
  let dsFv := fvs[1]!
  let x0Fv := fvs[2]!
  let envFv := fvs[3]!
  let envDenFv := fvs[4]!
  let henvFv := fvs[5]!
  let hsmFv := fvs[6]!
  isBodyMVar.withContext do
    let fRed ← whnf fExpr
    let mut hlocProofs : List Expr := []
    if fRed.isAppOf ``Term.lam then
      let fArgs := fRed.getAppArgs
      let outerΓExpr := fArgs[0]!
      let bodyExpr := fArgs[3]!
      let realVars ← collectRealVarsInContext outerΓExpr id
      let hNonVarCheck ← mkAppM ``isNonVarStrict #[bodyExpr]
      let nvOk ← try evalBoolExpr hNonVarCheck catch _ => withTransparency .all (isDefEq hNonVarCheck (mkConst ``Bool.true))
      if nvOk then
        let hnvProof ← mkKernelBoolTrueProof hNonVarCheck
        for mExpr in realVars do
          let mThere := mkApp4 (mkConst ``Member.there) (mkConst ``STy.real) (mkConst ``STy.real) outerΓExpr mExpr
          let hUseCheck ← mkAppM ``usesVarStrictly #[mThere, bodyExpr]
          let useOk ← try evalBoolExpr hUseCheck catch _ => withTransparency .all (isDefEq hUseCheck (mkConst ``Bool.true))
          if useOk then
            let huseProof ← mkKernelBoolTrueProof hUseCheck
            let hvk ← mkAppOptM ``smooth_var_of_integral01Raw #[
              some cfgExpr, some (mkFVar dFv), some (mkFVar dsFv), some outerΓExpr,
              some bodyExpr, some (mkFVar envFv), some mExpr, some (mkFVar hsmFv),
              some huseProof, some hnvProof
            ]
            let hValSnd := mkApp2 (mkFVar henvFv) (mkConst ``STy.real) mExpr
            let hloc ← mkAppM ``ValSound.contDiffOn_of_real #[hValSnd, hvk]
            hlocProofs := hlocProofs.concat hloc
    let mut g := isBodyMVar
    for hloc in hlocProofs.reverse do
      g ← g.assert `_hloc (← inferType hloc) hloc
    let tac ← mkIntegralSmoothCondTactic hlocProofs.length
    if ← tryEvalTacticOnMVar g tac.raw then
      return
    let _ := (x0Fv, envDenFv)
    throwError "proveTermRegular: failed to discharge IntegralSmoothCond (locs={hlocProofs.length}):{indentExpr (← g.getType)}"

/-- For a closed pure `ℝ → ℝ` or `ℝ → SBool` term, return its `IsPureTerm` check and whether its
    codomain is `SBool`. Other terms use the structural tactic dischargers. -/
private def closedPureFn? (f : Expr) : MetaM (Option (Expr × Bool)) := do
  let f ← instantiateMVars f
  if f.hasFVar || f.hasMVar then return none
  let ty ← whnf (← inferType f)
  unless ty.isAppOfArity ``Smooth.Lang.Term 2 do return none
  let Γ ← whnf ty.getAppArgs[0]!
  unless Γ.isAppOf ``List.nil do return none
  let τ ← whnf ty.getAppArgs[1]!
  unless τ.isAppOfArity ``STy.fn 2 do return none
  let dom ← whnf τ.getAppArgs[0]!
  let cod ← whnf τ.getAppArgs[1]!
  unless dom.isConstOf ``STy.real do return none
  unless cod.isConstOf ``STy.real || cod.isConstOf ``STy.sbool do return none
  let pureExpr := mkApp3 (mkConst ``IsPureTerm) mkNilSTy τ f
  unless ← evalBoolExpr pureExpr do return none
  return some (pureExpr, cod.isConstOf ``STy.sbool)

private def assignIfDefEq (mvar : MVarId) (proof : Expr) : MetaM Bool := do
  if ← isDefEq (← mvar.getType) (← inferType proof) then
    mvar.assign proof
    return true
  return false

def mkBoolTrueProof (native : Bool) (chkExpr : Expr) : MetaM Expr := do
  if native then
    match ← nativeEqTrue `smooth_decide chkExpr (axiomDeclRange? := (← getRef)) with
    | .success proof => return proof
    | .notTrue => throwError "smooth_decide!: native evaluation returned false on {chkExpr}"
  else
    mkKernelBoolTrueProof chkExpr

/-- Generate a jet cover, check it, and assign the theorem's conclusion to `mvar`. -/
private def tryCoverProof (native : Bool) (cfgExpr f pureExpr : Expr) (genName chkName thmName : Name)
    (mvar : MVarId) : MetaM Bool := do
  let p := (← evalConfigExpr cfgExpr).prec
  let pLit := mkNatLit p
  let some cells ← evalOptionCells (mkApp2 (mkConst genName) pLit f) | return false
  let cellsExpr := toExpr cells
  let chkExpr := mkApp3 (mkConst chkName) pLit cellsExpr f
  unless ← evalBoolExpr chkExpr do return false
  let hPure ← mkBoolTrueProof native pureExpr
  let hChk ← mkBoolTrueProof native chkExpr
  assignIfDefEq mvar (mkAppN (mkConst thmName) #[pLit, cellsExpr, f, hPure, hChk])

private def tryReflectiveRegularity (k : MetaM Bool) : MetaM Bool := do
  let saved ← saveState
  try
    if ← k then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

def dischargeContinuousOnReflective (native : Bool) (cfgExpr f : Expr) (mvar : MVarId) :
    MetaM Unit := do
  let solved ← tryReflectiveRegularity do
    let some (pureExpr, isSBool) ← closedPureFn? f | return false
    if isSBool then
      tryCoverProof native cfgExpr f pureExpr ``genCoverSmoothSBool ``coverSmoothSBool
        ``continuousOn_of_coverSmoothSBool mvar
    else
      tryCoverProof native cfgExpr f pureExpr ``genCoverSmooth ``coverSmooth
        ``continuousOn_of_coverSmooth mvar
  unless solved do dischargeContinuousOnGoal mvar

private def dischargeDifferentiableOnReflective (native : Bool) (cfgExpr f : Expr) (mvar : MVarId) :
    MetaM Unit := do
  let solved ← tryReflectiveRegularity do
    let some (pureExpr, false) ← closedPureFn? f | return false
    tryCoverProof native cfgExpr f pureExpr ``genCoverSmooth ``coverSmooth
      ``differentiableOn_of_coverSmooth mvar
  unless solved do dischargeDifferentiableOnGoal mvar

private def dischargeMonoOrAntiReflective (native : Bool) (cfgExpr f : Expr) (mvar : MVarId) :
    MetaM Unit := do
  let solved ← tryReflectiveRegularity do
    let some (pureExpr, false) ← closedPureFn? f | return false
    if ← tryCoverProof native cfgExpr f pureExpr ``genCoverMonotone ``coverMonotone
        ``monotoneOr_of_coverMonotone mvar then
      return true
    tryCoverProof native cfgExpr f pureExpr ``genCoverAntitone ``coverAntitone
      ``antitoneOr_of_coverAntitone mvar
  unless solved do dischargeMonoOrAntiOnGoal mvar

private def dischargeRootExistsReflective (native : Bool) (cfgExpr f : Expr) (mvar : MVarId) :
    MetaM Unit := do
  let solved ← tryReflectiveRegularity do
    let some (pureExpr, false) ← closedPureFn? f | return false
    let p := (← evalConfigExpr cfgExpr).prec
    let pLit := mkNatLit p
    let some z ← evalOptionInt (mkApp2 (mkConst ``genRootWitness) pLit f) | return false
    let zExpr := toExpr z
    let chkExpr := mkApp3 (mkConst ``rootWitness) pLit zExpr f
    unless ← evalBoolExpr chkExpr do return false
    let hPure ← mkBoolTrueProof native pureExpr
    let hChk ← mkBoolTrueProof native chkExpr
    assignIfDefEq mvar (mkAppN (mkConst ``exists_nonpos_of_rootWitness) #[pLit, zExpr, f, hPure, hChk])
  unless solved do dischargeRootExistsGoal mvar

/-- Prove regularity of `∫∫ body` from a jet cover of the square its two binders range over. -/
private def tryNestedIntegralRegular (native : Bool) (cfgExpr f : Expr) (mvar : MVarId) : MetaM Bool :=
  tryReflectiveRegularity do
    let f ← instantiateMVars f
    if f.hasFVar || f.hasMVar then return false
    let fRed ← whnf f
    unless fRed.isAppOfArity ``Term.lam 4 do return false
    let innerIntegral ← whnf fRed.getAppArgs[3]!
    unless innerIntegral.isAppOfArity ``Term.integral01 2 do return false
    let g ← whnf innerIntegral.getAppArgs[1]!
    unless g.isAppOfArity ``Term.lam 4 do return false
    let body := g.getAppArgs[3]!
    let p := (← evalConfigExpr cfgExpr).prec
    let pLit := mkNatLit p
    let some cells ← evalOptionCells (mkApp2 (mkConst ``genSquareCover) pLit g) | return false
    let cellsExpr := toExpr cells
    let chkExpr := mkApp3 (mkConst ``checkNestedIntegral) pLit cellsExpr body
    unless ← evalBoolExpr chkExpr do return false
    let hChk ← mkBoolTrueProof native chkExpr
    assignIfDefEq mvar (mkAppN (mkConst ``termRegularWith_nested_of_check)
      #[cfgExpr, pLit, cellsExpr, body, hChk])

private partial def proveTermRegularWithMVar (native : Bool) (cfgExpr tExpr henvExpr : Expr)
    (mvar : MVarId) : MetaM Unit := do
  let tExpr := (← instantiateMVars tExpr).consumeMData
  if ← isPureTermFast? tExpr then
    let tac ← `(tactic| exact Smooth.Lang.termRegularWith_of_isPureTerm _ (by decide) _ _ _ _)
    if ← tryEvalTacticOnMVar mvar tac.raw then
      return
  let tReduced ← do
    let fn := tExpr.getAppFn
    let shouldUnfold := match fn.constName? with
      | some nm => nm == ``Term.wk || nm == ``Term.wkClosed ||
          !(nm.toString.startsWith "Smooth.Lang.Term.")
      | none => true
    if shouldUnfold then whnf tExpr else pure tExpr
  let fn := tReduced.getAppFn
  let args := tReduced.getAppArgs
  let arg (i : Nat) : MetaM Expr :=
    match args[i]? with
    | some e => pure e
    | none => throwError "proveTermRegularWithMVar: unexpected arity ({args.size}) for{indentExpr tReduced}"
  match fn.constName? with
  | some ``Term.var | some ``Term.unitLit | some ``Term.ratLit | some ``Term.pi
  | some ``Term.intLit | some ``Term.boolLit | some ``Term.sboolLit =>
      mvar.assign (mkConst ``True.intro)
  | some ``Term.lam =>
      let body ← arg 3
      let (fvs, bodyMVar) ← mvar.introN 7
      let extFv := fvs[0]!
      let hdropFv := fvs[4]!
      let hargFv := fvs[5]!
      let henvNext ← bodyMVar.withContext do
        let hlft ← mkAppOptM ``envSound_liftPrefix
          #[none, none, some (mkFVar extFv), none, none, none, none, some (mkFVar hdropFv),
            none, none, some henvExpr]
        mkAppM ``EnvSound.cons #[mkFVar hargFv, hlft]
      proveTermRegularWithMVar native cfgExpr body henvNext bodyMVar
  | some ``Term.app =>
      let a3 ← arg 3; let a4 ← arg 4
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for app"
      proveTermRegularWithMVar native cfgExpr a3 henvExpr g1
      proveTermRegularWithMVar native cfgExpr a4 henvExpr g2
  | some ``Term.letE =>
      let a3 ← arg 3; let a4 ← arg 4
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for letE"
      proveTermRegularWithMVar native cfgExpr a3 henvExpr g1
      let hregE ← instantiateMVars (mkMVar g1)
      let henvNext ← g2.withContext do
        let hvE ← mkAppOptM ``eval_sound_with
          #[some cfgExpr, none, none, none, some a3, none, none, none, some henvExpr, some hregE]
        mkAppM ``EnvSound.cons #[hvE, henvExpr]
      proveTermRegularWithMVar native cfgExpr a4 henvNext g2
  | some ``Term.pair =>
      let a3 ← arg 3; let a4 ← arg 4
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for pair"
      proveTermRegularWithMVar native cfgExpr a3 henvExpr g1
      proveTermRegularWithMVar native cfgExpr a4 henvExpr g2
  | some ``Term.fst | some ``Term.snd =>
      proveTermRegularWithMVar native cfgExpr (← arg 3) henvExpr mvar
  | some ``Term.intToReal | some ``Term.sNot | some ``Term.gaussianIntegral =>
      proveTermRegularWithMVar native cfgExpr (← arg 1) henvExpr mvar
  | some ``Term.intAdd | some ``Term.intSub | some ``Term.intMul
  | some ``Term.intLe | some ``Term.intEq =>
      let a1 ← arg 1; let a2 ← arg 2
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for int binop"
      proveTermRegularWithMVar native cfgExpr a1 henvExpr g1
      proveTermRegularWithMVar native cfgExpr a2 henvExpr g2
  | some ``Term.ifBool =>
      let a2 ← arg 2; let a3 ← arg 3; let a4 ← arg 4
      let [gc, gt, ge] ← mvar.apply (mkConst ``termRegularWith_ifBool_both)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for ifBool"
      proveTermRegularWithMVar native cfgExpr a2 henvExpr gc
      proveTermRegularWithMVar native cfgExpr a3 henvExpr gt
      proveTermRegularWithMVar native cfgExpr a4 henvExpr ge
  | some ``Term.natRec =>
      let a3 ← arg 3; let a4 ← arg 4
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for natRec"
      proveTermRegularWithMVar native cfgExpr a3 henvExpr g1
      proveTermRegularWithMVar native cfgExpr a4 henvExpr g2
  | some ``Term.unaryOp | some ``Term.powNat =>
      proveTermRegularWithMVar native cfgExpr (← arg 2) henvExpr mvar
  | some ``Term.binaryOp =>
      let a2 ← arg 2; let a3 ← arg 3
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for binaryOp"
      proveTermRegularWithMVar native cfgExpr a2 henvExpr g1
      proveTermRegularWithMVar native cfgExpr a3 henvExpr g2
  | some ``Term.ltReal | some ``Term.gtReal | some ``Term.sAnd | some ``Term.sOr =>
      let a1 ← arg 1; let a2 ← arg 2
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for sbool binop"
      proveTermRegularWithMVar native cfgExpr a1 henvExpr g1
      proveTermRegularWithMVar native cfgExpr a2 henvExpr g2
  | some ``Term.deriv =>
      let a1 ← arg 1; let a2 ← arg 2
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for deriv"
      proveTermRegularWithMVar native cfgExpr a1 henvExpr g1
      proveTermRegularWithMVar native cfgExpr a2 henvExpr g2
  | some ``Term.nthDeriv =>
      let a2 ← arg 2; let a3 ← arg 3
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for nthDeriv"
      proveTermRegularWithMVar native cfgExpr a2 henvExpr g1
      proveTermRegularWithMVar native cfgExpr a3 henvExpr g2
  | some ``Term.gammaExpectation | some ``Term.poissonExpectation =>
      let a1 ← arg 1; let a2 ← arg 2
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for expectation"
      proveTermRegularWithMVar native cfgExpr a1 henvExpr g1
      proveTermRegularWithMVar native cfgExpr a2 henvExpr g2
  | some ``Term.integral01 =>
      let a1 ← arg 1
      if ← tryNestedIntegralRegular native cfgExpr a1 mvar then
        return
      let saved ← saveState
      let nilRes? ← try
        let sub ← mvar.apply (mkConst ``termRegularWith_integral01_nil)
        pure (some sub)
      catch _ =>
        restoreState saved
        pure none
      match nilRes? with
      | some [gf, gc] =>
          proveTermRegularWithMVar native cfgExpr a1 henvExpr gf
          dischargeContinuousOnReflective native cfgExpr a1 gc
      | _ =>
          let [gf, gc, gs, ghenv] ← mvar.apply (mkConst ``termRegularWith_integral01_of_smoothCond)
            | throwError "proveTermRegularWithMVar: unexpected subgoals for integral01"
          ghenv.assign henvExpr
          proveTermRegularWithMVar native cfgExpr a1 henvExpr gf
          dischargeContinuousOnGoal gc
          dischargeIntegralSmoothCondGoal cfgExpr a1 gs
  | some ``Term.max01 | some ``Term.min01 | some ``Term.argmax01
  | some ``Term.argmin01 | some ``Term.forall01 | some ``Term.exists01 =>
      let a1 ← arg 1
      let [gf, gc] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for compact op"
      proveTermRegularWithMVar native cfgExpr a1 henvExpr gf
      dischargeContinuousOnReflective native cfgExpr a1 gc
  | some ``Term.cutRoot =>
      let a1 ← arg 1
      let [gf, rest1] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for cutRoot"
      proveTermRegularWithMVar native cfgExpr a1 henvExpr gf
      let [gc, rest2] ← rest1.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for cutRoot (2)"
      dischargeContinuousOnReflective native cfgExpr a1 gc
      let [gd, rest3] ← rest2.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for cutRoot (3)"
      dischargeDifferentiableOnReflective native cfgExpr a1 gd
      let [gm, gr] ← rest3.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for cutRoot (4)"
      dischargeMonoOrAntiReflective native cfgExpr a1 gm
      dischargeRootExistsReflective native cfgExpr a1 gr
  | some ``Term.firstRoot =>
      let a1 ← arg 1
      let [gf, rest1] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for firstRoot"
      proveTermRegularWithMVar native cfgExpr a1 henvExpr gf
      let [gc, rest2] ← rest1.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for firstRoot (2)"
      dischargeContinuousOnReflective native cfgExpr a1 gc
      let [gd, gr] ← rest2.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for firstRoot (3)"
      dischargeDifferentiableOnReflective native cfgExpr a1 gd
      dischargeRootExistsReflective native cfgExpr a1 gr
  | _ =>
      throwError "proveTermRegular: unsupported term constructor{indentExpr tReduced}"

/-- Automatically synthesize a proof of `TermRegular cfg [] t (fun _ => .nil)` for a closed
    `t : Term [] τ`. Uses the instant `termRegular_of_isPureTerm` fast path when `IsPureTerm t = true`,
    then the typed `checkReg` path, and structural decomposition + `fun_prop` / `continuity`
    otherwise. -/
def proveTermRegular (cfgExpr tExpr : Expr) (native : Bool := false) : MetaM Expr := do
  let tType ← whnf (← inferType tExpr)
  let some τExpr := tType.getAppArgs[1]?
    | throwError "proveTermRegular: expected Term [] τ, got {tType}"
  let denNil := mkLambda `y .default (mkApp (mkConst ``DomPoint) mkNilShape) mkDenoteEnvNil
  if ← isPureTermFast? tExpr then
    let isPureApp := mkApp3 (mkConst ``IsPureTerm) mkNilSTy τExpr tExpr
    if ← isDefEq isPureApp (mkConst ``Bool.true) then
      let hPure ← mkEqRefl (mkConst ``Bool.true)
      return mkAppN (mkConst ``termRegular_of_isPureTerm)
        #[cfgExpr, mkNilShape, mkNilSTy, τExpr, tExpr, hPure, denNil]
  -- Typed path: a single reflected check replaces per-constructor `fun_prop` obligations.
  let typedCheck := mkApp3 (mkConst ``Smooth.Lang.Typed.checkReg) mkNilSTy τExpr tExpr
  if ← (try evalBoolExpr typedCheck catch _ => pure false) then
    let hTyped ← mkBoolTrueProof native typedCheck
    return mkAppN (mkConst ``Smooth.Lang.Typed.termRegular_of_checkReg)
      #[cfgExpr, τExpr, tExpr, hTyped]
  let goalTy := mkAppN (mkConst ``TermRegular) #[cfgExpr, mkNilShape, mkNilSTy, τExpr, tExpr, denNil]
  let mvar ← mkFreshExprMVar goalTy
  let [withMVar] ← mvar.mvarId!.apply (mkAppN (mkConst ``termRegular_closed_of_with) #[cfgExpr, τExpr, tExpr])
    | throwError "proveTermRegular: internal error applying termRegular_closed_of_with"
  let precExpr := mkApp (mkConst ``EvalConfig.prec) cfgExpr
  let henv0 := mkAppN (mkConst ``EnvSound.nil) #[cfgExpr, precExpr, mkNilShape, mkConst ``Unit.unit, denNil]
  proveTermRegularWithMVar native cfgExpr tExpr henv0 withMVar
  instantiateMVars mvar


end

end Smooth.Tactic
