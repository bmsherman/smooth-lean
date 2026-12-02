module

public import Smooth.Lang.Eval
public meta import Smooth.Lang.Eval
public import Smooth.Lang.Elab
public meta import Smooth.Lang.Elab
public import Smooth.Cert.Basic
public meta import Smooth.Cert.Basic
public import Smooth.Cert.Generate
public meta import Smooth.Cert.Generate
public import Smooth.Cert.Probability
public meta import Smooth.Cert.Probability
public import Smooth.Tactic.Reify
public meta import Smooth.Tactic.Reify
public import Smooth.Tactic.Reflect
public meta import Smooth.Tactic.Reflect
public import Smooth.Lang.Typed
public meta import Smooth.Lang.Typed
public meta import Lean
public meta import Lean.Meta.Native

/-!
# Automated Reflection Tactics for `Smooth` (`Smooth.Tactic.SmoothDecide`)

Provides end-to-end automated theorem proving and interactive evaluation for real-analysis
goals via kernel-checked reflection into `Smooth.Lang.Term` and `Smooth.Lang.eval`:

- **Rational bound extractor (`extractRatExpr`)**: extracts `q : Rat` and a proof
  `((q : Rat) : ℝ) = e` from general rational `ℝ` expressions (including arithmetic
  combinations, scientific decimals, casts, negations, reciprocals, and powers).
- **Automatic regularity prover (`proveTermRegular`)**: fast `IsPureTerm` path via
  `termRegular_of_isPureTerm` plus full structural synthesis for `integral01`, `forall01`,
  `exists01`, `max01`, `min01`, `argmax01`, `argmin01`, `cutRoot`, `firstRoot`, `sAnd`,
  `sOr`, `sNot`, `ltReal`, `gtReal`, `binaryOp`, `unaryOp`, `pair`, `fst`, `snd`, `letE`,
  discharging `ContinuousOn` / calculus conditions via Mathlib `fun_prop` and `continuity`.
- **Escalating `EvalConfig` search in `MetaM`**: evaluates candidate configs in compiled
  `MetaM` (`evalExpr Bool`) so the Lean kernel only checks `Eq.refl true` (`decide +kernel`)
  once on a known-passing configuration.
- **User-facing tactics & commands**:
  - `smooth_decide` (with optional config overrides `(prec := ...)`, `(quadDepth := ...)`, etc.)
  - `smooth_decide!` (opt-in `native_decide` mode via `Lean.Meta.nativeEqTrue`)
  - `smooth_bound` (specialized entry point for `x ∈ Set.Icc lo hi`, `lo ≤ x ∧ x ≤ hi`,
    `lo ≤ x`, `x ≤ hi`)
  - `#smooth_eval smooth[ ... ]` (command evaluating closed `.real`/`.sbool` terms)
-/

namespace Smooth.Tactic

/-! ### MetaM Proof Synthesis, Escalating Search, Tactics & Command -/

public meta section

open Lean Meta Elab Term Tactic Command
open Smooth Smooth.Lang Smooth.Cert
open FloatLib.Numerics.Interval

/-- Construct a `Rat` expression via `mkRat`. -/
def mkRatExpr (q : Rat) : Expr :=
  mkApp2 (mkConst ``mkRat) (toExpr q.num) (toExpr q.den)

private def mkNilSTy : Expr :=
  mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``STy)

private def mkNilShape : Expr :=
  mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)

private def mkDenoteEnvNil : Expr :=
  mkConst ``DenoteEnv.nil

private def mkRatDecideEq (q₁Expr q₂Expr : Expr) : MetaM Expr := do
  let eqExpr ← mkEq q₁Expr q₂Expr
  let inst ← synthInstance (mkApp (mkConst ``Decidable) eqExpr)
  let hTrue ← mkEqRefl (mkConst ``Bool.true)
  return mkAppN (mkConst ``of_decide_eq_true) #[eqExpr, inst, hTrue]

private def mkRatCastReal (qExpr : Expr) : MetaM Expr :=
  mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some qExpr]

private partial def evalNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e := (← instantiateMVars e).consumeMData
  if let some n := e.rawNatLit? then
    return some n
  match_expr e with
  | Zero.zero _ _ => return some 0
  | One.one _ _ => return some 1
  | OfNat.ofNat _ n _ => evalNatLit? n
  | Nat.succ k => return (← evalNatLit? k).map (· + 1)
  | HAdd.hAdd _ _ _ _ a b =>
      let some va ← evalNatLit? a | return none
      let some vb ← evalNatLit? b | return none
      return some (va + vb)
  | HMul.hMul _ _ _ _ a b =>
      let some va ← evalNatLit? a | return none
      let some vb ← evalNatLit? b | return none
      return some (va * vb)
  | _ =>
      let e' ← whnf e
      if e' != e then
        if let some n := e'.rawNatLit? then
          return some n
      return none

private def evalBoolLit? (e : Expr) : MetaM (Option Bool) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isConstOf ``Bool.true then return some true
  if e.isConstOf ``Bool.false then return some false
  let e' ← whnf e
  if e'.isConstOf ``Bool.true then return some true
  if e'.isConstOf ``Bool.false then return some false
  return none

private partial def evalIntLit? (e : Expr) : MetaM (Option Int) := do
  let e := (← instantiateMVars e).consumeMData
  match_expr e with
  | Int.ofNat n => return (← evalNatLit? n).map Int.ofNat
  | Int.negSucc n => return (← evalNatLit? n).map Int.negSucc
  | Zero.zero _ _ => return some 0
  | One.one _ _ => return some 1
  | OfNat.ofNat _ n _ => return (← evalNatLit? n).map Int.ofNat
  | NatCast.natCast _ _ n => return (← evalNatLit? n).map Int.ofNat
  | Nat.cast _ _ n => return (← evalNatLit? n).map Int.ofNat
  | Neg.neg _ _ a => return (← evalIntLit? a).map (-·)
  | HAdd.hAdd _ _ _ _ a b =>
      let some va ← evalIntLit? a | return none
      let some vb ← evalIntLit? b | return none
      return some (va + vb)
  | HSub.hSub _ _ _ _ a b =>
      let some va ← evalIntLit? a | return none
      let some vb ← evalIntLit? b | return none
      return some (va - vb)
  | HMul.hMul _ _ _ _ a b =>
      let some va ← evalIntLit? a | return none
      let some vb ← evalIntLit? b | return none
      return some (va * vb)
  | _ => return none

private partial def evalRatLit? (e : Expr) : MetaM (Option Rat) := do
  let e := (← instantiateMVars e).consumeMData
  match_expr e with
  | Zero.zero _ _ => return some 0
  | One.one _ _ => return some 1
  | OfNat.ofNat _ n _ => return (← evalNatLit? n).map (fun k => (k : Rat))
  | NatCast.natCast _ _ n => return (← evalNatLit? n).map (fun k => (k : Rat))
  | Nat.cast _ _ n => return (← evalNatLit? n).map (fun k => (k : Rat))
  | IntCast.intCast _ _ z => return (← evalIntLit? z).map (fun k => (k : Rat))
  | Int.cast _ _ z => return (← evalIntLit? z).map (fun k => (k : Rat))
  | OfScientific.ofScientific _ _ m s exp =>
      let some mv ← evalNatLit? m | return none
      let some sv ← evalBoolLit? s | return none
      let some ev ← evalNatLit? exp | return none
      return some (OfScientific.ofScientific mv sv ev)
  | mkRat num den =>
      let some nv ← evalIntLit? num | return none
      let some dv ← evalNatLit? den | return none
      return some (mkRat nv dv)
  | Neg.neg _ _ a => return (← evalRatLit? a).map (-·)
  | Inv.inv _ _ a => return (← evalRatLit? a).map (·⁻¹)
  | HAdd.hAdd _ _ _ _ a b =>
      let some va ← evalRatLit? a | return none
      let some vb ← evalRatLit? b | return none
      return some (va + vb)
  | HSub.hSub _ _ _ _ a b =>
      let some va ← evalRatLit? a | return none
      let some vb ← evalRatLit? b | return none
      return some (va - vb)
  | HMul.hMul _ _ _ _ a b =>
      let some va ← evalRatLit? a | return none
      let some vb ← evalRatLit? b | return none
      return some (va * vb)
  | HDiv.hDiv _ _ _ _ a b =>
      let some va ← evalRatLit? a | return none
      let some vb ← evalRatLit? b | return none
      return some (va / vb)
  | HPow.hPow _ _ _ _ a b =>
      let some va ← evalRatLit? a | return none
      if let some n ← evalNatLit? b then
        return some (va ^ n)
      if let some z ← evalIntLit? b then
        return some (va ^ z)
      return none
  | Pow.pow _ _ _ a b =>
      let some va ← evalRatLit? a | return none
      if let some n ← evalNatLit? b then
        return some (va ^ n)
      if let some z ← evalIntLit? b then
        return some (va ^ z)
      return none
  | _ => return none

private def checkRatCastProof (q : Rat) (e hCast : Expr) : MetaM (Option (Rat × Expr)) := do
  if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal (mkRatExpr q)) e) then
    return some (q, hCast)
  return none

/-- Extract a rational literal `q : Rat` together with a proof `((q : Rat) : ℝ) = e` from a
    Mathlib `ℝ` expression (supporting numerals, casts, scientific decimals, `-`, `⁻¹`, `+`,
    `-`, `*`, `/`, and integer/natural powers). -/
partial def extractRatExpr (e : Expr) : MetaM (Option (Rat × Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isFVar then
    let lctx ← getLCtx
    if let some ldecl := lctx.find? e.fvarId! then
      if ldecl.isLet then
        return ← extractRatExpr ldecl.value
    return none
  if let .letE _ _ val body _ := e then
    return ← extractRatExpr (body.instantiate1 val)
  match_expr e with
  | Zero.zero α _ =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let instDR ← synthInstance (mkApp (mkConst ``DivisionRing [Level.zero]) (mkConst ``Real))
      let hCast := mkApp2 (mkConst ``Rat.cast_zero [Level.zero]) (mkConst ``Real) instDR
      checkRatCastProof 0 e hCast
  | One.one α _ =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let instDR ← synthInstance (mkApp (mkConst ``DivisionRing [Level.zero]) (mkConst ``Real))
      let hCast := mkApp2 (mkConst ``Rat.cast_one [Level.zero]) (mkConst ``Real) instDR
      checkRatCastProof 1 e hCast
  | OfNat.ofNat α nExpr _ =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some n ← evalNatLit? nExpr | return none
      let q : Rat := (n : Rat)
      if n == 0 then
        let hCast ← mkAppOptM ``Rat.cast_zero #[some (mkConst ``Real), none]
        checkRatCastProof q e hCast
      else if n == 1 then
        let hCast ← mkAppOptM ``Rat.cast_one #[some (mkConst ``Real), none]
        checkRatCastProof q e hCast
      else
        let nLit := mkNatLit n
        let instAtLeastTwo ← synthInstance (mkApp (mkConst ``Nat.AtLeastTwo) nLit)
        let hCast := mkApp2 (mkConst ``ratCast_mkRat_ofNat) nLit instAtLeastTwo
        checkRatCastProof q e hCast
  | NatCast.natCast α _ nExpr =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some n ← evalNatLit? nExpr | return none
      let nLit := mkNatLit n
      if ← isDefEq nLit nExpr then
        checkRatCastProof (n : Rat) e (mkApp (mkConst ``ratCast_natLit) nLit)
      else return none
  | Nat.cast α _ nExpr =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some n ← evalNatLit? nExpr | return none
      let nLit := mkNatLit n
      if ← isDefEq nLit nExpr then
        checkRatCastProof (n : Rat) e (mkApp (mkConst ``ratCast_natLit) nLit)
      else return none
  | IntCast.intCast α _ zExpr =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some z ← evalIntLit? zExpr | return none
      let zLit := toExpr z
      if ← isDefEq zLit zExpr then
        checkRatCastProof (z : Rat) e (mkApp (mkConst ``ratCast_intLit) zLit)
      else return none
  | Int.cast α _ zExpr =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some z ← evalIntLit? zExpr | return none
      let zLit := toExpr z
      if ← isDefEq zLit zExpr then
        checkRatCastProof (z : Rat) e (mkApp (mkConst ``ratCast_intLit) zLit)
      else return none
  | RatCast.ratCast α _ qArg =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some q ← evalRatLit? qArg | return none
      let qExpr := mkRatExpr q
      let hq ← mkRatDecideEq qExpr qArg
      let instRC ← synthInstance (mkApp (mkConst ``RatCast [Level.zero]) (mkConst ``Real))
      let ratCastFn := mkApp2 (mkConst ``Rat.cast [Level.zero]) (mkConst ``Real) instRC
      let hCast ← mkCongrArg ratCastFn hq
      checkRatCastProof q e hCast
  | Rat.cast α _ qArg =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some q ← evalRatLit? qArg | return none
      let qExpr := mkRatExpr q
      let hq ← mkRatDecideEq qExpr qArg
      let instRC ← synthInstance (mkApp (mkConst ``RatCast [Level.zero]) (mkConst ``Real))
      let ratCastFn := mkApp2 (mkConst ``Rat.cast [Level.zero]) (mkConst ``Real) instRC
      let hCast ← mkCongrArg ratCastFn hq
      checkRatCastProof q e hCast
  | OfScientific.ofScientific α _ mExpr sExpr expExpr =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some m ← evalNatLit? mExpr | return none
      let some s ← evalBoolLit? sExpr | return none
      let some exp ← evalNatLit? expExpr | return none
      let q : Rat := OfScientific.ofScientific m s exp
      let qExpr := mkRatExpr q
      let mLit := mkNatLit m
      let sLit := toExpr s
      let expLit := mkNatLit exp
      let qSci ← mkAppOptM ``OfScientific.ofScientific #[some (mkConst ``Rat), none, some mLit, some sLit, some expLit]
      let hq ← mkRatDecideEq qExpr qSci
      let hSci ← mkAppOptM ``Rat.cast_ofScientific #[some (mkConst ``Real), none, some mLit, some sLit, some expLit]
      let rSci ← mkAppOptM ``OfScientific.ofScientific #[some (mkConst ``Real), none, some mLit, some sLit, some expLit]
      let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qSci, hq, rSci, hSci]
      checkRatCastProof q e hCast
  | Neg.neg α _ a =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some (qa, ha) ← extractRatExpr a | return none
      let q := -qa
      let qExpr := mkRatExpr q
      let qNeg ← mkAppM ``Neg.neg #[mkRatExpr qa]
      let hq ← mkRatDecideEq qExpr qNeg
      let hNeg := mkApp3 (mkConst ``ratCast_neg) (mkRatExpr qa) a ha
      let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qNeg, hq, ← mkAppM ``Neg.neg #[a], hNeg]
      checkRatCastProof q e hCast
  | Inv.inv α _ a =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some (qa, ha) ← extractRatExpr a | return none
      let q := qa⁻¹
      let qExpr := mkRatExpr q
      let qInv ← mkAppM ``Inv.inv #[mkRatExpr qa]
      let hq ← mkRatDecideEq qExpr qInv
      let hInv := mkApp3 (mkConst ``ratCast_inv) (mkRatExpr qa) a ha
      let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qInv, hq, ← mkAppM ``Inv.inv #[a], hInv]
      checkRatCastProof q e hCast
  | HAdd.hAdd α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      extractRatBin (· + ·) ``HAdd.hAdd ``ratCast_add e a b
  | Add.add α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      extractRatBin (· + ·) ``Add.add ``ratCast_add e a b
  | HSub.hSub α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      extractRatBin (· - ·) ``HSub.hSub ``ratCast_sub e a b
  | Sub.sub α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      extractRatBin (· - ·) ``Sub.sub ``ratCast_sub e a b
  | HMul.hMul α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      extractRatBin (· * ·) ``HMul.hMul ``ratCast_mul e a b
  | Mul.mul α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      extractRatBin (· * ·) ``Mul.mul ``ratCast_mul e a b
  | HDiv.hDiv α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      extractRatBin (· / ·) ``HDiv.hDiv ``ratCast_div e a b
  | Div.div α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      extractRatBin (· / ·) ``Div.div ``ratCast_div e a b
  | HPow.hPow α _ γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then return none
      extractRatPow e a b
  | Pow.pow α _ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      extractRatPow e a b
  | _ =>
      let eBeta := e.headBeta
      if eBeta != e then
        return ← extractRatExpr eBeta
      let eCore ← whnfCore e
      if eCore != e then
        return ← extractRatExpr eCore
      return none
where
  extractRatBin (op : Rat → Rat → Rat) (realOpName lemmaName : Name) (e a b : Expr) :
      MetaM (Option (Rat × Expr)) := do
    let some (qa, ha) ← extractRatExpr a | return none
    let some (qb, hb) ← extractRatExpr b | return none
    let q := op qa qb
    let qExpr := mkRatExpr q
    let qApp ← mkAppM (match lemmaName with
      | ``ratCast_add => ``HAdd.hAdd
      | ``ratCast_sub => ``HSub.hSub
      | ``ratCast_mul => ``HMul.hMul
      | _ => ``HDiv.hDiv) #[mkRatExpr qa, mkRatExpr qb]
    let hq ← mkRatDecideEq qExpr qApp
    let hBin := mkAppN (mkConst lemmaName) #[mkRatExpr qa, mkRatExpr qb, a, b, ha, hb]
    let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qApp, hq, ← mkAppM realOpName #[a, b], hBin]
    checkRatCastProof q e hCast
  extractRatPow (e a b : Expr) : MetaM (Option (Rat × Expr)) := do
    let bTy ← whnf (← inferType b)
    if bTy.isConstOf ``Nat then
      let some (qa, ha) ← extractRatExpr a | return none
      let some n ← evalNatLit? b | return none
      let nLit := mkNatLit n
      if ← isDefEq nLit b then
        let q := qa ^ n
        let qExpr := mkRatExpr q
        let qPow ← mkAppM ``HPow.hPow #[mkRatExpr qa, nLit]
        let hq ← mkRatDecideEq qExpr qPow
        let hPow := mkApp4 (mkConst ``ratCast_pow) (mkRatExpr qa) a nLit ha
        let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qPow, hq, ← mkAppM ``HPow.hPow #[a, nLit], hPow]
        checkRatCastProof q e hCast
      else return none
    else if bTy.isConstOf ``Int then
      let some (qa, ha) ← extractRatExpr a | return none
      let some z ← evalIntLit? b | return none
      let zLit := toExpr z
      if ← isDefEq zLit b then
        let q := qa ^ z
        let qExpr := mkRatExpr q
        let qPow ← mkAppM ``HPow.hPow #[mkRatExpr qa, zLit]
        let hq ← mkRatDecideEq qExpr qPow
        let hPow := mkApp4 (mkConst ``ratCast_zpow) (mkRatExpr qa) a zLit ha
        let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qPow, hq, ← mkAppM ``HPow.hPow #[a, zLit], hPow]
        checkRatCastProof q e hCast
      else return none
    else
      return none

/-- Construct an `Expr` representing an `EvalConfig`. -/
def mkEvalConfigExpr (cfg : EvalConfig) : Expr :=
  mkAppN (mkConst ``EvalConfig.mk) #[
    mkNatLit cfg.prec,
    mkNatLit cfg.quadDepth,
    mkNatLit cfg.quadOrder,
    mkNatLit cfg.optSteps,
    mkNatLit cfg.rootSteps,
    mkNatLit cfg.gaussOrder,
    mkNatLit cfg.gaussRadius,
    mkNatLit cfg.gaussDepth,
    mkNatLit cfg.poissonTerms,
    mkNatLit cfg.gammaRadius,
    mkNatLit cfg.gammaDepth
  ]

/-- Evaluate a `Bool`-typed closed `Expr` in compiled `MetaM`. -/
def evalBoolExpr (e : Expr) : MetaM Bool :=
  unsafe evalExpr Bool (mkConst ``Bool) e

/-- Evaluate an `SInterval`-typed closed `Expr` in compiled `MetaM`. -/
def evalSIntervalExpr (e : Expr) : MetaM SInterval :=
  unsafe evalExpr SInterval (mkConst ``SInterval) e

/-- Evaluate an `EvalConfig`-typed closed `Expr` in compiled `MetaM`. -/
def evalConfigExpr (e : Expr) : MetaM EvalConfig :=
  unsafe evalExpr EvalConfig (mkConst ``EvalConfig) e

/-- Evaluate an `Option Root01Cert`-typed closed `Expr` in compiled `MetaM`. -/
def evalOptionRootCert (e : Expr) : MetaM (Option Smooth.Cert.Root01Cert) :=
  unsafe evalExpr (Option Smooth.Cert.Root01Cert)
    (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Smooth.Cert.Root01Cert)) e

/-- Evaluate an `Option Max01Cert`-typed closed `Expr` in compiled `MetaM`. -/
def evalOptionMaxCert (e : Expr) : MetaM (Option Smooth.Cert.Max01Cert) :=
  unsafe evalExpr (Option Smooth.Cert.Max01Cert)
    (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Smooth.Cert.Max01Cert)) e

/-- Evaluate a `Sigma (Term [])`-typed closed `Expr` in compiled `MetaM`. -/
def evalOptionCells (e : Expr) : MetaM (Option (List (Int × Int))) :=
  unsafe evalExpr (Option (List (Int × Int))) (toTypeExpr (Option (List (Int × Int)))) e

def evalOptionInt (e : Expr) : MetaM (Option Int) :=
  unsafe evalExpr (Option Int) (toTypeExpr (Option Int)) e

def evalBetaNormSigma (e : Expr) : MetaM (Sigma (Term [])) :=
  let sigmaTy := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero])
    (mkConst ``STy) (mkApp (mkConst ``Smooth.Lang.Term) mkNilSTy)
  unsafe evalExpr (Sigma (Term [])) sigmaTy e

private def quoteSTy : STy → Expr
  | .unit => mkConst ``STy.unit
  | .real => mkConst ``STy.real
  | .sbool => mkConst ``STy.sbool
  | .int => mkConst ``STy.int
  | .bool => mkConst ``STy.bool
  | .prod α β => mkApp2 (mkConst ``STy.prod) (quoteSTy α) (quoteSTy β)
  | .fn α β => mkApp2 (mkConst ``STy.fn) (quoteSTy α) (quoteSTy β)

private def quoteSTyList : List STy → Expr
  | [] => mkNilSTy
  | α :: Γ => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) (quoteSTy α) (quoteSTyList Γ)

private def quoteMember : {τ : STy} → {Γ : List STy} → Member τ Γ → Expr
  | τ, _ :: Γ, .here => mkApp2 (mkConst ``Member.here) (quoteSTy τ) (quoteSTyList Γ)
  | τ, σ :: Γ, .there m =>
      mkApp4 (mkConst ``Member.there) (quoteSTy τ) (quoteSTy σ) (quoteSTyList Γ) (quoteMember m)

private def quoteUnaryOp : UnaryOp → Expr
  | .neg => mkConst ``UnaryOp.neg
  | .recip => mkConst ``UnaryOp.recip
  | .exp => mkConst ``UnaryOp.exp
  | .log => mkConst ``UnaryOp.log
  | .sqrt => mkConst ``UnaryOp.sqrt
  | .sin => mkConst ``UnaryOp.sin
  | .cos => mkConst ``UnaryOp.cos
  | .tan => mkConst ``UnaryOp.tan
  | .atan => mkConst ``UnaryOp.atan
  | .asin => mkConst ``UnaryOp.asin
  | .acos => mkConst ``UnaryOp.acos
  | .sinh => mkConst ``UnaryOp.sinh
  | .cosh => mkConst ``UnaryOp.cosh
  | .tanh => mkConst ``UnaryOp.tanh
  | .asinh => mkConst ``UnaryOp.asinh
  | .acosh => mkConst ``UnaryOp.acosh
  | .atanh => mkConst ``UnaryOp.atanh
  | .abs => mkConst ``UnaryOp.abs
  | .relu => mkConst ``UnaryOp.relu
  | .erf => mkConst ``UnaryOp.erf
  | .gamma => mkConst ``UnaryOp.gamma
  | .logGamma => mkConst ``UnaryOp.logGamma

private def quoteBinaryOp : BinaryOp → Expr
  | .add => mkConst ``BinaryOp.add
  | .sub => mkConst ``BinaryOp.sub
  | .mul => mkConst ``BinaryOp.mul
  | .div => mkConst ``BinaryOp.div
  | .max => mkConst ``BinaryOp.max
  | .min => mkConst ``BinaryOp.min
  | .positivePow => mkConst ``BinaryOp.positivePow

private def quoteTerm : {Γ : List STy} → {τ : STy} → Term Γ τ → Expr
  | Γ, τ, .var m => mkApp3 (mkConst ``Term.var) (quoteSTyList Γ) (quoteSTy τ) (quoteMember m)
  | Γ, _, @Term.lam _ α β body =>
      mkApp4 (mkConst ``Term.lam) (quoteSTyList Γ) (quoteSTy α) (quoteSTy β) (quoteTerm body)
  | Γ, _, @Term.app _ α β f a =>
      mkApp5 (mkConst ``Term.app) (quoteSTyList Γ) (quoteSTy α) (quoteSTy β)
        (quoteTerm f) (quoteTerm a)
  | Γ, _, @Term.letE _ α β e body =>
      mkApp5 (mkConst ``Term.letE) (quoteSTyList Γ) (quoteSTy α) (quoteSTy β)
        (quoteTerm e) (quoteTerm body)
  | Γ, _, .unitLit => mkApp (mkConst ``Term.unitLit) (quoteSTyList Γ)
  | Γ, _, @Term.pair _ α β a b =>
      mkApp5 (mkConst ``Term.pair) (quoteSTyList Γ) (quoteSTy α) (quoteSTy β)
        (quoteTerm a) (quoteTerm b)
  | Γ, _, @Term.fst _ α β p =>
      mkApp4 (mkConst ``Term.fst) (quoteSTyList Γ) (quoteSTy α) (quoteSTy β) (quoteTerm p)
  | Γ, _, @Term.snd _ α β p =>
      mkApp4 (mkConst ``Term.snd) (quoteSTyList Γ) (quoteSTy α) (quoteSTy β) (quoteTerm p)
  | Γ, _, .ratLit q => mkApp2 (mkConst ``Term.ratLit) (quoteSTyList Γ) (mkRatExpr q)
  | Γ, _, .pi => mkApp (mkConst ``Term.pi) (quoteSTyList Γ)
  | Γ, _, .intLit n => mkApp2 (mkConst ``Term.intLit) (quoteSTyList Γ) (toExpr n)
  | Γ, _, .intToReal e => mkApp2 (mkConst ``Term.intToReal) (quoteSTyList Γ) (quoteTerm e)
  | Γ, _, .intAdd a b => mkApp3 (mkConst ``Term.intAdd) (quoteSTyList Γ) (quoteTerm a) (quoteTerm b)
  | Γ, _, .intSub a b => mkApp3 (mkConst ``Term.intSub) (quoteSTyList Γ) (quoteTerm a) (quoteTerm b)
  | Γ, _, .intMul a b => mkApp3 (mkConst ``Term.intMul) (quoteSTyList Γ) (quoteTerm a) (quoteTerm b)
  | Γ, _, .intLe a b => mkApp3 (mkConst ``Term.intLe) (quoteSTyList Γ) (quoteTerm a) (quoteTerm b)
  | Γ, _, .intEq a b => mkApp3 (mkConst ``Term.intEq) (quoteSTyList Γ) (quoteTerm a) (quoteTerm b)
  | Γ, _, .boolLit b => mkApp2 (mkConst ``Term.boolLit) (quoteSTyList Γ) (toExpr b)
  | Γ, τ, .ifBool c t e =>
      mkApp5 (mkConst ``Term.ifBool) (quoteSTyList Γ) (quoteSTy τ)
        (quoteTerm c) (quoteTerm t) (quoteTerm e)
  | Γ, τ, .natRec n z step =>
      mkApp5 (mkConst ``Term.natRec) (quoteSTyList Γ) (quoteSTy τ)
        (mkNatLit n) (quoteTerm z) (quoteTerm step)
  | Γ, _, .unaryOp op e =>
      mkApp3 (mkConst ``Term.unaryOp) (quoteSTyList Γ) (quoteUnaryOp op) (quoteTerm e)
  | Γ, _, .binaryOp op a b =>
      mkApp4 (mkConst ``Term.binaryOp) (quoteSTyList Γ) (quoteBinaryOp op)
        (quoteTerm a) (quoteTerm b)
  | Γ, _, .powNat n e =>
      mkApp3 (mkConst ``Term.powNat) (quoteSTyList Γ) (mkNatLit n) (quoteTerm e)
  | Γ, _, .sboolLit b => mkApp2 (mkConst ``Term.sboolLit) (quoteSTyList Γ) (toExpr b)
  | Γ, _, .ltReal a b => mkApp3 (mkConst ``Term.ltReal) (quoteSTyList Γ) (quoteTerm a) (quoteTerm b)
  | Γ, _, .gtReal a b => mkApp3 (mkConst ``Term.gtReal) (quoteSTyList Γ) (quoteTerm a) (quoteTerm b)
  | Γ, _, .sNot x => mkApp2 (mkConst ``Term.sNot) (quoteSTyList Γ) (quoteTerm x)
  | Γ, _, .sAnd a b => mkApp3 (mkConst ``Term.sAnd) (quoteSTyList Γ) (quoteTerm a) (quoteTerm b)
  | Γ, _, .sOr a b => mkApp3 (mkConst ``Term.sOr) (quoteSTyList Γ) (quoteTerm a) (quoteTerm b)
  | Γ, _, .deriv f x => mkApp3 (mkConst ``Term.deriv) (quoteSTyList Γ) (quoteTerm f) (quoteTerm x)
  | Γ, _, .nthDeriv n f x =>
      mkApp4 (mkConst ``Term.nthDeriv) (quoteSTyList Γ) (mkNatLit n) (quoteTerm f) (quoteTerm x)
  | Γ, _, .integral01 f => mkApp2 (mkConst ``Term.integral01) (quoteSTyList Γ) (quoteTerm f)
  | Γ, _, .max01 f => mkApp2 (mkConst ``Term.max01) (quoteSTyList Γ) (quoteTerm f)
  | Γ, _, .min01 f => mkApp2 (mkConst ``Term.min01) (quoteSTyList Γ) (quoteTerm f)
  | Γ, _, .argmax01 f => mkApp2 (mkConst ``Term.argmax01) (quoteSTyList Γ) (quoteTerm f)
  | Γ, _, .argmin01 f => mkApp2 (mkConst ``Term.argmin01) (quoteSTyList Γ) (quoteTerm f)
  | Γ, _, .forall01 p => mkApp2 (mkConst ``Term.forall01) (quoteSTyList Γ) (quoteTerm p)
  | Γ, _, .exists01 p => mkApp2 (mkConst ``Term.exists01) (quoteSTyList Γ) (quoteTerm p)
  | Γ, _, .cutRoot f => mkApp2 (mkConst ``Term.cutRoot) (quoteSTyList Γ) (quoteTerm f)
  | Γ, _, .firstRoot f => mkApp2 (mkConst ``Term.firstRoot) (quoteSTyList Γ) (quoteTerm f)
  | Γ, _, .gaussianIntegral f =>
      mkApp2 (mkConst ``Term.gaussianIntegral) (quoteSTyList Γ) (quoteTerm f)
  | Γ, _, .gammaExpectation α f =>
      mkApp3 (mkConst ``Term.gammaExpectation) (quoteSTyList Γ) (quoteTerm α) (quoteTerm f)
  | Γ, _, .poissonExpectation rate f =>
      mkApp3 (mkConst ``Term.poissonExpectation) (quoteSTyList Γ) (quoteTerm rate) (quoteTerm f)

private def mkRoot01CertExpr (c : Smooth.Cert.Root01Cert) : Expr :=
  mkApp3 (mkConst ``Smooth.Cert.Root01Cert.mk)
    (mkNatLit c.p) (toExpr c.bracket) (toExpr c.prefixCells)

private def mkMax01CertExpr (c : Smooth.Cert.Max01Cert) : Expr :=
  mkAppN (mkConst ``Smooth.Cert.Max01Cert.mk) #[
    mkNatLit c.p,
    toExpr c.cells,
    toExpr c.witness,
    mkRatExpr c.lo,
    mkRatExpr c.hi
  ]

private partial def needsTermNorm? (e : Expr) : Bool :=
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn.constName? with
  | some ``Term.var | some ``Term.unitLit | some ``Term.ratLit | some ``Term.pi
  | some ``Term.intLit | some ``Term.boolLit | some ``Term.sboolLit => false
  | some ``Term.lam => if args.size >= 4 then needsTermNorm? args[3]! else true
  | some ``Term.pair => if args.size >= 5 then needsTermNorm? args[3]! || needsTermNorm? args[4]! else true
  | some ``Term.intToReal | some ``Term.sNot | some ``Term.integral01
  | some ``Term.max01 | some ``Term.min01 | some ``Term.argmax01 | some ``Term.argmin01
  | some ``Term.forall01 | some ``Term.exists01 | some ``Term.cutRoot | some ``Term.firstRoot
  | some ``Term.gaussianIntegral =>
      if args.size >= 2 then needsTermNorm? args[1]! else true
  | some ``Term.unaryOp | some ``Term.powNat =>
      if args.size >= 3 then needsTermNorm? args[2]! else true
  | some ``Term.intAdd | some ``Term.intSub | some ``Term.intMul
  | some ``Term.intLe | some ``Term.intEq
  | some ``Term.ltReal | some ``Term.gtReal | some ``Term.sAnd | some ``Term.sOr
  | some ``Term.deriv | some ``Term.gammaExpectation | some ``Term.poissonExpectation =>
      if args.size >= 3 then needsTermNorm? args[1]! || needsTermNorm? args[2]! else true
  | some ``Term.binaryOp | some ``Term.nthDeriv =>
      if args.size >= 4 then needsTermNorm? args[2]! || needsTermNorm? args[3]! else true
  | some ``Term.natRec =>
      if args.size >= 5 then needsTermNorm? args[3]! || needsTermNorm? args[4]! else true
  | _ => true

private partial def expandTermToConstructors (e : Expr) : MetaM Expr := do
  let e := (← whnf (← instantiateMVars e)).consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  let rebuildAt (idxs : List Nat) : MetaM Expr := do
    let mut args' := args
    for i in idxs do
      if i < args'.size then
        args' := args'.set! i (← expandTermToConstructors args'[i]!)
    return mkAppN fn args'
  match fn.constName? with
  | some ``Term.var | some ``Term.unitLit | some ``Term.ratLit | some ``Term.pi
  | some ``Term.intLit | some ``Term.boolLit | some ``Term.sboolLit =>
      return e
  | some ``Term.intToReal | some ``Term.sNot | some ``Term.integral01
  | some ``Term.max01 | some ``Term.min01 | some ``Term.argmax01 | some ``Term.argmin01
  | some ``Term.forall01 | some ``Term.exists01 | some ``Term.cutRoot | some ``Term.firstRoot
  | some ``Term.gaussianIntegral =>
      rebuildAt [1]
  | some ``Term.unaryOp | some ``Term.powNat =>
      rebuildAt [2]
  | some ``Term.lam | some ``Term.fst | some ``Term.snd =>
      rebuildAt [3]
  | some ``Term.intAdd | some ``Term.intSub | some ``Term.intMul
  | some ``Term.intLe | some ``Term.intEq
  | some ``Term.ltReal | some ``Term.gtReal | some ``Term.sAnd | some ``Term.sOr
  | some ``Term.deriv | some ``Term.gammaExpectation | some ``Term.poissonExpectation =>
      rebuildAt [1, 2]
  | some ``Term.binaryOp | some ``Term.nthDeriv =>
      rebuildAt [2, 3]
  | some ``Term.app | some ``Term.letE | some ``Term.pair | some ``Term.natRec =>
      rebuildAt [3, 4]
  | some ``Term.ifBool =>
      rebuildAt [2, 3, 4]
  | _ => return e

private def mkDenoteDefEq (τExpr lhs rhs : Expr) : MetaM Expr := do
  let lhsDen := mkApp4 (mkConst ``Term.denote) mkNilSTy τExpr lhs mkDenoteEnvNil
  let rhsDen := mkApp4 (mkConst ``Term.denote) mkNilSTy τExpr rhs mkDenoteEnvNil
  let eqTy ← mkEq lhsDen rhsDen
  mkExpectedTypeHint (← mkEqRefl rhsDen) eqTy

private def normalizeClosedTerm? (τExpr tExpr : Expr) : MetaM (Option (Expr × Expr)) := do
  let tExpr := (← instantiateMVars tExpr).consumeMData
  if !needsTermNorm? tExpr then
    return none
  try
    let tRaw ← expandTermToConstructors tExpr
    if !needsTermNorm? tRaw then
      if tRaw == tExpr then
        return none
      return some (tRaw, ← mkDenoteDefEq τExpr tRaw tExpr)
    let nLit16 := mkNatLit 16
    let sigmaApp16 := mkApp3 (mkConst ``betaNormSigma) τExpr nLit16 tRaw
    let ⟨_, tNorm⟩ ← evalBetaNormSigma sigmaApp16
    let tNormExpr := quoteTerm tNorm
    if tNormExpr == tRaw then
      if tRaw == tExpr then
        return none
      return some (tRaw, ← mkDenoteDefEq τExpr tRaw tExpr)
    let mut fuelUsed : Nat := 16
    for k in [1, 2, 3, 4, 5, 6, 8, 12] do
      let sigmaAppK := mkApp3 (mkConst ``betaNormSigma) τExpr (mkNatLit k) tRaw
      let ⟨_, tNormK⟩ ← evalBetaNormSigma sigmaAppK
      if quoteTerm tNormK == tNormExpr then
        fuelUsed := k
        break
    let nLit := mkNatLit fuelUsed
    let betaApp := mkAppN (mkConst ``betaNorm) #[mkNilSTy, τExpr, nLit, tExpr]
    let eqTy ← mkEq betaApp tNormExpr
    let hRefl ← mkEqRefl tNormExpr
    let lemmaLevels := (collectLevelParams {} eqTy).params.toList
    let lemmaName ← withOptions (Elab.async.set · false) do
      mkAuxLemma lemmaLevels eqTy hRefl
    let hEq := Lean.mkConst lemmaName (lemmaLevels.map .param)
    let hBeta := mkAppN (mkConst ``denote_betaNorm) #[mkNilSTy, τExpr, nLit, tExpr, mkDenoteEnvNil]
    let denoteFn := mkLambda `u .default
      (mkApp2 (mkConst ``Smooth.Lang.Term) mkNilSTy τExpr)
      (mkApp4 (mkConst ``Term.denote) mkNilSTy τExpr (mkBVar 0) mkDenoteEnvNil)
    let hCongr ← mkCongrArg denoteFn (← mkEqSymm hEq)
    let hDen ← mkEqTrans hCongr hBeta
    return some (tNormExpr, hDen)
  catch _ =>
    return none

private partial def isPureTermFast? (tExpr : Expr) : MetaM Bool := do
  let t ← whnf tExpr
  if t.isAppOf ``Term.var || t.isAppOf ``Term.unitLit || t.isAppOf ``Term.ratLit ||
      t.isAppOf ``Term.pi || t.isAppOf ``Term.intLit || t.isAppOf ``Term.boolLit ||
      t.isAppOf ``Term.sboolLit then
    return true
  if t.isAppOf ``Term.integral01 || t.isAppOf ``Term.max01 || t.isAppOf ``Term.min01 ||
      t.isAppOf ``Term.argmax01 || t.isAppOf ``Term.argmin01 || t.isAppOf ``Term.forall01 ||
      t.isAppOf ``Term.exists01 || t.isAppOf ``Term.cutRoot || t.isAppOf ``Term.firstRoot then
    return false
  let fn := t.getAppFn
  let args := t.getAppArgs
  let check1 (i : Nat) : MetaM Bool :=
    match args[i]? with | some e => isPureTermFast? e | none => pure false
  let check2 (i j : Nat) : MetaM Bool := do
    match args[i]?, args[j]? with
    | some a, some b => do
        if ← isPureTermFast? a then isPureTermFast? b else pure false
    | _, _ => pure false
  let check3 (i j k : Nat) : MetaM Bool := do
    match args[i]?, args[j]?, args[k]? with
    | some a, some b, some c => do
        if ← isPureTermFast? a then
          if ← isPureTermFast? b then isPureTermFast? c else pure false
        else pure false
    | _, _, _ => pure false
  match fn.constName? with
  | some ``Term.lam | some ``Term.fst | some ``Term.snd => check1 3
  | some ``Term.app | some ``Term.letE | some ``Term.pair | some ``Term.natRec => check2 3 4
  | some ``Term.intToReal | some ``Term.sNot | some ``Term.gaussianIntegral => check1 1
  | some ``Term.intAdd | some ``Term.intSub | some ``Term.intMul
  | some ``Term.intLe | some ``Term.intEq
  | some ``Term.ltReal | some ``Term.gtReal | some ``Term.sAnd | some ``Term.sOr
  | some ``Term.deriv | some ``Term.gammaExpectation | some ``Term.poissonExpectation => check2 1 2
  | some ``Term.ifBool => check3 2 3 4
  | some ``Term.unaryOp | some ``Term.powNat => check1 2
  | some ``Term.binaryOp | some ``Term.nthDeriv => check2 2 3
  | _ => return false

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

private partial def dischargeContinuousOnGoal (mvar : MVarId) : MetaM Unit := do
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

private def dischargeDifferentiableOnGoal (mvar : MVarId) : MetaM Unit := do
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
        Smooth.Tactic.localContDiff_snd_prod_univ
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

private def mkBoolTrueProof (native : Bool) (chkExpr : Expr) : MetaM Expr := do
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

private def dischargeContinuousOnReflective (native : Bool) (cfgExpr f : Expr) (mvar : MVarId) :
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

/-! ### Pretty Printing for `SInterval` -/

private def stripTrailingZeros (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (· == '0')).reverse

private def padLeftZeros (n : Nat) (s : String) : String :=
  if s.length >= n then s
  else String.ofList (List.replicate (n - s.length) '0') ++ s

private def ratToDecimalOutward (q : Rat) (roundUp : Bool) (digits : Nat := 10) : String :=
  if q == 0 then "0"
  else
    let isNeg := q < 0
    let qAbs := if isNeg then -q else q
    let num : Nat := qAbs.num.natAbs
    let den : Nat := qAbs.den
    let scale : Nat := 10 ^ digits
    let scaled := num * scale
    let roundAway := if isNeg then !roundUp else roundUp
    let k : Nat :=
      if roundAway then (scaled + den - 1) / den
      else scaled / den
    let intPart := k / scale
    let fracPart := k % scale
    let sign := if isNeg && k != 0 then "-" else ""
    if fracPart == 0 then s!"{sign}{intPart}"
    else
      let fracStr := stripTrailingZeros (padLeftZeros digits (toString fracPart))
      s!"{sign}{intPart}.{fracStr}"

private def ratToDecimalString (q : Rat) (digits : Nat := 10) : String :=
  ratToDecimalOutward q false digits

private def formatEBound (p : Nat) (isUpper : Bool) : EBound → String
  | .negInf => "-∞"
  | .posInf => "+∞"
  | .finite z => ratToDecimalOutward (BinaryGrid.toRat p z) isUpper

/-- Pretty-print an `SInterval` at precision `p` using outward-rounded decimals. -/
def formatSInterval (p : Nat) (I : SInterval) : String :=
  if I.isEmpty then "∅ (empty)"
  else s!"[{formatEBound p false I.lo}, {formatEBound p true I.hi}]"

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

/-! ### Smoke Tests & Axiom Hygiene Checks -/

section Tests

open Smooth.Lang

theorem smoke_sqrt2_mem_Icc :
    Real.sqrt 2 ∈ Set.Icc (1414213 / 1000000 : ℝ) (1414214 / 1000000) := by
  smooth_bound

theorem smoke_forall_exp_sub_id :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.exp x - x := by
  smooth_decide

theorem smoke_iteratedDeriv3_sin_exp :
    iteratedDeriv 3 (fun x => Real.sin (Real.exp x)) 0 ∈
      Set.Icc (-2525 / 1000 : ℝ) (-2524 / 1000) := by
  smooth_decide

theorem smoke_integral01_exp_neg_sq :
    (∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2))) ∈ Set.Icc (70 / 100 : ℝ) (79 / 100) := by
  smooth_decide

theorem smoke_config_override :
    Real.sqrt 2 ∈ Set.Icc (14142135 / 10000000 : ℝ) (14142136 / 10000000) := by
  smooth_decide (prec := 32) (quadDepth := 5) (optSteps := 64)

theorem smoke_one_sided_bound :
    (1414213 / 1000000 : ℝ) ≤ Real.sqrt 2 := by
  smooth_bound

theorem smoke_one_sided_upper :
    Real.cos 1 ≤ (0.6 : ℝ) := by
  smooth_bound

theorem smoke_arith_endpoints :
    Real.exp 1 ∈ Set.Icc (2 + 7 / 10 : ℝ) (2 + 8 / 10) := by
  smooth_bound

theorem smoke_and_bounds :
    (-((2525 : ℝ) / 1000)) ≤ iteratedDeriv 3 (fun x => Real.sin (Real.exp x)) 0 ∧
      iteratedDeriv 3 (fun x => Real.sin (Real.exp x)) 0 ≤ (-2524 / 1000 : ℝ) := by
  smooth_bound

theorem smoke_integral_Iab :
    (∫ x in (0 : ℝ)..2, Real.exp (-(x ^ 2))) ∈ Set.Icc (80 / 100 : ℝ) (96 / 100) := by
  smooth_decide

theorem smoke_forall_Iab_log :
    ∀ x ∈ Set.Icc (1 : ℝ) 2, 0 < Real.log x + 1 := by
  smooth_decide

theorem smoke_forall_nested_2d :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (x * y < 2) ∧ (x + y ∈ Set.Icc (-1 : ℝ) 3) := by
  smooth_decide

theorem smoke_exists_Icc01 :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, Real.cos x < x := by
  smooth_decide

theorem smoke_compound_sAnd :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.exp x - x) ∧
      ((∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2))) < 0.8) := by
  smooth_decide

theorem smoke_deriv_log :
    _root_.deriv (fun x => Real.log (x ^ 2 + 1)) 1 ∈ Set.Icc (99 / 100 : ℝ) (101 / 100) := by
  smooth_decide

theorem smoke_pi_bound :
    Real.pi ∈ Set.Icc (314159 / 100000 : ℝ) (314160 / 100000) := by
  smooth_bound

theorem smoke_open_interval_and_ne :
    Real.sqrt 2 ∈ Set.Ioo (1.4 : ℝ) 1.5 ∧ Real.exp 1 ≠ 2.7 := by
  constructor
  · smooth_decide
  · smooth_decide

theorem smoke_arctan_and_gamma :
    Real.arctan 1 ∈ Set.Icc (78 / 100 : ℝ) (79 / 100) ∧
      Real.Gamma (3 / 2 : ℝ) ∈ Set.Icc (88 / 100 : ℝ) (89 / 100) := by
  constructor
  · smooth_bound
  · smooth_bound

theorem smoke_swapped_and_ge_bounds :
    Real.sqrt 2 ≤ (1414214 / 1000000 : ℝ) ∧ (1414213 / 1000000 : ℝ) ≤ Real.sqrt 2 := by
  smooth_bound

theorem smoke_ge_bound :
    Real.sqrt 2 ≥ (1.4 : ℝ) := by
  smooth_bound

theorem smoke_compound_sOr :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, Real.exp x < 0) ∨
      ((∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2))) < 0.8) := by
  smooth_decide

theorem smoke_native_mode :
    Real.sqrt 2 ∈ Set.Icc (1414213 / 1000000 : ℝ) (1414214 / 1000000) := by
  smooth_decide!

theorem smoke_native_high_prec :
    Real.sqrt 2 ∈ Set.Icc (1414213562 / 1000000000 : ℝ) (1414213563 / 1000000000) := by
  smooth_decide!

theorem smoke_fresnel_sin_integral :
    (∫ x in (0 : ℝ)..1, Real.sin (x ^ 2)) ∈ Set.Icc (30 / 100 : ℝ) (33 / 100) := by
  smooth_decide

theorem smoke_second_deriv_parametric_integral :
    iteratedDeriv 2 (fun t : ℝ => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1 ∈
      Set.Icc (718 / 1000 : ℝ) (719 / 1000) := by
  smooth_decide

theorem smoke_max_sin_sub_sq :
    sSup ((fun x => Real.sin (2 * x) - x ^ 2) '' Set.Icc (0 : ℝ) 1) ∈
      Set.Icc (592 / 1000 : ℝ) (593 / 1000) := by
  smooth_decide

theorem smoke_dottie_number :
    ∃! r ∈ Set.Icc (73908 / 100000 : ℝ) (73909 / 100000), Real.cos r = r := by
  smooth_decide

theorem smoke_unique_root_left_endpoint :
    ∃! r ∈ Set.Icc (0 : ℝ) 1, r = 0 := by
  smooth_decide

theorem smoke_unique_root_right_endpoint :
    ∃! r ∈ Set.Icc (0 : ℝ) 1, r - 1 = 0 := by
  smooth_decide

theorem smoke_unique_root_vanishing_deriv_endpoint :
    ∃! r ∈ Set.Icc (0 : ℝ) 1, r ^ 3 = 0 := by
  smooth_decide

theorem smoke_unique_root_vanishing_deriv_interior :
    ∃! r ∈ Set.Icc (-1 : ℝ) 1, r ^ 3 = 0 := by
  smooth_decide

theorem smoke_integral_three_captured_vars :
    iteratedDeriv 1 (fun a : ℝ => iteratedDeriv 1 (fun b : ℝ => iteratedDeriv 1 (fun c : ℝ =>
      ∫ x in (0 : ℝ)..1, a * b * c * x) 1) 1) 1 ∈ Set.Icc (49 / 100 : ℝ) (51 / 100) := by
  smooth_decide

theorem smoke_opt_budget_honored :
    sSup ((fun x => Real.sin (2 * x) - x ^ 2) '' Set.Icc (0 : ℝ) 1) ∈
      Set.Icc (592 / 1000 : ℝ) (593 / 1000) := by
  smooth_decide (optSteps := 512)

/-- error: smooth_decide failed to certify bound [0.592, 0.593]; computed enclosure at prec 24: [0.5914709568, 1]
Blocking: both endpoints of the enclosure. Try a larger `prec`, `quadDepth`, or `optSteps`; `smooth_bound?` reports the tightest bound it can prove. -/
#guard_msgs in
example :
    sSup ((fun x => Real.sin (2 * x) - x ^ 2) '' Set.Icc (0 : ℝ) 1) ∈
      Set.Icc (592 / 1000 : ℝ) (593 / 1000) := by
  smooth_decide (optSteps := 0)

/-- error: smooth_decide failed to certify bound [0.314, 0.315]; computed enclosure at prec 24: [0, 1]
Blocking: both endpoints of the enclosure. Try a larger `prec`, `quadDepth`, or `optSteps`; `smooth_bound?` reports the tightest bound it can prove. -/
#guard_msgs in
example :
    sInf { x ∈ Set.Icc (0 : ℝ) 1 | Real.cos (5 * x) ≤ 0 } ∈
      Set.Icc (314 / 1000 : ℝ) (315 / 1000) := by
  smooth_decide (rootSteps := 0)

/--
error: smooth_decide failed to certify positivity of smooth boolean; computed enclosure at prec 48: [-1, -1]
Counterexample candidate: x = 2.0625 (the evaluator gives the body a negative score there).
-/
#guard_msgs in
example : ∀ x ∈ Set.Icc (1 : ℝ) 3, x < 2 := by
  smooth_decide

/-- info: Tightest kernel-checked decimal bound: Set.Icc (1.41421356237309 : ℝ) 1.4142135623731 -/
#guard_msgs in
example : Real.sqrt 2 ∈ Set.Icc (14 / 10 : ℝ) (15 / 10) := by
  smooth_bound?

theorem smoke_reflective_integral_tan :
    (smooth[ integral01 (fun x => tan (x / 2)) ] : Term [] smooth_ty[ R ]).denote .nil ∈
      Set.Icc (13 / 50 : ℝ) (27 / 100) := by
  smooth_decide

theorem smoke_reflective_first_root_witness :
    (smooth[ firstRoot (fun x => (x - 0.1) ^ 2 - 0.0001) ] : Term [] smooth_ty[ R ]).denote .nil ∈
      Set.Icc (89 / 1000 : ℝ) (91 / 1000) := by
  smooth_decide

theorem smoke_reflective_cut_root_antitone :
    (smooth[ cutRoot (fun x => 2 - exp x - x ^ 3) ] : Term [] smooth_ty[ R ]).denote .nil ∈
      Set.Icc (58 / 100 : ℝ) (60 / 100) := by
  smooth_decide

theorem smoke_reflective_forall_sbool :
    0 < (smooth[ forall01 (fun x => 0 < log (2 + sin x)) ] :
      Term [] smooth_ty[ SBool ]).denote .nil := by
  smooth_decide

theorem smoke_nested_integral_captured :
    (smooth[ integral01 (fun x => integral01 (fun y => tan ((x + y) / 4))) ] :
      Term [] smooth_ty[ R ]).denote .nil ∈ Set.Icc (1 / 4 : ℝ) (27 / 100) := by
  smooth_decide

theorem smoke_nested_integral_mathlib :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.tan ((x + y) / 4)) ∈
      Set.Icc (1 / 4 : ℝ) (27 / 100) := by
  smooth_decide

theorem smoke_first_root_cos5 :
    sInf { x ∈ Set.Icc (0 : ℝ) 1 | Real.cos (5 * x) ≤ 0 } ∈
      Set.Icc (314 / 1000 : ℝ) (315 / 1000) := by
  smooth_decide

theorem smoke_gaussian_fourth_moment :
    (∫ x, x ^ 4 ∂(ProbabilityTheory.gaussianReal 0 1)) ∈ Set.Icc (299 / 100 : ℝ) (301 / 100) := by
  smooth_decide

theorem smoke_gaussian_cos_expectation :
    (∫ x, Real.cos x ∂(ProbabilityTheory.gaussianReal 0 1)) ∈ Set.Icc (60 / 100 : ℝ) (62 / 100) := by
  smooth_decide

theorem smoke_poisson_inv_expectation :
    (∑' n : ℕ, Real.exp (-2) * (2 ^ n / (Nat.factorial n : ℝ)) * (1 / ((n : ℝ) + 1))) ∈
      Set.Icc (432 / 1000 : ℝ) (433 / 1000) := by
  smooth_decide

private def smokeHausdorffDef : Term [] smooth_ty[ R ] := smooth[
  (fun (a b : R × R) =>
    max (max01 (fun x => -(max01 (fun t => -(abs ((a.1 + (a.2 - a.1) * x) - (b.1 + (b.2 - b.1) * t)))))))
        (max01 (fun t => -(max01 (fun x => -(abs ((a.1 + (a.2 - a.1) * x) - (b.1 + (b.2 - b.1) * t))))))))
    (0, 1) (1 / 2, 2)
]

theorem smoke_hausdorff_dsl :
    smokeHausdorffDef.denote .nil ∈ Set.Icc (9 / 10 : ℝ) (11 / 10) := by
  smooth_decide

private def smokeRaytraceDef : Term [] smooth_ty[ R ] := smooth[
  (fun (c : R) (rayDir : R × R) =>
    let scale := fun (t : R) (v : R × R) => (t * v.1, t * v.2);
    let tStar := firstRoot (fun t => let p := scale t rayDir; (p.1 - 1) ^ 2 + (p.2 - c) ^ 2 - 1);
    let hit := scale tStar rayDir;
    let nx := deriv (fun z => (z - 1) ^ 2 + (hit.2 - c) ^ 2 - 1) hit.1;
    nx ^ 2 + tStar)
    (-0.75) (1, 0)
]

theorem smoke_raytrace_dsl :
    smokeRaytraceDef.denote .nil ∈ Set.Icc (200 / 100 : ℝ) (220 / 100) := by
  smooth_decide

#smooth_eval smooth[ sqrt 2 ]

/-- info: #smooth_eval (prec := 24): computed interval [0.9922180771, 1] (regularity unchecked) [sbool score: positive] -/
#guard_msgs in
#smooth_eval smooth[ forall01 (fun x => x < exp x) ]

-- This nonmonotone input violates the hypotheses for the cutRoot enclosure.
/-- info: #smooth_eval (prec := 24): computed interval [0.875, 0.875] (regularity unchecked) -/
#guard_msgs in
#smooth_eval smooth[ cutRoot (fun x => (x - 0.125) * (x - 0.375) * (0.875 - x)) ]

#smooth_eval (prec := 32) smooth[ integral01 (fun x => exp (-(x ^ 2))) ]
#smooth_eval smooth[ deriv (fun x => sin (exp x)) 0 ]

private meta def assertExtractRat (stx : Lean.TSyntax `term) (expected : Rat) :
    Lean.Elab.Command.CommandElabM Unit :=
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm stx (some (Lean.mkConst ``Real))
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    let some (q, pf) ← Smooth.Tactic.extractRatExpr e
      | throwError "assertExtractRat failed on {e}"
    if q != expected then
      throwError "assertExtractRat: expected {expected}, got {q}"
    Lean.Meta.check pf
    let qExpr := Smooth.Tactic.mkRatExpr q
    let castExpr ← Lean.Meta.mkAppOptM ``Rat.cast #[some (Lean.mkConst ``Real), none, some qExpr]
    let expTy ← Lean.Meta.mkEq castExpr e
    let actTy ← Lean.Meta.inferType pf
    if !(← Lean.Meta.isDefEq actTy expTy) then
      throwError "assertExtractRat: proof type mismatch"

private meta def assertProveTermRegular (stx : Lean.TSyntax `term) :
    Lean.Elab.Command.CommandElabM Unit :=
  Lean.Elab.Command.liftTermElabM do
    let tm ← Lean.Elab.Term.elabTerm stx none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let tm ← Lean.instantiateMVars tm
    let cfgExpr := Smooth.Tactic.mkEvalConfigExpr {}
    let pf ← Smooth.Tactic.proveTermRegular cfgExpr tm
    Lean.Meta.check pf

local elab "#test_extract_rat_suite" : command => do
  assertExtractRat (← `((1414213 / 1000000 : ℝ))) (1414213 / 1000000)
  assertExtractRat (← `((-248 / 100 : ℝ))) (-248 / 100)
  assertExtractRat (← `((0.5 : ℝ))) (1 / 2)
  assertExtractRat (← `((3 : ℝ))) 3
  assertExtractRat (← `(-((2525 : ℝ) / 1000))) (-2525 / 1000)
  assertExtractRat (← `((2 : ℝ) ^ (-2 : ℤ) + (1 / 4 : ℝ))) (1 / 2)

#test_extract_rat_suite

local elab "#test_prove_regular " stx:term : command =>
  assertProveTermRegular stx

#test_prove_regular smooth[ max01 (fun x => sin x - x ^ 2) ]
#test_prove_regular smooth[ min01 (fun x => exp x + cos x) ]
#test_prove_regular smooth[ argmax01 (fun x => x - x ^ 2) ]
#test_prove_regular smooth[ argmin01 (fun x => (x - 0.5) ^ 2) ]
#test_prove_regular smooth[ cutRoot (fun x => cos x - x) ]
#test_prove_regular smooth[ firstRoot (fun x => cos x - x) ]
#test_prove_regular smooth[
  let p := (integral01 (fun x => x ^ 2), max01 (fun x => x));
  let s := p.1 + p.2;
  integral01 (fun t => s + t) ]
#test_prove_regular smooth[
  !(forall01 (fun x => x < exp x)) || (gtReal (integral01 (fun x => exp (-x))) 0) ]

private meta def assertStandardAxioms (thmNames : List Lean.Name) :
    Lean.Elab.Command.CommandElabM Unit := do
  for nm in thmNames do
    let axs ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms nm)
    for ax in axs do
      if ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
        throwError "theorem '{nm}' depends on non-standard axiom '{ax}'"

local elab "#check_smooth_decide_axioms" : command =>
  assertStandardAxioms [
    ``Smooth.Tactic.smoke_sqrt2_mem_Icc,
    ``Smooth.Tactic.smoke_forall_exp_sub_id,
    ``Smooth.Tactic.smoke_iteratedDeriv3_sin_exp,
    ``Smooth.Tactic.smoke_integral01_exp_neg_sq,
    ``Smooth.Tactic.smoke_config_override,
    ``Smooth.Tactic.smoke_one_sided_bound,
    ``Smooth.Tactic.smoke_one_sided_upper,
    ``Smooth.Tactic.smoke_arith_endpoints,
    ``Smooth.Tactic.smoke_and_bounds,
    ``Smooth.Tactic.smoke_integral_Iab,
    ``Smooth.Tactic.smoke_forall_Iab_log,
    ``Smooth.Tactic.smoke_forall_nested_2d,
    ``Smooth.Tactic.smoke_exists_Icc01,
    ``Smooth.Tactic.smoke_compound_sAnd,
    ``Smooth.Tactic.smoke_deriv_log,
    ``Smooth.Tactic.smoke_pi_bound,
    ``Smooth.Tactic.smoke_open_interval_and_ne,
    ``Smooth.Tactic.smoke_arctan_and_gamma,
    ``Smooth.Tactic.smoke_swapped_and_ge_bounds,
    ``Smooth.Tactic.smoke_ge_bound,
    ``Smooth.Tactic.smoke_compound_sOr,
    ``Smooth.Tactic.smoke_fresnel_sin_integral,
    ``Smooth.Tactic.smoke_second_deriv_parametric_integral,
    ``Smooth.Tactic.smoke_max_sin_sub_sq,
    ``Smooth.Tactic.smoke_dottie_number,
    ``Smooth.Tactic.smoke_reflective_integral_tan,
    ``Smooth.Tactic.smoke_reflective_first_root_witness,
    ``Smooth.Tactic.smoke_reflective_cut_root_antitone,
    ``Smooth.Tactic.smoke_reflective_forall_sbool,
    ``Smooth.Tactic.smoke_nested_integral_captured,
    ``Smooth.Tactic.smoke_nested_integral_mathlib,
    ``Smooth.Tactic.smoke_first_root_cos5,
    ``Smooth.Tactic.smoke_unique_root_left_endpoint,
    ``Smooth.Tactic.smoke_unique_root_right_endpoint,
    ``Smooth.Tactic.smoke_unique_root_vanishing_deriv_endpoint,
    ``Smooth.Tactic.smoke_unique_root_vanishing_deriv_interior,
    ``Smooth.Tactic.smoke_integral_three_captured_vars,
    ``Smooth.Tactic.smoke_opt_budget_honored,
    ``Smooth.Tactic.smoke_gaussian_fourth_moment,
    ``Smooth.Tactic.smoke_gaussian_cos_expectation,
    ``Smooth.Tactic.smoke_poisson_inv_expectation,
    ``Smooth.Tactic.smoke_hausdorff_dsl,
    ``Smooth.Tactic.smoke_raytrace_dsl
  ]

#check_smooth_decide_axioms

end Tests

end Smooth.Tactic
