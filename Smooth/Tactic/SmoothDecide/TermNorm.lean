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

/-!
# Term Quoting, Evaluation, and Normalization (`Smooth.Tactic.SmoothDecide.TermNorm`)

Rational expression extraction (`extractRatExpr`), `MetaM` `evalExpr` wrappers, `Term` quoting,
closed-term β-ζ-ι normalization (`normalizeClosedTerm?`), and fast `IsPureTerm` checking.
-/

namespace Smooth.Tactic

public meta section

open Lean Meta Elab Term Tactic Command
open Smooth Smooth.Lang Smooth.Cert
open FloatLib.Numerics.Interval

def mkNilShape : Expr :=
  mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)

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

def mkRoot01CertExpr (c : Smooth.Cert.Root01Cert) : Expr :=
  mkApp3 (mkConst ``Smooth.Cert.Root01Cert.mk)
    (mkNatLit c.p) (toExpr c.bracket) (toExpr c.prefixCells)

def mkMax01CertExpr (c : Smooth.Cert.Max01Cert) : Expr :=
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

partial def expandTermToConstructors (e : Expr) : MetaM Expr := do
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

def normalizeClosedTerm? (τExpr tExpr : Expr) : MetaM (Option (Expr × Expr)) := do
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

partial def isPureTermFast? (tExpr : Expr) : MetaM Bool := do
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


end

end Smooth.Tactic
