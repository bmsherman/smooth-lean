module

public import Smooth.Tactic.Reify.Lemmas
public meta import Smooth.Lang.Syntax
public meta import Smooth.Lang.Denote
public meta import Smooth.Tactic.Rat
public meta import Lean

/-!
# Probability Reification & Shared Reifier Types (`Smooth.Tactic.Reify.Prob`)

Core reifier result structures (`ReifyResult`, `GoalKind`, `UniqueRootInfo`, `GoalReify`,
`RealCoreRes`), expression pattern matchers, positivity/inequality side-goal provers, and
Poisson/Gamma expectation reifiers.
-/

namespace Smooth.Tactic

public meta section

open Lean Meta
open Smooth.Lang

/-- Result of reifying a proposition or subexpression into a `Smooth.Lang.Term`. -/
structure ReifyResult where
  term  : Expr
  proof : Expr
  deriving Inhabited

/-- Classification of reified proposition goals. -/
inductive GoalKind where
  | realPos
  | realIcc
  | forall01
  | exists01
  | sboolConj
  | sboolDisj
  | uniqueRoot
  deriving Inhabited, BEq, Repr

/-- Information extracted from a unique-root goal `∃! r ∈ Set.Icc lo hi, lhs r = rhs r`. -/
structure UniqueRootInfo where
  fTerm      : Expr
  fExpr      : Expr
  fEqProof   : Expr
  lo         : Expr
  hi         : Expr
  loRat?     : Option Rat := none
  hiRat?     : Option Rat := none
  loEqProof? : Option Expr := none
  hiEqProof? : Option Expr := none
  deriving Inhabited

/-- Result of reifying a top-level proposition `P : Prop`. -/
structure GoalReify where
  kind        : GoalKind
  term        : Expr
  proof       : Expr
  lo?         : Option Expr := none
  hi?         : Option Expr := none
  loRat?      : Option Rat := none
  hiRat?      : Option Rat := none
  uniqueRoot? : Option UniqueRootInfo := none
  deriving Inhabited

def GoalReify.toReifyResult (g : GoalReify) : ReifyResult :=
  ⟨g.term, g.proof⟩

structure RealCoreRes where
  term  : Expr
  proof : Expr
  rat?  : Option (Rat × Expr) := none

def mkSTyExpr : STy → Expr
  | .unit => mkConst ``STy.unit
  | .real => mkConst ``STy.real
  | .sbool => mkConst ``STy.sbool
  | .int => mkConst ``STy.int
  | .bool => mkConst ``STy.bool
  | .prod α β => mkApp2 (mkConst ``STy.prod) (mkSTyExpr α) (mkSTyExpr β)
  | .fn α β => mkApp2 (mkConst ``STy.fn) (mkSTyExpr α) (mkSTyExpr β)

def mkNilSTy : Expr :=
  mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``STy)

def mkSTyList (tys : List STy) : Expr :=
  tys.foldr (fun t acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) (mkSTyExpr t) acc)
    mkNilSTy

def mkDenoteEnvNil : Expr :=
  mkConst ``DenoteEnv.nil

def mkDenoteEnvCons (τExpr γExpr valExpr envExpr : Expr) : Expr :=
  mkAppN (mkConst ``DenoteEnv.cons) #[τExpr, γExpr, valExpr, envExpr]

/-- Build the `[0, 1] → [a, b]` affine rescaling lambda over `tfTerm : Term γ (.fn .real codTy)`. -/
def mkRescaledFnTerm (γExpr codTy taExpr tbExpr tfTerm : Expr) : Expr :=
  let rTy := mkSTyExpr .real
  let fnRC := mkApp2 (mkConst ``STy.fn) rTy codTy
  let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) rTy γExpr
  let wkStep := mkAppN (mkConst ``Wk.step) #[γExpr, γExpr, rTy, mkApp (mkConst ``Wk.id) γExpr]
  let tfWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, fnRC, wkStep, tfTerm]
  let taWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, rTy, wkStep, taExpr]
  let tbWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, rTy, wkStep, tbExpr]
  let var0 := mkApp3 (mkConst ``Term.var) γ1 rTy (mkApp2 (mkConst ``Member.here) rTy γExpr)
  let diffBA := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.sub, tbWk, taWk]
  let scaled := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.mul, diffBA, var0]
  let arg := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.add, taWk, scaled]
  let appTerm := mkAppN (mkConst ``Term.app) #[γ1, rTy, codTy, tfWk, arg]
  mkAppN (mkConst ``Term.lam) #[γExpr, rTy, codTy, appTerm]


def mkRatLitRes (γExpr envExpr : Expr) (q : Rat) (rExpr hCast : Expr) :
    MetaM RealCoreRes := do
  let qExpr := mkRatExpr q
  let t := mkApp2 (mkConst ``Term.ratLit) γExpr qExpr
  let pf := mkAppN (mkConst ``reify_ratLit) #[γExpr, envExpr, qExpr, rExpr, hCast]
  return ⟨t, pf, some (q, hCast)⟩

private def tryReifyNatCast (γExpr envExpr e nExpr : Expr) : MetaM (Option RealCoreRes) := do
  let some n ← evalNatLit? nExpr | return none
  let q : Rat := (n : Rat)
  let nLit := mkNatLit n
  if ← isDefEq nLit nExpr then
    let hCast := mkApp (mkConst ``ratCast_natLit) nLit
    if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal (mkRatExpr q)) e) then
      return some (← mkRatLitRes γExpr envExpr q e hCast)
  return none

private def tryReifyIntCast (γExpr envExpr e zExpr : Expr) : MetaM (Option RealCoreRes) := do
  let some z ← evalIntLit? zExpr | return none
  let q : Rat := (z : Rat)
  let zLit := toExpr z
  if ← isDefEq zLit zExpr then
    let hCast := mkApp (mkConst ``ratCast_intLit) zLit
    if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal (mkRatExpr q)) e) then
      return some (← mkRatLitRes γExpr envExpr q e hCast)
  return none

private def tryReifyRatCast (γExpr envExpr e qArg : Expr) : MetaM (Option RealCoreRes) := do
  let some q ← evalRatLit? qArg | return none
  let qExpr := mkRatExpr q
  let hq ← mkRatDecideEq qExpr qArg
  let instRC ← synthInstance (mkApp (mkConst ``RatCast [Level.zero]) (mkConst ``Real))
  let ratCastFn := mkApp2 (mkConst ``Rat.cast [Level.zero]) (mkConst ``Real) instRC
  let hCast ← mkCongrArg ratCastFn hq
  if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
    return some (← mkRatLitRes γExpr envExpr q e hCast)
  return none

def tryReifyAtomicRat (γExpr envExpr e : Expr) : MetaM (Option RealCoreRes) := do
  let e := e.consumeMData
  match_expr e with
  | Zero.zero _ _ =>
      let instDR ← synthInstance (mkApp (mkConst ``DivisionRing [Level.zero]) (mkConst ``Real))
      let hCast := mkApp2 (mkConst ``Rat.cast_zero [Level.zero]) (mkConst ``Real) instDR
      if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal (mkRatExpr 0)) e) then
        return some (← mkRatLitRes γExpr envExpr 0 e hCast)
      return none
  | One.one _ _ =>
      let instDR ← synthInstance (mkApp (mkConst ``DivisionRing [Level.zero]) (mkConst ``Real))
      let hCast := mkApp2 (mkConst ``Rat.cast_one [Level.zero]) (mkConst ``Real) instDR
      if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal (mkRatExpr 1)) e) then
        return some (← mkRatLitRes γExpr envExpr 1 e hCast)
      return none
  | OfNat.ofNat _ nExpr _ =>
      let some n ← evalNatLit? nExpr | return none
      let q : Rat := (n : Rat)
      let qExpr := mkRatExpr q
      if n == 0 then
        let hCast ← mkAppOptM ``Rat.cast_zero #[some (mkConst ``Real), none]
        if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
          return some (← mkRatLitRes γExpr envExpr q e hCast)
      else if n == 1 then
        let hCast ← mkAppOptM ``Rat.cast_one #[some (mkConst ``Real), none]
        if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
          return some (← mkRatLitRes γExpr envExpr q e hCast)
      else
        let nLit := mkNatLit n
        let instAtLeastTwo ← synthInstance (mkApp (mkConst ``Nat.AtLeastTwo) nLit)
        let hCast := mkApp2 (mkConst ``ratCast_mkRat_ofNat) nLit instAtLeastTwo
        if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
          return some (← mkRatLitRes γExpr envExpr q e hCast)
      return none
  | NatCast.natCast _ _ nExpr => tryReifyNatCast γExpr envExpr e nExpr
  | Nat.cast _ _ nExpr => tryReifyNatCast γExpr envExpr e nExpr
  | IntCast.intCast _ _ zExpr => tryReifyIntCast γExpr envExpr e zExpr
  | Int.cast _ _ zExpr => tryReifyIntCast γExpr envExpr e zExpr
  | RatCast.ratCast _ _ qArg => tryReifyRatCast γExpr envExpr e qArg
  | Rat.cast _ _ qArg => tryReifyRatCast γExpr envExpr e qArg
  | OfScientific.ofScientific _ _ mExpr sExpr expExpr =>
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
      if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
        return some (← mkRatLitRes γExpr envExpr q e hCast)
      return none
  | _ => return none


/-- Callbacks into the core real-expression reifier, breaking mutual recursion for probability reifiers. -/
structure RealReifyCallbacks where
  tryExtractRat : Expr → MetaM (Option (Rat × Expr))
  reifyCore     : List (FVarId × STy) → Expr → Expr → MetaM RealCoreRes
  reifyFn       : List (FVarId × STy) → Expr → Expr → MetaM ReifyResult

def matchRealZero? (e : Expr) : MetaM (Option Expr) := do
  let res ← tryReifyAtomicRat mkNilSTy mkDenoteEnvNil e
  match res with
  | some ⟨_, _, some (0, h0)⟩ => return some h0
  | _ => return none

def matchRealOne? (e : Expr) : MetaM (Option Expr) := do
  let res ← tryReifyAtomicRat mkNilSTy mkDenoteEnvNil e
  match res with
  | some ⟨_, _, some (1, h1)⟩ => return some h1
  | _ => return none

def matchRealIccMemBVar? (P : Expr) : Option (Expr × Expr × Expr) :=
  match_expr P with
  | Membership.mem _ _ _ s x =>
      match_expr s with
      | Set.Icc _ _ lo hi => some (x, lo, hi)
      | _ => none
  | _ => none

def extractSetPred? (s : Expr) : Option Expr :=
  let s := s.consumeMData
  if s.isAppOfArity ``Set.ofPred 2 then
    some s.appArg!
  else if s.isApp then
    let fn := s.getAppFn
    let args := s.getAppArgs
    match fn.constName? with
    | some nm =>
        let str := nm.toString
        if (str == "setOf" || str == "Set.setOf") && args.size ≥ 2 then
          some args.back!
        else none
    | none => none
  else none

def matchRealPow? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr e with
  | HPow.hPow α β γ _ a b =>
      if (← isDefEq α (mkConst ``Real)) && (← isDefEq β (mkConst ``Real)) &&
          (← isDefEq γ (mkConst ``Real)) then
        return some (a, b)
      return none
  | Real.rpow a b => return some (a, b)
  | _ => return none

def matchRealMul? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr e with
  | HMul.hMul α β γ _ a b =>
      if (← isDefEq α (mkConst ``Real)) && (← isDefEq β (mkConst ``Real)) &&
          (← isDefEq γ (mkConst ``Real)) then
        return some (a, b)
      return none
  | Mul.mul α _ a b =>
      if ← isDefEq α (mkConst ``Real) then return some (a, b) else return none
  | _ => return none

def matchRealDiv? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr e with
  | HDiv.hDiv α β γ _ a b =>
      if (← isDefEq α (mkConst ``Real)) && (← isDefEq β (mkConst ``Real)) &&
          (← isDefEq γ (mkConst ``Real)) then
        return some (a, b)
      return none
  | Div.div α _ a b =>
      if ← isDefEq α (mkConst ``Real) then return some (a, b) else return none
  | _ => return none

def matchGammaPowExpPair? (α xFVar a b : Expr) : MetaM (Option (Expr × Expr × Option Expr)) := do
  let some (xArg, exp1) ← matchRealPow? a | return none
  if !(← isDefEq xArg xFVar) then return none
  match_expr b with
  | Real.exp negArg =>
      match_expr negArg with
      | Neg.neg negTy _ xArg2 =>
          if !(← isDefEq negTy (mkConst ``Real)) then return none
          if !(← isDefEq xArg2 xFVar) then return none
          if exp1.hasAnyFVar (· == xFVar.fvarId!) then return none
          match_expr exp1 with
          | HSub.hSub _ _ _ _ α' oneE =>
              if ← isDefEq α' α then
                if let some hOne ← matchRealOne? oneE then
                  return some (exp1, oneE, some hOne)
              return some (exp1, oneE, none)
          | Sub.sub _ _ α' oneE =>
              if ← isDefEq α' α then
                if let some hOne ← matchRealOne? oneE then
                  return some (exp1, oneE, some hOne)
              return some (exp1, oneE, none)
          | _ => return some (exp1, exp1, none)
      | _ => return none
  | _ => return none

partial def peelGammaIntegrand? (α xFVar body : Expr) :
    MetaM (Option (Expr × Expr × Expr × Option Expr × Option Expr)) := do
  let some (l, r) ← matchRealMul? body | return none
  -- Case 1: `(x ^ exp1 * Real.exp (-x)) * r`
  if let some (l1, l2) ← matchRealMul? l then
    if let some (exp1, oneE, hOne?) ← matchGammaPowExpPair? α xFVar l1 l2 then
      return some (r, exp1, oneE, hOne?, none)
    -- Commuted: `(Real.exp (-x) * x ^ exp1) * r`
    if let some (exp1, oneE, hOne?) ← matchGammaPowExpPair? α xFVar l2 l1 then
      let hcomm ← mkAppOptM ``mul_comm #[some (mkConst ``Real), none, some l2, some l1]
      let mulFn ← withLocalDecl `t .default (mkConst ``Real) fun tFVar => do
        mkLambdaFVars #[tFVar] (← mkAppM ``HMul.hMul #[tFVar, r])
      let hBody ← mkCongrArg mulFn hcomm
      return some (r, exp1, oneE, hOne?, some hBody)
  -- Case 2: right-associated `x ^ exp1 * (Real.exp (-x) * r2)`
  if let some (r1, r2) ← matchRealMul? r then
    if let some (exp1, oneE, hOne?) ← matchGammaPowExpPair? α xFVar l r1 then
      let hassoc ← mkAppOptM ``mul_assoc #[some (mkConst ``Real), none, some l, some r1, some r2]
      return some (r2, exp1, oneE, hOne?, some hassoc)
  -- Case 3: left-associated `((ker * f1) * ... ) * r`
  if let some (q, exp1, oneE, hOne?, hq?) ← peelGammaIntegrand? α xFVar l then
    let powT ← mkAppM ``HPow.hPow #[xFVar, exp1]
    let expT ← mkAppM ``Real.exp #[← mkAppM ``Neg.neg #[xFVar]]
    let ker ← mkAppM ``HMul.hMul #[powT, expT]
    let hq ← match hq? with
      | some pf => pure pf
      | none => mkEqRefl l
    let hassoc ← mkAppOptM ``mul_assoc #[some (mkConst ``Real), none, some ker, some q, some r]
    let mulFn ← withLocalDecl `t .default (mkConst ``Real) fun tFVar => do
      mkLambdaFVars #[tFVar] (← mkAppM ``HMul.hMul #[tFVar, r])
    let hcong ← mkCongrArg mulFn hq
    let hBody ← mkEqTrans (← mkEqSymm hassoc) hcong
    let fx ← mkAppM ``HMul.hMul #[q, r]
    return some (fx, exp1, oneE, hOne?, some hBody)
  return none

partial def tryProveNonneg? (e : Expr) : MetaM (Option Expr) := do
  let e := (← instantiateMVars e).consumeMData
  if let some ⟨_, _, some (q, hq)⟩ ← tryReifyAtomicRat mkNilSTy mkDenoteEnvNil e then
    if 0 ≤ q then
      let qExpr := mkRatExpr q
      let leProp ← mkAppM ``LE.le #[mkRatExpr 0, qExpr]
      let instDec ← synthInstance (mkApp (mkConst ``Decidable) leProp)
      let hDec := mkAppN (mkConst ``of_decide_eq_true) #[leProp, instDec, ← mkEqRefl (mkConst ``Bool.true)]
      return some (mkAppN (mkConst ``reify_rat_nonneg) #[qExpr, e, hDec, hq])
  if e.isConstOf ``Real.pi then
    return some (← mkAppM ``le_of_lt #[mkConst ``Real.pi_pos])
  match_expr e with
  | Real.exp a => return some (← mkAppM ``le_of_lt #[← mkAppM ``Real.exp_pos #[a]])
  | Real.sqrt a => return some (← mkAppM ``Real.sqrt_nonneg #[a])
  | abs α _ _ a =>
      if ← isDefEq α (mkConst ``Real) then
        return some (← mkAppM ``abs_nonneg #[a])
      return none
  | HAdd.hAdd α β γ _ a b =>
      if (← isDefEq α (mkConst ``Real)) && (← isDefEq β (mkConst ``Real)) &&
          (← isDefEq γ (mkConst ``Real)) then
        let some ha ← tryProveNonneg? a | return none
        let some hb ← tryProveNonneg? b | return none
        return some (← mkAppM ``add_nonneg #[ha, hb])
      return none
  | Add.add α _ a b =>
      if ← isDefEq α (mkConst ``Real) then
        let some ha ← tryProveNonneg? a | return none
        let some hb ← tryProveNonneg? b | return none
        return some (← mkAppM ``add_nonneg #[ha, hb])
      return none
  | HPow.hPow α β γ _ a b =>
      if (← isDefEq α (mkConst ``Real)) && (← isDefEq β (mkConst ``Nat)) &&
          (← isDefEq γ (mkConst ``Real)) then
        let some ha ← tryProveNonneg? a | return none
        return some (← mkAppM ``pow_nonneg #[ha, b])
      return none
  | Pow.pow α β _ a b =>
      if (← isDefEq α (mkConst ``Real)) && (← isDefEq β (mkConst ``Nat)) then
        let some ha ← tryProveNonneg? a | return none
        return some (← mkAppM ``pow_nonneg #[ha, b])
      return none
  | _ =>
      if let some (a, b) ← matchRealMul? e then
        let some ha ← tryProveNonneg? a | return none
        let some hb ← tryProveNonneg? b | return none
        return some (← mkAppM ``mul_nonneg #[ha, hb])
      if let some (a, b) ← matchRealDiv? e then
        let some ha ← tryProveNonneg? a | return none
        let some hb ← tryProveNonneg? b | return none
        return some (← mkAppM ``div_nonneg #[ha, hb])
      return none

def tryProveRealLe? (a b : Expr) : MetaM (Option Expr) := do
  let a := (← instantiateMVars a).consumeMData
  let b := (← instantiateMVars b).consumeMData
  if ← isDefEq a b then
    return some (← mkAppM ``le_refl #[a])
  if let some hz ← matchRealZero? a then
    if let some hb ← tryProveNonneg? b then
      return some (mkAppN (mkConst ``reify_zero_le_of_nonneg) #[a, b, hz, hb])
  match_expr a with
  | Neg.neg α _ a' =>
      if ← isDefEq α (mkConst ``Real) then
        if let some ha ← tryProveNonneg? a' then
          if let some hz ← matchRealZero? b then
            return some (mkAppN (mkConst ``reify_neg_le_zero_of_nonneg) #[a', b, ha, hz])
          if let some hb ← tryProveNonneg? b then
            return some (mkAppN (mkConst ``reify_neg_le_of_nonneg) #[a', b, ha, hb])
      return none
  | _ => return none


partial def tryReifyPoissonExpectation? (cb : RealReifyCallbacks)
    (ctx : List (FVarId × STy)) (envExpr γExpr body : Expr) :
    MetaM (Option RealCoreRes) := do
  let body := (← instantiateMVars body).consumeMData
  let (kName, bi) := match body with
    | .lam n _ _ bi => (n, bi)
    | _ => (`k, .default)
  let extracted? ← withLocalDecl kName bi (mkConst ``Nat) fun kFVar => do
    let bodyInst := match body with
      | .lam _ _ b _ => b.instantiate1 kFVar
      | _ => (mkApp body kFVar).headBeta
    let some (pmf, fk) ← matchRealMul? bodyInst | return none
    let decomposed? : MetaM (Option (Expr × Expr × Expr × Bool)) := do
      -- Standard `(Real.exp (-lam) * lam ^ k) / (k.factorial : ℝ)`
      if let some (num, den) ← matchRealDiv? pmf then
        if let some (expNeg, powLam) ← matchRealMul? num then
          return some (expNeg, powLam, den, false)
      -- Alternate `Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))`
      if let some (expNeg, divTerm) ← matchRealMul? pmf then
        if let some (powLam, den) ← matchRealDiv? divTerm then
          return some (expNeg, powLam, den, true)
      return none
    let some (expNeg, powLam, den, isMulDiv) ← decomposed? | return none
    let negLam ← match_expr expNeg with
      | Real.exp a => pure a
      | _ => return none
    let (lam, kArg) ← match_expr powLam with
      | HPow.hPow α β γ _ l kA =>
          if (← isDefEq α (mkConst ``Real)) && (← isDefEq β (mkConst ``Nat)) &&
              (← isDefEq γ (mkConst ``Real)) then
            pure (l, kA)
          else return none
      | Pow.pow α β _ l kA =>
          if (← isDefEq α (mkConst ``Real)) && (← isDefEq β (mkConst ``Nat)) then
            pure (l, kA)
          else return none
      | _ => return none
    if !(← isDefEq kArg kFVar) then return none
    if lam.hasAnyFVar (· == kFVar.fvarId!) then return none
    if negLam.hasAnyFVar (· == kFVar.fvarId!) then return none
    let factArg? := match_expr den with
      | NatCast.natCast _ _ fExpr =>
          match_expr fExpr with
          | Nat.factorial kA2 => some kA2
          | _ => none
      | Nat.cast _ _ fExpr =>
          match_expr fExpr with
          | Nat.factorial kA2 => some kA2
          | _ => none
      | _ => none
    let some kArg2 := factArg? | return none
    if !(← isDefEq kArg2 kFVar) then return none
    let kCast1 ← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some kFVar]
    let kCast2 ← mkAppOptM ``NatCast.natCast #[some (mkConst ``Real), none, some kFVar]
    let fLam? ← withLocalDecl `y .default (mkConst ``Real) fun yFVar => do
      let fk1 := (← kabstract fk kCast1).instantiate1 yFVar
      let fk2 := (← kabstract fk1 kCast2).instantiate1 yFVar
      if fk2.hasAnyFVar (· == kFVar.fvarId!) then
        return none
      return some (← mkLambdaFVars #[yFVar] fk2)
    let some fLam := fLam? | return none
    return some (lam, negLam, fLam, isMulDiv)
  let some (lam, negLam, fLam, isMulDiv) := extracted? | return none
  let negGoal ← mkAppM ``Neg.neg #[lam]
  let hNeg? ←
    if ← isDefEq negLam negGoal then
      pure none
    else
      let (some (qNeg, hNegEq), some (qLam, hLamEq)) ←
          pure (← cb.tryExtractRat negLam, ← cb.tryExtractRat lam)
        | return none
      if -qLam != qNeg then
        return none
      let qNegExpr := mkRatExpr qNeg
      let qLamExpr := mkRatExpr qLam
      let eqProp ← mkEq (← mkAppM ``Neg.neg #[qLamExpr]) qNegExpr
      let instDec ← synthInstance (mkApp (mkConst ``Decidable) eqProp)
      let hDec := mkAppN (mkConst ``of_decide_eq_true) #[eqProp, instDec, ← mkEqRefl (mkConst ``Bool.true)]
      let pfNeg := mkAppN (mkConst ``rat_neg_eq) #[qNegExpr, qLamExpr, negLam, lam, hDec, hNegEq, hLamEq]
      pure (some pfNeg)
  let lamRes ← cb.reifyCore ctx envExpr lam
  let fRes ← cb.reifyFn ctx envExpr fLam
  let t := mkApp3 (mkConst ``Term.poissonExpectation) γExpr lamRes.term fRes.term
  let pf := match hNeg?, isMulDiv with
    | none, false =>
        mkAppN (mkConst ``reify_poissonExpectation)
          #[γExpr, envExpr, lamRes.term, fRes.term, lam, fLam, lamRes.proof, fRes.proof]
    | none, true =>
        mkAppN (mkConst ``reify_poissonExpectation_mul_div)
          #[γExpr, envExpr, lamRes.term, fRes.term, lam, fLam, lamRes.proof, fRes.proof]
    | some hNeg, false =>
        mkAppN (mkConst ``reify_poissonExpectation_neg_eq)
          #[γExpr, envExpr, lamRes.term, fRes.term, negLam, lam, fLam, hNeg, lamRes.proof, fRes.proof]
    | some hNeg, true =>
        mkAppN (mkConst ``reify_poissonExpectation_mul_div_neg_eq)
          #[γExpr, envExpr, lamRes.term, fRes.term, negLam, lam, fLam, hNeg, lamRes.proof, fRes.proof]
  return some ⟨t, pf, none⟩

partial def tryReifyGammaExpectation? (cb : RealReifyCallbacks)
    (ctx : List (FVarId × STy)) (envExpr γExpr lhs rhs : Expr) :
    MetaM (Option RealCoreRes) := do
  -- Check `lhs` is `(Real.Gamma α)⁻¹` or `1 / Real.Gamma α`
  let lhsInfo? : MetaM (Option (Expr × Option (Expr × Expr))) := match_expr lhs with
    | Inv.inv invTy _ g => do
        if !(← isDefEq invTy (mkConst ``Real)) then return none
        match_expr g with
        | Real.Gamma α => return some (α, none)
        | _ => return none
    | HDiv.hDiv divTy1 divTy2 divTy3 _ oneE g => do
        if !(← isDefEq divTy1 (mkConst ``Real)) || !(← isDefEq divTy2 (mkConst ``Real)) ||
            !(← isDefEq divTy3 (mkConst ``Real)) then return none
        let some h1 ← matchRealOne? oneE | return none
        match_expr g with
        | Real.Gamma α => return some (α, some (oneE, h1))
        | _ => return none
    | Div.div divTy _ oneE g => do
        if !(← isDefEq divTy (mkConst ``Real)) then return none
        let some h1 ← matchRealOne? oneE | return none
        match_expr g with
        | Real.Gamma α => return some (α, some (oneE, h1))
        | _ => return none
    | _ => return none
  let some (α, oneDiv?) ← lhsInfo? | return none
  match_expr rhs with
  | MeasureTheory.integral alphaTy gTy _ _ _ mu body =>
      if !(← isDefEq alphaTy (mkConst ``Real)) || !(← isDefEq gTy (mkConst ``Real)) then
        return none
      let mu := (← instantiateMVars mu).consumeMData
      let (vol, setExpr) ← match_expr mu with
        | MeasureTheory.Measure.restrict _ _ vol s => pure (vol, s)
        | _ => return none
      let volReal ← mkAppOptM ``MeasureTheory.volume #[some (mkConst ``Real), none]
      if !(← isDefEq vol volReal) then return none
      let setExpr := (← instantiateMVars setExpr).consumeMData
      let zeroE ← match_expr setExpr with
        | Set.Ioi _ _ z => pure z
        | _ => return none
      let some hz ← matchRealZero? zeroE | return none
      let body := (← instantiateMVars body).consumeMData
      let (xName, bi) := match body with
        | .lam n _ _ bi => (n, bi)
        | _ => (`x, .default)
      let extracted? ← withLocalDecl xName bi (mkConst ``Real) fun xFVar => do
        let bodyInst := match body with
          | .lam _ _ b _ => b.instantiate1 xFVar
          | _ => (mkApp body xFVar).headBeta
        let some (fx, exp1, oneE, hOne?, hBody?) ← peelGammaIntegrand? α xFVar bodyInst | return none
        let fLam ← mkLambdaFVars #[xFVar] fx
        let gLam ← mkLambdaFVars #[xFVar] bodyInst
        let hBodyAll? ← match hBody? with
          | none => pure none
          | some hb => pure (some (← mkLambdaFVars #[xFVar] hb))
        return some (fLam, gLam, exp1, oneE, hOne?, hBodyAll?)
      let some (fLam, gLam, exp1, oneE, hOne?, hBodyAll?) := extracted? | return none
      let αRes ← cb.reifyCore ctx envExpr α
      let fRes ← cb.reifyFn ctx envExpr fLam
      let t := mkApp3 (mkConst ``Term.gammaExpectation) γExpr αRes.term fRes.term
      match oneDiv?, hOne?, hBodyAll? with
      | none, some hOne, none =>
          let pf := mkAppN (mkConst ``reify_gammaExpectation_eq)
            #[γExpr, envExpr, αRes.term, fRes.term, α, zeroE, oneE, fLam, hz, hOne, αRes.proof, fRes.proof]
          return some ⟨t, pf, none⟩
      | none, some _, some hBodyAll =>
          let expStd ← mkAppM ``HSub.hSub #[α, ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Real), some (mkNatLit 1), none]]
          if ← isDefEq exp1 expStd then
            let pf := mkAppN (mkConst ``reify_gammaExpectation_congr)
              #[γExpr, envExpr, αRes.term, fRes.term, α, zeroE, fLam, gLam, hz, αRes.proof, fRes.proof, hBodyAll]
            return some ⟨t, pf, none⟩
          return none
      | none, none, none =>
          let (some (qα, hαEq), some (qExp, hExpEq)) ←
              pure (← cb.tryExtractRat α, ← cb.tryExtractRat exp1)
            | return none
          if qα - 1 != qExp then return none
          let qαExpr := mkRatExpr qα
          let qExpExpr := mkRatExpr qExp
          let oneRat := mkRatExpr 1
          let eqProp ← mkEq (← mkAppM ``HSub.hSub #[qαExpr, oneRat]) qExpExpr
          let instDec ← synthInstance (mkApp (mkConst ``Decidable) eqProp)
          let hDec := mkAppN (mkConst ``of_decide_eq_true) #[eqProp, instDec, ← mkEqRefl (mkConst ``Bool.true)]
          let hExp := mkAppN (mkConst ``rat_sub_one_eq) #[qαExpr, qExpExpr, α, exp1, hDec, hαEq, hExpEq]
          let pf := mkAppN (mkConst ``reify_gammaExpectation_exp_eq)
            #[γExpr, envExpr, αRes.term, fRes.term, α, zeroE, exp1, fLam, hz, hExp, αRes.proof, fRes.proof]
          return some ⟨t, pf, none⟩
      | some (u, hu), some _, none =>
          let expStd ← mkAppM ``HSub.hSub #[α, ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Real), some (mkNatLit 1), none]]
          if ← isDefEq exp1 expStd then
            let hRefl ← withLocalDecl `x .default (mkConst ``Real) fun xFVar => do
              let lhsX := (mkApp gLam xFVar).headBeta
              mkLambdaFVars #[xFVar] (← mkEqRefl lhsX)
            let pf := mkAppN (mkConst ``reify_gammaExpectation_oneDiv_congr)
              #[γExpr, envExpr, αRes.term, fRes.term, α, zeroE, u, fLam, gLam, hz, hu, αRes.proof, fRes.proof, hRefl]
            return some ⟨t, pf, none⟩
          return none
      | some (u, hu), _, some hBodyAll =>
          let expStd ← mkAppM ``HSub.hSub #[α, ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Real), some (mkNatLit 1), none]]
          if ← isDefEq exp1 expStd then
            let pf := mkAppN (mkConst ``reify_gammaExpectation_oneDiv_congr)
              #[γExpr, envExpr, αRes.term, fRes.term, α, zeroE, u, fLam, gLam, hz, hu, αRes.proof, fRes.proof, hBodyAll]
            return some ⟨t, pf, none⟩
          return none
      | _, _, _ => return none
  | _ => return none


end

end Smooth.Tactic
