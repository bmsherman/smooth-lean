module

public import Smooth.Tactic.Reify.Lemmas
public meta import Smooth.Tactic.Reify.Prob
public meta import Smooth.Lang.Syntax
public meta import Smooth.Lang.Denote
public meta import Smooth.Tactic.Rat
public meta import Lean

/-!
# Real-Valued Expression Reifier (`Smooth.Tactic.Reify.Real`)

`MetaM` reifier turning Lean `ℝ` expressions and `ℝ → ℝ` functions into `Smooth.Lang.Term`
ASTs paired with equality proofs (`reifyRealCore`, `reifyRealFn`, `reifyRealExpr`).
-/

namespace Smooth.Tactic

public meta section

open Lean Meta
open Smooth.Lang

private def lookupCtx? (ctx : List (FVarId × STy)) (fid : FVarId) : Option (STy × Expr) :=
  match ctx with
  | [] => none
  | (x, τ) :: rest =>
      let restExpr := mkSTyList (rest.map (·.2))
      let τExpr := mkSTyExpr τ
      if x == fid then
        some (τ, mkApp2 (mkConst ``Member.here) τExpr restExpr)
      else
        match lookupCtx? rest fid with
        | none => none
        | some (σ, mem) =>
            some (σ, mkAppN (mkConst ``Member.there) #[mkSTyExpr σ, τExpr, restExpr, mem])

private def unaryOpOfConst? (c : Name) : Option Name :=
  if c == ``Real.exp then some ``UnaryOp.exp
  else if c == ``Real.log then some ``UnaryOp.log
  else if c == ``Real.sqrt then some ``UnaryOp.sqrt
  else if c == ``Real.sin then some ``UnaryOp.sin
  else if c == ``Real.cos then some ``UnaryOp.cos
  else if c == ``Real.tan then some ``UnaryOp.tan
  else if c == ``Real.arctan then some ``UnaryOp.atan
  else if c == ``Real.arcsin then some ``UnaryOp.asin
  else if c == ``Real.arccos then some ``UnaryOp.acos
  else if c == ``Real.sinh then some ``UnaryOp.sinh
  else if c == ``Real.cosh then some ``UnaryOp.cosh
  else if c == ``Real.tanh then some ``UnaryOp.tanh
  else if c == ``Real.arsinh then some ``UnaryOp.asinh
  else if c == ``Real.arcosh then some ``UnaryOp.acosh
  else if c == ``Real.artanh then some ``UnaryOp.atanh
  else if c == ``Real.Gamma then some ``UnaryOp.gamma
  else none

private def mkUnaryRes (γExpr envExpr opConst tArg xArg hx : Expr) : RealCoreRes :=
  let t := mkApp3 (mkConst ``Term.unaryOp) γExpr opConst tArg
  let pf := mkAppN (mkConst ``reify_unary) #[γExpr, envExpr, opConst, tArg, xArg, hx]
  ⟨t, pf, none⟩

private def mkBinaryRes (γExpr envExpr opConst ta tb xa xb ha hb : Expr) : RealCoreRes :=
  let t := mkAppN (mkConst ``Term.binaryOp) #[γExpr, opConst, ta, tb]
  let pf := mkAppN (mkConst ``reify_binary) #[γExpr, envExpr, opConst, ta, tb, xa, xb, ha, hb]
  ⟨t, pf, none⟩

def mkRatLeProof (qLo qHi : Rat) (a b hLo hHi : Expr) : MetaM Expr := do
  let qLoExpr := mkRatExpr qLo
  let qHiExpr := mkRatExpr qHi
  let leExpr ← mkAppM ``LE.le #[qLoExpr, qHiExpr]
  let instDec ← synthInstance (mkApp (mkConst ``Decidable) leExpr)
  let hTrue ← mkEqRefl (mkConst ``Bool.true)
  let hDec := mkAppN (mkConst ``of_decide_eq_true) #[leExpr, instDec, hTrue]
  return mkAppN (mkConst ``rat_le_of_eq_of_decide) #[qLoExpr, qHiExpr, a, b, hDec, hLo, hHi]

private def mkRescaledRealFnTerm (γExpr taExpr tbExpr tfTerm : Expr) : Expr :=
  let rTy := mkSTyExpr .real
  let fnRR := mkSTyExpr (.fn .real .real)
  let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) rTy γExpr
  let wkStep := mkAppN (mkConst ``Wk.step) #[γExpr, γExpr, rTy, mkApp (mkConst ``Wk.id) γExpr]
  let tfWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, fnRR, wkStep, tfTerm]
  let taWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, rTy, wkStep, taExpr]
  let tbWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, rTy, wkStep, tbExpr]
  let var0 := mkApp3 (mkConst ``Term.var) γ1 rTy (mkApp2 (mkConst ``Member.here) rTy γExpr)
  let diffBA := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.sub, tbWk, taWk]
  let scaled := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.mul, diffBA, var0]
  let arg := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.add, taWk, scaled]
  let appTerm := mkAppN (mkConst ``Term.app) #[γ1, rTy, rTy, tfWk, arg]
  mkAppN (mkConst ``Term.lam) #[γExpr, rTy, rTy, appTerm]

private def resolveDenoteTerm (t : Expr) : MetaM Expr := do
  let t := (← instantiateMVars t).consumeMData
  if t.isFVar then
    let lctx ← getLCtx
    if let some ldecl := lctx.find? t.fvarId! then
      if ldecl.isLet then
        return ldecl.value
  return t

def tryMatchTermDenote? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  match_expr e with
  | Smooth.Lang.Term.denote γ τ t env =>
      if !(← isDefEq γ mkNilSTy) then return none
      if !(← isDefEq env mkDenoteEnvNil) then return none
      let t' ← resolveDenoteTerm t
      return some (γ, τ, t')
  | _ => return none

partial def unfoldToTermDenote? (e : Expr) (fuel : Nat := 4) : MetaM (Option Expr) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``Smooth.Lang.Term.denote 4 then
    return some e
  let eCore ← whnfCore e
  if eCore.isAppOfArity ``Smooth.Lang.Term.denote 4 then
    return some eCore
  if fuel == 0 then
    return none
  let fn := eCore.getAppFn
  if let some nm := fn.constName? then
    let root := nm.getRoot
    if root == `Real || root == `Complex || root == `MeasureTheory || root == `ProbabilityTheory ||
       root == `Set || root == `Filter || root == `Nat || root == `Int || root == `Rat ||
       nm == ``HAdd.hAdd || nm == ``HSub.hSub || nm == ``HMul.hMul || nm == ``HDiv.hDiv ||
       nm == ``HPow.hPow || nm == ``Neg.neg || nm == ``Inv.inv || nm == ``Max.max ||
       nm == ``Min.min || nm == ``abs || nm == ``_root_.deriv || nm == ``_root_.iteratedDeriv ||
       nm == ``intervalIntegral || nm == ``SupSet.sSup || nm == ``InfSet.sInf ||
       nm == ``tsum || nm == ``Smooth.Lang.Term.denote then
      return none
  if let some eUnf ← unfoldDefinition? eCore then
    return ← unfoldToTermDenote? eUnf (fuel - 1)
  return none

private def tryReifyTermDenoteReal? (ctx : List (FVarId × STy)) (envExpr γExpr denoteExpr origExpr : Expr) :
    MetaM (Option RealCoreRes) := do
  let some (_, τ, t') ← tryMatchTermDenote? denoteExpr | return none
  if !(← isDefEq τ (mkConst ``STy.real)) then return none
  if ctx.isEmpty && (← isDefEq envExpr mkDenoteEnvNil) then
    let pf := mkAppN (mkConst ``reify_denote_closed) #[t', origExpr, ← mkEqRefl origExpr]
    return some ⟨t', pf, none⟩
  else
    let tm := mkApp3 (mkConst ``Term.wkClosed) γExpr (mkConst ``STy.real) t'
    let pf := mkAppN (mkConst ``reify_denote_wkClosed) #[γExpr, envExpr, t', origExpr, ← mkEqRefl origExpr]
    return some ⟨tm, pf, none⟩


mutual

partial def tryExtractRatFromCore? (e : Expr) : MetaM (Option (Rat × Expr)) := do
  try
    let res ← reifyRealCore [] mkDenoteEnvNil e
    return res.rat?
  catch _ =>
    return none

private partial def reifyCompactOptIcc (ctx : List (FVarId × STy)) (envExpr γExpr : Expr)
    (opCtor reify01EqLemma reifyIabLemma : Name) (f a b : Expr) : MetaM RealCoreRes := do
  let fRes ← reifyRealFn ctx envExpr f
  let aRes ← reifyRealCore ctx envExpr a
  let bRes ← reifyRealCore ctx envExpr b
  if let (some (0, ha0), some (1, hb1)) := (aRes.rat?, bRes.rat?) then
    let t := mkApp2 (mkConst opCtor) γExpr fRes.term
    let pf := mkAppN (mkConst reify01EqLemma) #[γExpr, envExpr, fRes.term, f, a, b, fRes.proof, ha0, hb1]
    return ⟨t, pf, none⟩
  else
    let habProof ←
      if let (some (qLo, hLo), some (qHi, hHi)) := (aRes.rat?, bRes.rat?) then
        if qLo ≤ qHi then
          mkRatLeProof qLo qHi a b hLo hHi
        else
          throwError "reifyRealExpr: compact optimization interval [{a}, {b}] is empty ({qLo} > {qHi})"
      else if let some hle ← tryProveRealLe? a b then
        pure hle
      else
        throwError "reifyRealExpr: cannot verify {a} ≤ {b} for compact optimization over [{a}, {b}]"
    let lamTerm := mkRescaledRealFnTerm γExpr aRes.term bRes.term fRes.term
    let t := mkApp2 (mkConst opCtor) γExpr lamTerm
    let pf := mkAppN (mkConst reifyIabLemma)
      #[γExpr, envExpr, aRes.term, bRes.term, fRes.term, a, b, f, habProof, aRes.proof, bRes.proof, fRes.proof]
    return ⟨t, pf, none⟩

private partial def tryReifyFirstRoot? (ctx : List (FVarId × STy)) (envExpr γExpr s : Expr) :
    MetaM (Option RealCoreRes) := do
  let some pred := extractSetPred? s | return none
  let pred := (← instantiateMVars pred).consumeMData
  let pred ← match pred with
    | .lam _ _ _ _ => pure pred
    | _ => whnfCore pred
  let .lam xName xTy body bi := pred.consumeMData | return none
  if !(← isDefEq xTy (mkConst ``Real)) then return none
  -- Case 1: `{ x ∈ Set.Icc 0 1 | f x ≤ 0 }` (i.e. `x ∈ Set.Icc 0 1 ∧ f x ≤ 0`)
  let case1? : MetaM (Option RealCoreRes) := do
    match_expr body with
    | And lhs rhs =>
        let some (xBVar, lo, hi) := matchRealIccMemBVar? lhs | return none
        if xBVar != mkBVar 0 then return none
        if lo.hasLooseBVar 0 || hi.hasLooseBVar 0 then return none
        let some h0 ← matchRealZero? lo | return none
        let some h1 ← matchRealOne? hi | return none
        let leMatch? : Option (Expr × Expr × Expr) := match_expr rhs with
          | LE.le α _ fBody zeroR => some (α, fBody, zeroR)
          | GE.ge α _ zeroR fBody => some (α, fBody, zeroR)
          | _ => none
        let some (α, fBody, zeroR) := leMatch? | return none
        if !(← isDefEq α (mkConst ``Real)) then return none
        if zeroR.hasLooseBVar 0 then return none
        let some hz ← matchRealZero? zeroR | return none
        let fLam := Expr.lam xName (mkConst ``Real) fBody bi
        let fRes ← reifyRealFn ctx envExpr fLam
        let t := mkApp2 (mkConst ``Term.firstRoot) γExpr fRes.term
        let pf := mkAppN (mkConst ``reify_firstRoot_eq)
          #[γExpr, envExpr, fRes.term, fLam, lo, hi, zeroR, fRes.proof, h0, h1, hz]
        return some ⟨t, pf, none⟩
    | _ => return none
  if let some res ← case1? then
    return some res
  -- Case 2: `{ x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ f x ≤ 0 }`
  match_expr body with
  | And p1 p23 =>
      match_expr p23 with
      | And p2 p3 =>
          match_expr p1 with
          | LE.le α1 _ lo x1 =>
              match_expr p2 with
              | LE.le α2 _ x2 hi =>
                  if x1 == mkBVar 0 && x2 == mkBVar 0 &&
                      (← isDefEq α1 (mkConst ``Real)) && (← isDefEq α2 (mkConst ``Real)) &&
                      !lo.hasLooseBVar 0 && !hi.hasLooseBVar 0 then
                    let some h0 ← matchRealZero? lo | return none
                    let some h1 ← matchRealOne? hi | return none
                    let leMatch? : Option (Expr × Expr × Expr) := match_expr p3 with
                      | LE.le α _ fBody zeroR => some (α, fBody, zeroR)
                      | GE.ge α _ zeroR fBody => some (α, fBody, zeroR)
                      | _ => none
                    let some (α, fBody, zeroR) := leMatch? | return none
                    if !(← isDefEq α (mkConst ``Real)) then return none
                    if zeroR.hasLooseBVar 0 then return none
                    let some hz ← matchRealZero? zeroR | return none
                    let fLam := Expr.lam xName (mkConst ``Real) fBody bi
                    let fRes ← reifyRealFn ctx envExpr fLam
                    let t := mkApp2 (mkConst ``Term.firstRoot) γExpr fRes.term
                    let pf := mkAppN (mkConst ``reify_firstRoot_le_eq)
                      #[γExpr, envExpr, fRes.term, fLam, lo, hi, zeroR, fRes.proof, h0, h1, hz]
                    return some ⟨t, pf, none⟩
                  else return none
              | _ => return none
          | _ => return none
      | _ => return none
  | _ => return none


private partial def reifyBinaryOp (ctx : List (FVarId × STy)) (envExpr γExpr : Expr)
    (opName : Name) (a b : Expr) : MetaM RealCoreRes := do
  let aRes ← reifyRealCore ctx envExpr a
  let bRes ← reifyRealCore ctx envExpr b
  return mkBinaryRes γExpr envExpr (mkConst opName) aRes.term bRes.term a b aRes.proof bRes.proof

private partial def reifyDivOp (ctx : List (FVarId × STy)) (envExpr γExpr e a b : Expr)
    (divFnName : Name) : MetaM RealCoreRes := do
  let aRes ← reifyRealCore ctx envExpr a
  let bRes ← reifyRealCore ctx envExpr b
  if let (some (qa, ha), some (qb, hb)) := (aRes.rat?, bRes.rat?) then
    let q := qa / qb
    let qExpr := mkRatExpr q
    let qDiv ← mkAppM ``HDiv.hDiv #[mkRatExpr qa, mkRatExpr qb]
    let hq ← mkRatDecideEq qExpr qDiv
    let hDiv := mkAppN (mkConst ``ratCast_div) #[mkRatExpr qa, mkRatExpr qb, a, b, ha, hb]
    let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qDiv, hq, ← mkAppM divFnName #[a, b], hDiv]
    if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
      return ← mkRatLitRes γExpr envExpr q e hCast
  return mkBinaryRes γExpr envExpr (mkConst ``BinaryOp.div) aRes.term bRes.term a b aRes.proof bRes.proof

private partial def reifyPowOp (ctx : List (FVarId × STy)) (envExpr γExpr a b : Expr) :
    MetaM (Option RealCoreRes) := do
  let bTy ← whnf (← inferType b)
  if bTy.isConstOf ``Nat then
    let aRes ← reifyRealCore ctx envExpr a
    let nExpr ← match ← evalNatLit? b with
      | some n =>
          let lit := mkNatLit n
          if ← isDefEq lit b then pure lit else pure b
      | none => pure b
    let t := mkApp3 (mkConst ``Term.powNat) γExpr nExpr aRes.term
    let pf := mkAppN (mkConst ``reify_powNat) #[γExpr, envExpr, nExpr, aRes.term, a, aRes.proof]
    return some ⟨t, pf, none⟩
  else if bTy.isConstOf ``Real then
    return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.positivePow a b)
  else if bTy.isConstOf ``Int then
    if let some z ← evalIntLit? b then
      let aRes ← reifyRealCore ctx envExpr a
      if z ≥ 0 then
        let nLit := mkNatLit z.toNat
        if ← isDefEq (toExpr z) b then
          let t := mkApp3 (mkConst ``Term.powNat) γExpr nLit aRes.term
          let pf := mkAppN (mkConst ``reify_zpow_nat) #[γExpr, envExpr, nLit, aRes.term, a, aRes.proof]
          return some ⟨t, pf, none⟩
      else
        let nLit := mkNatLit z.natAbs
        if ← isDefEq (toExpr z) b then
          let t := mkApp3 (mkConst ``Term.unaryOp) γExpr (mkConst ``UnaryOp.recip)
            (mkApp3 (mkConst ``Term.powNat) γExpr nLit aRes.term)
          let pf := mkAppN (mkConst ``reify_zpow_neg) #[γExpr, envExpr, nLit, aRes.term, a, aRes.proof]
          return some ⟨t, pf, none⟩
  return none

private partial def reifyRealMatch? (ctx : List (FVarId × STy)) (envExpr γExpr e : Expr) :
    MetaM (Option RealCoreRes) := do
  match_expr e with
  | Neg.neg α _ a =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let aRes ← reifyRealCore ctx envExpr a
      if let some (qa, ha) := aRes.rat? then
        let q := -qa
        let qExpr := mkRatExpr q
        let qNeg ← mkAppM ``Neg.neg #[mkRatExpr qa]
        let hq ← mkRatDecideEq qExpr qNeg
        let hNeg := mkApp3 (mkConst ``ratCast_neg) (mkRatExpr qa) a ha
        let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qNeg, hq, ← mkAppM ``Neg.neg #[a], hNeg]
        if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
          return some (← mkRatLitRes γExpr envExpr q e hCast)
      return some (mkUnaryRes γExpr envExpr (mkConst ``UnaryOp.neg) aRes.term a aRes.proof)
  | Inv.inv α _ a =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let aRes ← reifyRealCore ctx envExpr a
      if let some (qa, ha) := aRes.rat? then
        let q := qa⁻¹
        let qExpr := mkRatExpr q
        let qInv ← mkAppM ``Inv.inv #[mkRatExpr qa]
        let hq ← mkRatDecideEq qExpr qInv
        let hInv := mkApp3 (mkConst ``ratCast_inv) (mkRatExpr qa) a ha
        let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qInv, hq, ← mkAppM ``Inv.inv #[a], hInv]
        if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
          return some (← mkRatLitRes γExpr envExpr q e hCast)
      return some (mkUnaryRes γExpr envExpr (mkConst ``UnaryOp.recip) aRes.term a aRes.proof)
  | abs α _ _ a =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let aRes ← reifyRealCore ctx envExpr a
      return some (mkUnaryRes γExpr envExpr (mkConst ``UnaryOp.abs) aRes.term a aRes.proof)
  | HAdd.hAdd α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.add a b)
  | Add.add α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.add a b)
  | HSub.hSub α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.sub a b)
  | Sub.sub α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.sub a b)
  | HMul.hMul α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      if let some res ← tryReifyGammaExpectation? ⟨tryExtractRatFromCore?, reifyRealCore, reifyRealFn⟩ ctx envExpr γExpr a b then
        return some res
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.mul a b)
  | Mul.mul α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      if let some res ← tryReifyGammaExpectation? ⟨tryExtractRatFromCore?, reifyRealCore, reifyRealFn⟩ ctx envExpr γExpr a b then
        return some res
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.mul a b)
  | HDiv.hDiv α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      return some (← reifyDivOp ctx envExpr γExpr e a b ``HDiv.hDiv)
  | Div.div α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      return some (← reifyDivOp ctx envExpr γExpr e a b ``Div.div)
  | Max.max α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.max a b)
  | Min.min α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.min a b)
  | HPow.hPow α _ γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      reifyPowOp ctx envExpr γExpr a b
  | Pow.pow α _ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      reifyPowOp ctx envExpr γExpr a b
  | Real.rpow a b =>
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.positivePow a b)
  | _root_.deriv _ _ _ _ _ _ f x =>
      let fRes ← reifyRealFn ctx envExpr f
      let xRes ← reifyRealCore ctx envExpr x
      let t := mkApp3 (mkConst ``Term.deriv) γExpr fRes.term xRes.term
      let pf := mkAppN (mkConst ``reify_deriv) #[γExpr, envExpr, fRes.term, f, xRes.term, x, fRes.proof, xRes.proof]
      return some ⟨t, pf, none⟩
  | _root_.iteratedDeriv _ _ _ _ _ n f x =>
      let nExpr ← match ← evalNatLit? n with
        | some nv =>
            let lit := mkNatLit nv
            if ← isDefEq lit n then pure lit else pure n
        | none => pure n
      let fRes ← reifyRealFn ctx envExpr f
      let xRes ← reifyRealCore ctx envExpr x
      let t := mkAppN (mkConst ``Term.nthDeriv) #[γExpr, nExpr, fRes.term, xRes.term]
      let pf := mkAppN (mkConst ``reify_iteratedDeriv) #[γExpr, envExpr, nExpr, fRes.term, f, xRes.term, x, fRes.proof, xRes.proof]
      return some ⟨t, pf, none⟩
  | intervalIntegral _ _ _ f a b μ =>
      let volReal ← mkAppOptM ``MeasureTheory.volume #[some (mkConst ``Real), none]
      if !(← isDefEq μ volReal) then
        throwError "reifyRealExpr: unsupported measure {μ} in intervalIntegral (expected volume)"
      let fRes ← reifyRealFn ctx envExpr f
      let aRes ← reifyRealCore ctx envExpr a
      let bRes ← reifyRealCore ctx envExpr b
      if let (some (0, ha0), some (1, hb1)) := (aRes.rat?, bRes.rat?) then
        let t := mkApp2 (mkConst ``Term.integral01) γExpr fRes.term
        let pf := mkAppN (mkConst ``reify_integral01_eq) #[γExpr, envExpr, fRes.term, f, a, b, fRes.proof, ha0, hb1]
        return some ⟨t, pf, none⟩
      else
        let lamTerm := mkRescaledRealFnTerm γExpr aRes.term bRes.term fRes.term
        let intTerm := mkApp2 (mkConst ``Term.integral01) γExpr lamTerm
        let outerDiff := mkAppN (mkConst ``Term.binaryOp) #[γExpr, mkConst ``BinaryOp.sub, bRes.term, aRes.term]
        let t := mkAppN (mkConst ``Term.binaryOp) #[γExpr, mkConst ``BinaryOp.mul, outerDiff, intTerm]
        let pf := mkAppN (mkConst ``reify_integral_Iab)
          #[γExpr, envExpr, aRes.term, bRes.term, fRes.term, a, b, f, aRes.proof, bRes.proof, fRes.proof]
        return some ⟨t, pf, none⟩
  | SupSet.sSup α _ s =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let s := (← instantiateMVars s).consumeMData
      let s' ← match_expr s with
        | Set.image _ _ _ _ => pure s
        | _ => whnfCore s
      match_expr s' with
      | Set.image domTy _ f dom =>
          if !(← isDefEq domTy (mkConst ``Real)) then return none
          let dom := (← instantiateMVars dom).consumeMData
          let dom' ← match_expr dom with
            | Set.Icc _ _ _ _ => pure dom
            | _ => whnfCore dom
          match_expr dom' with
          | Set.Icc _ _ a b =>
              return some (← reifyCompactOptIcc ctx envExpr γExpr ``Term.max01 ``reify_max01_eq ``reify_max_Iab f a b)
          | _ => return none
      | _ => return none
  | InfSet.sInf α _ s =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let s := (← instantiateMVars s).consumeMData
      let s' ← match_expr s with
        | Set.image _ _ _ _ => pure s
        | _ => whnfCore s
      match_expr s' with
      | Set.image domTy _ f dom =>
          if !(← isDefEq domTy (mkConst ``Real)) then return none
          let dom := (← instantiateMVars dom).consumeMData
          let dom' ← match_expr dom with
            | Set.Icc _ _ _ _ => pure dom
            | _ => whnfCore dom
          match_expr dom' with
          | Set.Icc _ _ a b =>
              return some (← reifyCompactOptIcc ctx envExpr γExpr ``Term.min01 ``reify_min01_eq ``reify_min_Iab f a b)
          | _ => return none
      | _ =>
          return ← tryReifyFirstRoot? ctx envExpr γExpr s'
  | MeasureTheory.integral alphaTy gTy _ _ _ mu f =>
      if !(← isDefEq alphaTy (mkConst ``Real)) || !(← isDefEq gTy (mkConst ``Real)) then
        return none
      let mu := (← instantiateMVars mu).consumeMData
      match_expr mu with
      | ProbabilityTheory.gaussianReal mu0 v0 =>
          let vTy ← inferType v0
          let oneV ← mkAppOptM ``OfNat.ofNat #[some vTy, some (mkNatLit 1), none]
          if !(← isDefEq v0 oneV) then return none
          let some hmu ← matchRealZero? mu0 | return none
          let fRes ← reifyRealFn ctx envExpr f
          let t := mkApp2 (mkConst ``Term.gaussianIntegral) γExpr fRes.term
          let pf := mkAppN (mkConst ``reify_gaussianIntegral_eq)
            #[γExpr, envExpr, fRes.term, f, mu0, hmu, fRes.proof]
          return some ⟨t, pf, none⟩
      | _ => return none
  | tsum alphaTy betaTy _ _ body L =>
      if !(← isDefEq alphaTy (mkConst ``Real)) || !(← isDefEq betaTy (mkConst ``Nat)) then
        return none
      let uncondNat := mkApp (mkConst ``SummationFilter.unconditional [Level.zero]) (mkConst ``Nat)
      if !(← isDefEq L uncondNat) then return none
      tryReifyPoissonExpectation? ⟨tryExtractRatFromCore?, reifyRealCore, reifyRealFn⟩ ctx envExpr γExpr body
  | _ => return none

partial def reifyRealCore (ctx : List (FVarId × STy)) (envExpr : Expr) (e : Expr) :
    MetaM RealCoreRes := do
  let e := (← instantiateMVars e).consumeMData
  let γExpr := mkSTyList (ctx.map (·.2))
  -- 1. Free variable in `ctx` or local let-binding
  if e.isFVar then
    let fid := e.fvarId!
    if let some (τ, memExpr) := lookupCtx? ctx fid then
      if τ == .real then
        let lookupExpr := mkAppN (mkConst ``DenoteEnv.lookup) #[mkConst ``STy.real, γExpr, memExpr, envExpr]
        if ← isDefEq lookupExpr e then
          let t := mkApp3 (mkConst ``Term.var) γExpr (mkConst ``STy.real) memExpr
          let pf := mkAppN (mkConst ``reify_var_eq) #[γExpr, mkConst ``STy.real, envExpr, memExpr, e, ← mkEqRefl e]
          return ⟨t, pf, none⟩
        else
          throwError "reifyRealExpr: environment {envExpr} does not evaluate variable {e} to itself"
      else
        throwError "reifyRealExpr: variable {e} has smooth type {repr τ}, expected .real"
    else
      let lctx ← getLCtx
      if let some ldecl := lctx.find? fid then
        if ldecl.isLet then
          return ← reifyRealCore ctx envExpr ldecl.value
      throwError "reifyRealExpr: free variable {e} is not in reification context"
  -- 2. Local let-binding in expression
  if let .letE n ty val body _ := e then
    if ← isDefEq ty (mkConst ``Real) then
      let valRes ← reifyRealCore ctx envExpr val
      return ← withLocalDecl n .default ty fun xFVar => do
        let bodyInst := body.instantiate1 xFVar
        let newCtx := (xFVar.fvarId!, .real) :: ctx
        let newEnv := mkDenoteEnvCons (mkConst ``STy.real) γExpr xFVar envExpr
        let bodyRes ← reifyRealCore newCtx newEnv bodyInst
        let fLam ← mkLambdaFVars #[xFVar] bodyInst
        let hBodyLam ← mkLambdaFVars #[xFVar] bodyRes.proof
        let t := mkAppN (mkConst ``Term.letE) #[γExpr, mkConst ``STy.real, mkConst ``STy.real,
          valRes.term, bodyRes.term]
        let pf := mkAppN (mkConst ``reify_let) #[γExpr, mkConst ``STy.real, mkConst ``STy.real,
          envExpr, valRes.term, val, bodyRes.term, fLam, valRes.proof, hBodyLam]
        return ⟨t, pf, none⟩
    else
      return ← reifyRealCore ctx envExpr (body.instantiate1 val)
  -- 3. Atomic rational literals
  if let some ratRes ← tryReifyAtomicRat γExpr envExpr e then
    return ratRes
  -- 4. `Real.pi`
  if e.isConstOf ``Real.pi then
    return ⟨mkApp (mkConst ``Term.pi) γExpr, mkApp2 (mkConst ``reify_pi) γExpr envExpr, none⟩
  -- 5. Direct `Smooth.Lang.Term.denote` recognition (preserving closed named definitions)
  if let some res ← tryReifyTermDenoteReal? ctx envExpr γExpr e e then
    return res
  -- 6. Pattern match standard Mathlib & arithmetic forms
  if let some res ← reifyRealMatch? ctx envExpr γExpr e then
    return res
  -- 7. Unary Mathlib functions of arity 1 and closed function `Term.denote` application
  if e.isApp then
    let fn := e.appFn!
    let arg := e.appArg!
    if let some fnName := fn.constName? then
      if let some opName := unaryOpOfConst? fnName then
        let argRes ← reifyRealCore ctx envExpr arg
        return mkUnaryRes γExpr envExpr (mkConst opName) argRes.term arg argRes.proof
    if let some (_, τ, tFn) ← tryMatchTermDenote? fn then
      if ← isDefEq τ (mkConst ``STy.fn |>.app (mkConst ``STy.real) |>.app (mkConst ``STy.real)) then
        let argRes ← reifyRealCore ctx envExpr arg
        let rTy := mkSTyExpr .real
        let (fnTerm, fnPf) ←
          if ctx.isEmpty && (← isDefEq envExpr mkDenoteEnvNil) then
            pure (tFn, mkAppN (mkConst ``reify_denote_fn_closed) #[tFn, fn, ← mkEqRefl fn])
          else
            pure (mkApp3 (mkConst ``Term.wkClosed) γExpr (mkSTyExpr (.fn .real .real)) tFn,
              mkAppN (mkConst ``reify_denote_fn_wkClosed) #[γExpr, envExpr, tFn, fn, ← mkEqRefl fn])
        let appTerm := mkAppN (mkConst ``Term.app) #[γExpr, rTy, rTy, fnTerm, argRes.term]
        let pf := mkAppN (mkConst ``reify_app)
          #[γExpr, rTy, rTy, envExpr, fnTerm, argRes.term, fn, arg, fnPf, argRes.proof]
        return ⟨appTerm, pf, none⟩
  -- 8. Controlled beta / Function.comp / id / core reduction / alias-to-denote
  let eBeta := e.headBeta
  if eBeta != e then
    return ← reifyRealCore ctx envExpr eBeta
  if e.isAppOfArity ``Function.comp 6 || e.isAppOfArity ``id 2 then
    if let some eUnfolded ← unfoldDefinition? e then
      return ← reifyRealCore ctx envExpr eUnfolded
  let eCore ← whnfCore e
  if eCore != e then
    return ← reifyRealCore ctx envExpr eCore
  if let some eDen ← unfoldToTermDenote? e then
    if let some res ← tryReifyTermDenoteReal? ctx envExpr γExpr eDen e then
      return res
  throwError "reifyRealExpr: unsupported real expression{indentExpr e}"

/-- Reify a function expression `f : ℝ → ℝ` into `(tf : Term Γ (.fn .real .real), pf : tf.denote env = f)`. -/
partial def reifyRealFn (ctx : List (FVarId × STy)) (envExpr : Expr) (f : Expr) :
    MetaM ReifyResult := do
  let f := (← instantiateMVars f).consumeMData
  let γExpr := mkSTyList (ctx.map (·.2))
  let rTy := mkSTyExpr .real
  let fnRR := mkSTyExpr (.fn .real .real)
  if let some (_, τ, tFn) ← tryMatchTermDenote? f then
    if ← isDefEq τ fnRR then
      if ctx.isEmpty && (← isDefEq envExpr mkDenoteEnvNil) then
        let pf := mkAppN (mkConst ``reify_denote_fn_closed) #[tFn, f, ← mkEqRefl f]
        return ⟨tFn, pf⟩
      else
        let tm := mkApp3 (mkConst ``Term.wkClosed) γExpr fnRR tFn
        let pf := mkAppN (mkConst ``reify_denote_fn_wkClosed) #[γExpr, envExpr, tFn, f, ← mkEqRefl f]
        return ⟨tm, pf⟩
  match f with
  | .lam xName xTy body bi =>
      if !(← isDefEq xTy (mkConst ``Real)) then
        throwError "reifyRealFn: expected ℝ domain, got {xTy}"
      withLocalDecl xName bi xTy fun xFVar => do
        let bodyInst := body.instantiate1 xFVar
        let newCtx := (xFVar.fvarId!, .real) :: ctx
        let newEnv := mkDenoteEnvCons rTy γExpr xFVar envExpr
        let bodyRes ← reifyRealCore newCtx newEnv bodyInst
        let hBodyLam ← mkLambdaFVars #[xFVar] bodyRes.proof
        let tLam := mkAppN (mkConst ``Term.lam) #[γExpr, rTy, rTy, bodyRes.term]
        let pf := mkAppN (mkConst ``reify_lam) #[γExpr, rTy, rTy, envExpr, bodyRes.term, f, hBodyLam]
        return ⟨tLam, pf⟩
  | _ =>
      if let some fDen ← unfoldToTermDenote? f then
        if let some (_, τ, tFn) ← tryMatchTermDenote? fDen then
          if ← isDefEq τ fnRR then
            if ctx.isEmpty && (← isDefEq envExpr mkDenoteEnvNil) then
              let pf := mkAppN (mkConst ``reify_denote_fn_closed) #[tFn, f, ← mkEqRefl f]
              return ⟨tFn, pf⟩
            else
              let tm := mkApp3 (mkConst ``Term.wkClosed) γExpr fnRR tFn
              let pf := mkAppN (mkConst ``reify_denote_fn_wkClosed) #[γExpr, envExpr, tFn, f, ← mkEqRefl f]
              return ⟨tm, pf⟩
      withLocalDecl `x .default (mkConst ``Real) fun xFVar => do
        let bodyInst := (mkApp f xFVar).headBeta
        let newCtx := (xFVar.fvarId!, .real) :: ctx
        let newEnv := mkDenoteEnvCons rTy γExpr xFVar envExpr
        let bodyRes ← reifyRealCore newCtx newEnv bodyInst
        let hBodyLam ← mkLambdaFVars #[xFVar] bodyRes.proof
        let tLam := mkAppN (mkConst ``Term.lam) #[γExpr, rTy, rTy, bodyRes.term]
        let pf := mkAppN (mkConst ``reify_lam) #[γExpr, rTy, rTy, envExpr, bodyRes.term, f, hBodyLam]
        return ⟨tLam, pf⟩

end

/-- Reify a Lean real expression `e : ℝ` in context `ctx` under environment `envExpr`
    into `(term : Term Γ .real, proof : term.denote envExpr = e)`. -/
def reifyRealExpr (ctx : List (FVarId × STy)) (envExpr : Expr) (e : Expr) :
    MetaM (Expr × Expr) := do
  let res ← reifyRealCore ctx envExpr e
  return (res.term, res.proof)


end

end Smooth.Tactic
