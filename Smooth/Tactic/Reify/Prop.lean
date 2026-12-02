module

public import Smooth.Tactic.Reify.Lemmas
public meta import Smooth.Tactic.Reify.Prob
public meta import Smooth.Tactic.Reify.Real
public meta import Smooth.Lang.Syntax
public meta import Smooth.Lang.Denote
public meta import Smooth.Tactic.Rat
public meta import Lean

/-!
# Proposition and `SBool` Goal Reifier (`Smooth.Tactic.Reify.Prop`)

`MetaM` reifier for real inequalities, compact intervals, bounded quantifiers, unique roots,
and `SBool` propositions (`reifySBoolExpr`, `reifyPropGoal`).
-/

namespace Smooth.Tactic

public meta section

open Lean Meta
open Smooth.Lang

private def isRealZero (e : Expr) : MetaM (Option Expr) := matchRealZero? e

private def isRealOne (e : Expr) : MetaM (Option Expr) := matchRealOne? e

private def matchRealIccMem? (P : Expr) : Option (Expr × Expr × Expr) := matchRealIccMemBVar? P

private def matchRealLe? (P : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr P with
  | LE.le α _ a b =>
      if ← isDefEq α (mkConst ``Real) then return some (a, b) else return none
  | _ => return none

private def matchRealIccAnd? (P : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  match_expr P with
  | And p1 p2 =>
      let some (lo, x1) ← matchRealLe? p1 | return none
      let some (x2, hi) ← matchRealLe? p2 | return none
      if ← isDefEq x1 x2 then
        return some (x1, lo, hi)
      return none
  | _ => return none

private def matchForallIccStrict? (P : Expr) : MetaM (Option (Name × BinderInfo × Expr × Expr × Expr × Bool)) := do
  let P := P.consumeMData
  if let .forallE xName xTy inner bi := P then
    if ← isDefEq xTy (mkConst ``Real) then
      if let .forallE _ dom body _ := inner then
        if !body.hasLooseBVar 0 then
          if let some (xBVar, lo, hi) := matchRealIccMem? dom then
            if xBVar == mkBVar 0 then
              return some (xName, bi, lo, hi, body.lowerLooseBVars 1 1, true)
          else if let some (lo, xBVar) ← matchRealLe? dom then
            if xBVar == mkBVar 0 then
              if let .forallE _ dom2 body2 _ := body then
                if !body2.hasLooseBVar 0 then
                  if let some (xBVar2, hi) ← matchRealLe? dom2 then
                    if xBVar2 == mkBVar 1 then
                      return some (xName, bi, lo, hi, (body2.lowerLooseBVars 1 1).lowerLooseBVars 1 1, false)
  return none

private def matchExistsIcc? (P : Expr) :
    MetaM (Option (Name × BinderInfo × Expr × Expr × Expr × Bool)) := do
  match_expr P with
  | Exists α pred =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      if let .lam xName _ body bi := pred.consumeMData then
        let matchAnd? : Option (Expr × Expr × Expr × Bool) := match_expr body with
          | And lhs rhs =>
              match matchRealIccMem? lhs with
              | some (xBVar, lo, hi) =>
                  if xBVar == mkBVar 0 then some (lo, hi, rhs, true) else none
              | none => none
          | _ => none
        if let some (lo, hi, rhs, isIcc) := matchAnd? then
          return some (xName, bi, lo, hi, rhs, isIcc)
        -- Also match `∃ x, lo ≤ x ∧ x ≤ hi ∧ P x` (right-associated `And`)
        let matchLeAnd? : Option (Expr × Expr × Expr) := match_expr body with
          | And p1 p23 =>
              match_expr p23 with
              | And p2 p3 =>
                  match_expr p1 with
                  | LE.le α1 _ lo x1 =>
                      match_expr p2 with
                      | LE.le α2 _ x2 hi =>
                          if x1 == mkBVar 0 && x2 == mkBVar 0 && α1.isConstOf ``Real && α2.isConstOf ``Real then
                            some (lo, hi, p3)
                          else none
                      | _ => none
                  | _ => none
              | _ => none
          | _ => none
        if let some (lo, hi, rhs) := matchLeAnd? then
          return some (xName, bi, lo, hi, rhs, false)
      return none
  | _ => return none

private def mkForallRescaledTerm (γExpr taExpr tbExpr tpTerm : Expr) : Expr :=
  let rTy := mkSTyExpr .real
  let sbTy := mkSTyExpr .sbool
  let fnRS := mkSTyExpr (.fn .real .sbool)
  let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) rTy γExpr
  let wkStep := mkAppN (mkConst ``Wk.step) #[γExpr, γExpr, rTy, mkApp (mkConst ``Wk.id) γExpr]
  let tLam := mkAppN (mkConst ``Term.lam) #[γExpr, rTy, sbTy, tpTerm]
  let tfWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, fnRS, wkStep, tLam]
  let taWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, rTy, wkStep, taExpr]
  let tbWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, rTy, wkStep, tbExpr]
  let var0 := mkApp3 (mkConst ``Term.var) γ1 rTy (mkApp2 (mkConst ``Member.here) rTy γExpr)
  let diffBA := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.sub, tbWk, taWk]
  let scaled := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.mul, diffBA, var0]
  let arg := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.add, taWk, scaled]
  let appTerm := mkAppN (mkConst ``Term.app) #[γ1, rTy, sbTy, tfWk, arg]
  mkAppN (mkConst ``Term.lam) #[γExpr, rTy, sbTy, appTerm]

private def reifyRelReal (ctx : List (FVarId × STy)) (envExpr γExpr : Expr)
    (termCtor lemmaName : Name) (α a b : Expr) : MetaM (Option ReifyResult) := do
  if !(← isDefEq α (mkConst ``Real)) then
    return none
  let (ta, ha) ← reifyRealExpr ctx envExpr a
  let (tb, hb) ← reifyRealExpr ctx envExpr b
  let term := mkApp3 (mkConst termCtor) γExpr ta tb
  let pf := mkAppN (mkConst lemmaName) #[γExpr, envExpr, ta, tb, a, b, ha, hb]
  return some ⟨term, pf⟩

private def tryReifySBoolDenote? (ctx : List (FVarId × STy)) (envExpr γExpr P : Expr) :
    MetaM (Option ReifyResult) := do
  let pair? : Option (Expr × Expr × Expr) := match_expr P with
    | LT.lt α _ a b => some (α, a, b)
    | GT.gt α _ b a => some (α, a, b)
    | _ => none
  let some (α, zeroE, denoteCand) := pair? | return none
  if !(← isDefEq α (mkConst ``Real)) then return none
  let some hz ← isRealZero zeroE | return none
  let denoteExpr ← match ← tryMatchTermDenote? denoteCand with
    | some _ => pure denoteCand
    | none =>
        let some d ← unfoldToTermDenote? denoteCand | return none
        pure d
  let some (_, τ, t') ← tryMatchTermDenote? denoteExpr | return none
  if !(← isDefEq τ (mkConst ``STy.sbool)) then return none
  if ctx.isEmpty && (← isDefEq envExpr mkDenoteEnvNil) then
    let zeroR ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Real), some (mkNatLit 0), none]
    let dTerm ← mkAppM ``Smooth.Lang.Term.denote #[t', mkDenoteEnvNil]
    let ltZero ← mkAppM ``LT.lt #[zeroR, dTerm]
    if ← isDefEq P ltZero then
      return some ⟨t', mkApp (mkConst ``id [Level.zero]) P⟩
  let tm := mkApp3 (mkConst ``Term.wkClosed) γExpr (mkConst ``STy.sbool) t'
  let pf := mkAppN (mkConst ``reify_denote_sbool_pos) #[γExpr, envExpr, t', zeroE, hz]
  return some ⟨tm, pf⟩

mutual

private partial def reifySBoolMatch? (ctx : List (FVarId × STy)) (envExpr γExpr P : Expr) :
    MetaM (Option ReifyResult) := do
  if let some res ← tryReifySBoolDenote? ctx envExpr γExpr P then
    return some res
  match_expr P with
  | And p1 p2 =>
      let r1 ← reifySBoolExpr ctx envExpr p1
      let r2 ← reifySBoolExpr ctx envExpr p2
      let term := mkApp3 (mkConst ``Term.sAnd) γExpr r1.term r2.term
      let pf := mkAppN (mkConst ``reify_and_of_pos)
        #[γExpr, envExpr, r1.term, r2.term, p1, p2, r1.proof, r2.proof]
      return some ⟨term, pf⟩
  | Or p1 p2 =>
      let r1 ← reifySBoolExpr ctx envExpr p1
      let r2 ← reifySBoolExpr ctx envExpr p2
      let term := mkApp3 (mkConst ``Term.sOr) γExpr r1.term r2.term
      let pf := mkAppN (mkConst ``reify_or_of_pos)
        #[γExpr, envExpr, r1.term, r2.term, p1, p2, r1.proof, r2.proof]
      return some ⟨term, pf⟩
  | LT.lt α _ a b => reifyRelReal ctx envExpr γExpr ``Term.ltReal ``reify_lt_of_pos α a b
  | GT.gt α _ a b => reifyRelReal ctx envExpr γExpr ``Term.gtReal ``reify_gt_of_pos α a b
  | LE.le α _ a b => reifyRelReal ctx envExpr γExpr ``Term.ltReal ``reify_le_of_pos α a b
  | GE.ge α _ a b => reifyRelReal ctx envExpr γExpr ``Term.gtReal ``reify_ge_of_pos α a b
  | _ => return none

private partial def reifyQuantBody (ctx : List (FVarId × STy)) (envExpr γExpr : Expr)
    (xName : Name) (bi : BinderInfo) (body : Expr) : MetaM (Expr × Expr × Expr) := do
  let rTy := mkSTyExpr .real
  withLocalDecl xName bi (mkConst ``Real) fun xFVar => do
    let bodyInst := body.instantiate1 xFVar
    let newCtx := (xFVar.fvarId!, .real) :: ctx
    let newEnv := mkDenoteEnvCons rTy γExpr xFVar envExpr
    let bRes ← reifySBoolExpr newCtx newEnv bodyInst
    let pPred ← mkLambdaFVars #[xFVar] bodyInst
    let hpLam ← mkLambdaFVars #[xFVar] bRes.proof
    return (bRes.term, pPred, hpLam)

/-- Reify a proposition `P : Prop` into `(term : Term Γ .sbool, proof : 0 < term.denote env → P)`. -/
partial def reifySBoolExpr (ctx : List (FVarId × STy)) (envExpr : Expr) (P : Expr) :
    MetaM ReifyResult := do
  let P := (← instantiateMVars P).consumeMData
  let γExpr := mkSTyList (ctx.map (·.2))
  let rTy := mkSTyExpr .real
  let sbTy := mkSTyExpr .sbool
  -- 1. Bounded universal quantification `∀ x ∈ Set.Icc a b, ...` or `∀ x, a ≤ x → x ≤ b → ...`
  if let some (xName, bi, lo, hi, body, isIcc) ← matchForallIccStrict? P then
    let (tpTerm, pPred, hpLam) ← reifyQuantBody ctx envExpr γExpr xName bi body
    let tLam := mkAppN (mkConst ``Term.lam) #[γExpr, rTy, sbTy, tpTerm]
    if let (some h0, some h1) := (← isRealZero lo, ← isRealOne hi) then
      let term := mkApp2 (mkConst ``Term.forall01) γExpr tLam
      let lemmaName := if isIcc then ``reify_forallIcc01_eq_of_pos else ``reify_forallLe01_of_pos
      let pf := mkAppN (mkConst lemmaName) #[γExpr, envExpr, tpTerm, lo, hi, pPred, h0, h1, hpLam]
      return ⟨term, pf⟩
    else
      let (ta, ha) ← reifyRealExpr ctx envExpr lo
      let (tb, hb) ← reifyRealExpr ctx envExpr hi
      let term := mkApp2 (mkConst ``Term.forall01) γExpr (mkForallRescaledTerm γExpr ta tb tpTerm)
      let lemmaName := if isIcc then ``reify_forallIcc_of_pos else ``reify_forallLe_of_pos
      let pf := mkAppN (mkConst lemmaName) #[γExpr, envExpr, ta, tb, tpTerm, lo, hi, pPred, ha, hb, hpLam]
      return ⟨term, pf⟩
  -- 2. Bounded existential quantification `∃ x ∈ Set.Icc a b, ...` or `∃ x, a ≤ x ∧ x ≤ b ∧ ...`
  if let some (xName, bi, lo, hi, body, isIcc) ← matchExistsIcc? P then
    let (tpTerm, pPred, hpLam) ← reifyQuantBody ctx envExpr γExpr xName bi body
    let tLam := mkAppN (mkConst ``Term.lam) #[γExpr, rTy, sbTy, tpTerm]
    if let (some h0, some h1) := (← isRealZero lo, ← isRealOne hi) then
      let term := mkApp2 (mkConst ``Term.exists01) γExpr tLam
      let lemmaName := if isIcc then ``reify_existsIcc01_eq_of_pos else ``reify_existsLe01_of_pos
      let pf := mkAppN (mkConst lemmaName) #[γExpr, envExpr, tpTerm, lo, hi, pPred, h0, h1, hpLam]
      return ⟨term, pf⟩
    else
      let loRes ← reifyRealCore ctx envExpr lo
      let hiRes ← reifyRealCore ctx envExpr hi
      if let (some (qLo, hLo), some (qHi, hHi)) := (loRes.rat?, hiRes.rat?) then
        if qLo ≤ qHi then
          let habProof ← mkRatLeProof qLo qHi lo hi hLo hHi
          let term := mkApp2 (mkConst ``Term.exists01) γExpr
            (mkForallRescaledTerm γExpr loRes.term hiRes.term tpTerm)
          let lemmaName := if isIcc then ``reify_existsIcc_of_pos else ``reify_existsLe_of_pos
          let pf := mkAppN (mkConst lemmaName)
            #[γExpr, envExpr, loRes.term, hiRes.term, tpTerm, lo, hi, pPred, habProof,
              loRes.proof, hiRes.proof, hpLam]
          return ⟨term, pf⟩
      throwError "reifySBoolExpr: existential quantifier only supported on [0, 1] or rational [a, b] with a ≤ b:{indentExpr P}"
  -- 3. Interval membership `x ∈ Set.Icc lo hi` nested inside an `.sbool` formula
  if let some (x, lo, hi) := matchRealIccMem? P then
    let (tlo, hlo) ← reifyRealExpr ctx envExpr lo
    let (tx, hx) ← reifyRealExpr ctx envExpr x
    let (thi, hhi) ← reifyRealExpr ctx envExpr hi
    let lt1 := mkApp3 (mkConst ``Term.ltReal) γExpr tlo tx
    let lt2 := mkApp3 (mkConst ``Term.ltReal) γExpr tx thi
    let term := mkApp3 (mkConst ``Term.sAnd) γExpr lt1 lt2
    let pf := mkAppN (mkConst ``reify_mem_Icc_of_pos)
      #[γExpr, envExpr, tlo, tx, thi, lo, x, hi, hlo, hx, hhi]
    return ⟨term, pf⟩
  -- 4. Propositional connectives and real inequalities
  if P.isConstOf ``True then
    let term := mkApp2 (mkConst ``Term.sboolLit) γExpr (mkConst ``Bool.true)
    let pf := mkApp2 (mkConst ``reify_sbool_true_of_pos) γExpr envExpr
    return ⟨term, pf⟩
  if let some res ← reifySBoolMatch? ctx envExpr γExpr P then
    return res
  let P' ← whnfCore P
  if P' != P then
    return ← reifySBoolExpr ctx envExpr P'
  throwError "reifySBoolExpr: unsupported proposition{indentExpr P}"

end

private def matchUniqueRoot? (P : Expr) :
    MetaM (Option (Name × BinderInfo × Expr × Expr × Expr × Expr × Bool)) := do
  match_expr P with
  | ExistsUnique α pred =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let pred := pred.consumeMData
      let .lam rName _ body bi := pred | return none
      let matchAnd? : MetaM (Option (Expr × Expr × Expr × Expr × Bool)) := match_expr body with
        | And dom eqProp => do
            let some (rBVar, lo, hi) := matchRealIccMem? dom | return none
            if rBVar != mkBVar 0 || lo.hasLooseBVar 0 || hi.hasLooseBVar 0 then return none
            match_expr eqProp with
            | Eq eqTy lhsBody rhsBody =>
                if !(← isDefEq eqTy (mkConst ``Real)) then return none
                return some (lo, hi, lhsBody, rhsBody, true)
            | _ => return none
        | _ => return none
      if let some (lo, hi, lhsBody, rhsBody, isIcc) ← matchAnd? then
        return some (rName, bi, lo, hi, lhsBody, rhsBody, isIcc)
      match_expr body with
      | And p1 p23 =>
          match_expr p23 with
          | And p2 p3 =>
              match_expr p1 with
              | LE.le α1 _ lo r1 =>
                  match_expr p2 with
                  | LE.le α2 _ r2 hi =>
                      if r1 == mkBVar 0 && r2 == mkBVar 0 &&
                          (← isDefEq α1 (mkConst ``Real)) && (← isDefEq α2 (mkConst ``Real)) &&
                          !lo.hasLooseBVar 0 && !hi.hasLooseBVar 0 then
                        match_expr p3 with
                        | Eq eqTy lhsBody rhsBody =>
                            if !(← isDefEq eqTy (mkConst ``Real)) then return none
                            return some (rName, bi, lo, hi, lhsBody, rhsBody, false)
                        | _ => return none
                      else return none
                  | _ => return none
              | _ => return none
          | _ => return none
      | _ => return none
  | _ => return none

/-- Classify and reify a closed proposition `P : Prop` into a closed `Term [] .sbool` or
    `Term [] .real` with a verified soundness implication proof. -/
partial def reifyPropGoal (P : Expr) : MetaM GoalReify := do
  let P := (← instantiateMVars P).consumeMData
  let γExpr := mkNilSTy
  let envExpr := mkDenoteEnvNil
  let reifyIcc (x lo hi : Expr) : MetaM GoalReify := do
    let (tx, hx) ← reifyRealExpr [] envExpr x
    let loCore ← reifyRealCore [] envExpr lo
    let hiCore ← reifyRealCore [] envExpr hi
    match loCore.rat?, hiCore.rat? with
    | some (qLo, hLoEq), some (qHi, hHiEq) =>
        let qLoExpr := mkRatExpr qLo
        let qHiExpr := mkRatExpr qHi
        let qLoReal ← mkRatCastReal qLoExpr
        let qHiReal ← mkRatCastReal qHiExpr
        let pf := mkAppN (mkConst ``reify_mem_Icc_rat_of_bounds)
          #[γExpr, envExpr, tx, qLoExpr, qHiExpr, lo, hi, x, hLoEq, hHiEq, hx]
        return {
          kind := .realIcc
          term := tx
          proof := pf
          lo? := some qLoReal
          hi? := some qHiReal
          loRat? := some qLo
          hiRat? := some qHi
        }
    | _, _ =>
        let pf := mkAppN (mkConst ``reify_mem_Icc_of_bounds) #[γExpr, envExpr, tx, lo, hi, x, hx]
        return {
          kind := .realIcc
          term := tx
          proof := pf
          lo? := some lo
          hi? := some hi
          loRat? := none
          hiRat? := none
        }
  -- 1. `x ∈ Set.Icc lo hi`
  if let some (x, lo, hi) := matchRealIccMem? P then
    return ← reifyIcc x lo hi
  -- 2. `lo ≤ x ∧ x ≤ hi`
  if let some (x, lo, hi) ← matchRealIccAnd? P then
    return ← reifyIcc x lo hi
  -- 3. `∀ x ∈ Set.Icc a b, ...` (or `∀ x, a ≤ x → x ≤ b → ...`)
  if let some _ ← matchForallIccStrict? P then
    let res ← reifySBoolExpr [] envExpr P
    return { kind := .forall01, term := res.term, proof := res.proof }
  -- 4. `∃ x ∈ Set.Icc a b, ...`
  if let some _ ← matchExistsIcc? P then
    let res ← reifySBoolExpr [] envExpr P
    return { kind := .exists01, term := res.term, proof := res.proof }
  -- 5. `∃! r ∈ Set.Icc lo hi, lhs r = rhs r`
  if let some (rName, bi, lo, hi, lhsBody, rhsBody, isIcc) ← matchUniqueRoot? P then
    let rTy := mkConst ``Real
    let lhsFn := Expr.lam rName rTy lhsBody bi
    let rhsFn := Expr.lam rName rTy rhsBody bi
    let diffFn ← withLocalDecl rName bi rTy fun rFVar => do
      let diffBody ← mkAppM ``HSub.hSub #[lhsBody.instantiate1 rFVar, rhsBody.instantiate1 rFVar]
      mkLambdaFVars #[rFVar] diffBody
    let fRes ← reifyRealFn [] envExpr diffFn
    let fEqProof := mkAppN (mkConst ``reify_uniqueRoot_fn_eq) #[fRes.term, diffFn, fRes.proof]
    let loCore? ← tryExtractRatFromCore? lo
    let hiCore? ← tryExtractRatFromCore? hi
    let info : UniqueRootInfo := {
      fTerm := fRes.term
      fExpr := diffFn
      fEqProof := fEqProof
      lo := lo
      hi := hi
      loRat? := loCore?.map (·.1)
      hiRat? := hiCore?.map (·.1)
      loEqProof? := loCore?.map (·.2)
      hiEqProof? := hiCore?.map (·.2)
    }
    let lemmaName := if isIcc then ``reify_uniqueRoot_of_eq else ``reify_uniqueRoot_le_of_eq
    let pf := mkAppN (mkConst lemmaName) #[lo, hi, lhsFn, rhsFn, fRes.term, fEqProof]
    return {
      kind := .uniqueRoot
      term := fRes.term
      proof := pf
      lo? := some lo
      hi? := some hi
      loRat? := info.loRat?
      hiRat? := info.hiRat?
      uniqueRoot? := some info
    }
  -- 6. `P₁ ∧ P₂` / `P₁ ∨ P₂` / inequalities
  match_expr P with
  | And _ _ =>
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .sboolConj, term := res.term, proof := res.proof }
  | Or _ _ =>
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .sboolDisj, term := res.term, proof := res.proof }
  | LT.lt _ _ _ _ =>
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .realPos, term := res.term, proof := res.proof }
  | GT.gt _ _ _ _ =>
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .realPos, term := res.term, proof := res.proof }
  | LE.le _ _ _ _ =>
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .realPos, term := res.term, proof := res.proof }
  | GE.ge _ _ _ _ =>
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .realPos, term := res.term, proof := res.proof }
  | _ =>
      let P' ← whnfCore P
      if P' != P then
        return ← reifyPropGoal P'
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .realPos, term := res.term, proof := res.proof }


end

end Smooth.Tactic
