module

public import Smooth.Tactic.Reify
public meta import Smooth.Tactic.Reify
public import Smooth.Lang.Stdlib

@[expose] public section

namespace Smooth.Tactic

/-! ### Compile-Time Reification & Kernel Typecheck Tests -/

section Tests

open Lean Elab Command Term Meta

private def testCompactRealProg : Smooth.Lang.Term [] smooth_ty[ R ] := smooth[
  sqrt 2 + sin 1
]

private noncomputable def testCompactRealAlias : ℝ :=
  testCompactRealProg.denote .nil

private def testCompactSBoolProg : Smooth.Lang.Term [] smooth_ty[ SBool ] := smooth[
  0 < exp 1
]

private def testCompactFnProg : Smooth.Lang.Term [] smooth_ty[ R → R ] := smooth[
  fun x => cos x + x
]

private meta def assertReifyRealClosed (label : String) (stx : TSyntax `term)
    (expectedConst? : Option Name := none) : CommandElabM Unit :=
  liftTermElabM do
    let e ← Elab.Term.elabTerm stx (some (mkConst ``Real))
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let (tm, pf) ← Smooth.Tactic.reifyRealExpr [] (mkConst ``Smooth.Lang.DenoteEnv.nil) e
    Meta.check tm
    Meta.check pf
    if let some nm := expectedConst? then
      if tm != Lean.mkConst nm then
        throwError "test '{label}' failed: expected compact constant {nm}, got{indentExpr tm}"
    let expectedTy ← mkEq (← mkAppM ``Smooth.Lang.Term.denote #[tm, mkConst ``Smooth.Lang.DenoteEnv.nil]) e
    let actualTy ← inferType pf
    if !(← isDefEq actualTy expectedTy) then
      throwError "test '{label}' failed: proof type{indentExpr actualTy}\nis not defeq to{indentExpr expectedTy}"

private meta def assertReifyRealOpen1 (label : String) (stxFn : TSyntax `term) : CommandElabM Unit :=
  liftTermElabM do
    let fnTy := mkForall `x .default (mkConst ``Real) (mkConst ``Real)
    let fnE ← Elab.Term.elabTerm stxFn (some fnTy)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let fnE ← instantiateMVars fnE
    withLocalDecl `x .default (mkConst ``Real) fun xFVar => do
      let e := (mkApp fnE xFVar).headBeta
      let ctx := [(xFVar.fvarId!, Smooth.Lang.STy.real)]
      let envExpr := mkAppN (mkConst ``Smooth.Lang.DenoteEnv.cons)
        #[mkConst ``Smooth.Lang.STy.real,
          mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Smooth.Lang.STy),
          xFVar, mkConst ``Smooth.Lang.DenoteEnv.nil]
      let (tm, pf) ← Smooth.Tactic.reifyRealExpr ctx envExpr e
      Meta.check tm
      Meta.check pf
      let expectedTy ← mkEq (← mkAppM ``Smooth.Lang.Term.denote #[tm, envExpr]) e
      let actualTy ← inferType pf
      if !(← isDefEq actualTy expectedTy) then
        throwError "test '{label}' failed: proof type{indentExpr actualTy}\nis not defeq to{indentExpr expectedTy}"

private meta def assertReifyProp (label : String) (expectedKind : Smooth.Tactic.GoalKind)
    (stx : TSyntax `term) (expectedConst? : Option Name := none)
    (expectedLoRat? : Option Rat := none) (expectedHiRat? : Option Rat := none) :
    CommandElabM Unit :=
  liftTermElabM do
    let P ← Elab.Term.elabTerm stx (some (mkSort Level.zero))
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let P ← instantiateMVars P
    let gr ← Smooth.Tactic.reifyPropGoal P
    if gr.kind != expectedKind then
      throwError "test '{label}' failed: expected kind {repr expectedKind}, got {repr gr.kind}"
    if let some nm := expectedConst? then
      if gr.term != Lean.mkConst nm then
        throwError "test '{label}' failed: expected compact constant {nm}, got{indentExpr gr.term}"
      if !gr.proof.isAppOfArity ``id 1 then
        throwError "test '{label}' failed: expected `id` proof, got{indentExpr gr.proof}"
    if let some qLo := expectedLoRat? then
      if gr.loRat? != some qLo then
        throwError "test '{label}' failed: expected loRat? = {qLo}, got {repr gr.loRat?}"
    if let some qHi := expectedHiRat? then
      if gr.hiRat? != some qHi then
        throwError "test '{label}' failed: expected hiRat? = {qHi}, got {repr gr.hiRat?}"
    Meta.check gr.term
    Meta.check gr.proof
    let actualTy ← inferType gr.proof
    match gr.kind with
    | .realIcc =>
        let some lo := gr.lo? | throwError "test '{label}': missing lo?"
        let some hi := gr.hi? | throwError "test '{label}': missing hi?"
        let d ← mkAppM ``Smooth.Lang.Term.denote #[gr.term, mkConst ``Smooth.Lang.DenoteEnv.nil]
        let hlo ← mkAppM ``LE.le #[lo, d]
        let hhi ← mkAppM ``LE.le #[d, hi]
        let expectedTy := mkForall `hlo .default hlo (mkForall `hhi .default hhi P)
        if !(← isDefEq actualTy expectedTy) then
          throwError "test '{label}' failed: proof type{indentExpr actualTy}\nis not defeq to{indentExpr expectedTy}"
    | .uniqueRoot =>
        let some info := gr.uniqueRoot? | throwError "test '{label}': missing uniqueRoot?"
        Meta.check info.fTerm
        Meta.check info.fEqProof
        let dFn ← mkAppM ``Smooth.Lang.Term.denote #[info.fTerm, mkConst ``Smooth.Lang.DenoteEnv.nil]
        let expectedEqTy ← withLocalDecl `r .default (mkConst ``Real) fun rFVar => do
          let lhs := (mkApp info.fExpr rFVar).headBeta
          let rhs := mkApp dFn rFVar
          mkForallFVars #[rFVar] (← mkEq lhs rhs)
        let actualEqTy ← inferType info.fEqProof
        if !(← isDefEq actualEqTy expectedEqTy) then
          throwError "test '{label}' failed: fEqProof type{indentExpr actualEqTy}\nis not defeq to{indentExpr expectedEqTy}"
        let uniqProp ← withLocalDecl `r .default (mkConst ``Real) fun rFVar => do
          let mem ← mkAppM ``Membership.mem #[← mkAppM ``Set.Icc #[info.lo, info.hi], rFVar]
          let zeroR := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Real) (mkNatLit 0)
            (← synthInstance (mkApp2 (mkConst ``OfNat [Level.zero]) (mkConst ``Real) (mkNatLit 0)))
          let eq0 ← mkEq (mkApp dFn rFVar) zeroR
          let pred ← mkLambdaFVars #[rFVar] (← mkAppM ``And #[mem, eq0])
          mkAppM ``ExistsUnique #[pred]
        let expectedProofTy := mkForall `huniq .default uniqProp P
        if !(← isDefEq actualTy expectedProofTy) then
          throwError "test '{label}' failed: proof type{indentExpr actualTy}\nis not defeq to{indentExpr expectedProofTy}"
    | _ =>
        let d ← mkAppM ``Smooth.Lang.Term.denote #[gr.term, mkConst ``Smooth.Lang.DenoteEnv.nil]
        let zeroR := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Real) (mkNatLit 0)
          (← synthInstance (mkApp2 (mkConst ``OfNat [Level.zero]) (mkConst ``Real) (mkNatLit 0)))
        let hpos ← mkAppM ``LT.lt #[zeroR, d]
        let expectedTy := mkForall `hpos .default hpos P
        if !(← isDefEq actualTy expectedTy) then
          throwError "test '{label}' failed: proof type{indentExpr actualTy}\nis not defeq to{indentExpr expectedTy}"

private meta def assertStandardAxioms (thmNames : List Name) : CommandElabM Unit := do
  for nm in thmNames do
    let axs ← liftCoreM (Lean.collectAxioms nm)
    for ax in axs do
      if ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
        throwError "theorem '{nm}' depends on non-standard axiom '{ax}'"

local elab "#test_reify_suite" : command => do
  -- Real expressions
  assertReifyRealClosed "sqrt 2" (← `(Real.sqrt 2))
  assertReifyRealOpen1 "exp x - 1 - x" (← `(fun x : ℝ => Real.exp x - 1 - x))
  assertReifyRealClosed "iteratedDeriv 3"
    (← `(_root_.iteratedDeriv 3 (fun x : ℝ => Real.sin (Real.exp x)) 0))
  assertReifyRealClosed "deriv"
    (← `(_root_.deriv (fun x : ℝ => Real.log (x ^ 2 + 1)) 1))
  assertReifyRealClosed "deriv of under-integral"
    (← `(_root_.deriv (fun y : ℝ => ∫ x in (0 : ℝ)..1, Real.exp (-(y * x) ^ 2)) 1))
  assertReifyRealClosed "integral 0..1"
    (← `(∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2)))
  assertReifyRealClosed "integral a..b"
    (← `(∫ x in (1 : ℝ)..3, Real.sin x))
  assertReifyRealClosed "casts, inv, zpow, let, comp"
    (← `(let y : ℝ := ((4 : ℕ) : ℝ) + ((-3 : ℤ) : ℝ) + ((3 / 4 : ℚ) : ℝ) + (2 : ℝ)⁻¹ + (2 : ℝ) ^ (-2 : ℤ)
         ((Real.sin ∘ Real.exp) 0) + id y))
  assertReifyRealClosed "numerics & pi & ops"
    (← `(max (min (|(-3 / 4 : ℝ) + 0.5 - 1e-3 * Real.pi|) ((2 : ℝ) ^ (3 : ℕ))) ((2 : ℝ) ^ (0.5 : ℝ))))
  assertReifyRealClosed "all special functions"
    (← `(Real.tan (Real.arctan 0.5) + Real.arcsin 0.5 + Real.arccos 0.5 +
         Real.sinh 1 + Real.cosh 1 + Real.tanh 1 +
         Real.arsinh 1 + Real.arcosh 2 + Real.artanh 0.5 + Real.Gamma (2.5 : ℝ)))
  -- Direct Term.denote recognition (closed, compact def, alias, open context, and sbool)
  assertReifyRealClosed "direct Term.denote inline"
    (← `((Smooth.Lang.Term.unaryOp .sqrt (Smooth.Lang.Term.ratLit 2) : Smooth.Lang.Term [] .real).denote .nil))
  assertReifyRealClosed "direct Term.denote named compact"
    (← `(testCompactRealProg.denote .nil)) (expectedConst? := ``testCompactRealProg)
  assertReifyRealClosed "direct Term.denote alias"
    (← `(testCompactRealAlias)) (expectedConst? := ``testCompactRealProg)
  assertReifyRealOpen1 "Term.denote in open context (wkClosed)"
    (← `(fun x : ℝ => x + testCompactRealProg.denote .nil))
  assertReifyRealClosed "Term.denote fn application"
    (← `(testCompactFnProg.denote .nil 1))
  assertReifyRealClosed "Term.denote fn under integral01"
    (← `(∫ x in (0 : ℝ)..1, testCompactFnProg.denote .nil x))
  -- Optimization & root patterns
  assertReifyRealClosed "sSup on [0, 1]"
    (← `(sSup ((fun x : ℝ => Real.sin (2 * x) - x ^ 2) '' Set.Icc (0 : ℝ) 1)))
  assertReifyRealClosed "sSup on [a, b] rescaled"
    (← `(sSup ((fun x : ℝ => Real.cos x) '' Set.Icc (1 : ℝ) 3)))
  assertReifyRealClosed "sSup on [0, pi] rescaled"
    (← `(sSup ((fun x : ℝ => Real.cos x) '' Set.Icc (0 : ℝ) Real.pi)))
  assertReifyRealClosed "sInf on [0, 1]"
    (← `(sInf ((fun x : ℝ => Real.exp x - x) '' Set.Icc (0 : ℝ) 1)))
  assertReifyRealClosed "sInf on [a, b] rescaled"
    (← `(sInf ((fun x : ℝ => Real.sin x) '' Set.Icc (0.5 : ℝ) 2)))
  assertReifyRealClosed "firstRoot set builder"
    (← `(sInf { x ∈ Set.Icc (0 : ℝ) 1 | Real.cos (5 * x) ≤ 0 }))
  assertReifyRealClosed "firstRoot Set.ofPred"
    (← `(sInf (Set.ofPred (fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1 ∧ Real.cos x - x ≤ 0))))
  assertReifyRealClosed "firstRoot le bounds"
    (← `(sInf { x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ Real.cos (5 * x) ≤ 0 }))
  -- Unbounded probability patterns
  assertReifyRealClosed "gaussianReal 0 1 fourth moment"
    (← `(∫ x : ℝ, (x : ℝ) ^ 4 ∂(ProbabilityTheory.gaussianReal 0 1)))
  assertReifyRealClosed "gaussianReal 0 1 cos"
    (← `(∫ x : ℝ, Real.cos x ∂(ProbabilityTheory.gaussianReal 0 1)))
  assertReifyRealClosed "poisson tsum inverse"
    (← `(∑' k : ℕ, Real.exp (-2) * 2 ^ k / (k.factorial : ℝ) * (1 / (1 + (k : ℝ)))))
  assertReifyRealClosed "poisson tsum mul_div & rat neg"
    (← `(∑' k : ℕ, Real.exp (-1 / 2) * ((1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * (1 / (1 + (k : ℝ)))))
  assertReifyRealClosed "poisson tsum multi-occ"
    (← `(∑' k : ℕ, Real.exp (-1.5) * (1.5 : ℝ) ^ k / (k.factorial : ℝ) * ((k : ℝ) ^ 2 + (k : ℝ))))
  assertReifyRealClosed "gammaExpectation"
    (← `((Real.Gamma (3 / 2 : ℝ))⁻¹ *
      ∫ x in Set.Ioi (0 : ℝ), x ^ ((3 / 2 : ℝ) - 1) * Real.exp (-x) * (1 / (1 + x))))
  assertReifyRealClosed "gammaExpectation simplified exp"
    (← `((Real.Gamma (3 / 2 : ℝ))⁻¹ *
      ∫ x in Set.Ioi (0 : ℝ), x ^ (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-x)))
  assertReifyRealClosed "gammaExpectation commuted & multi-factor"
    (← `((Real.Gamma (2 : ℝ))⁻¹ *
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1) * x * Real.cos x))
  assertReifyRealClosed "gammaExpectation oneDiv"
    (← `((1 / Real.Gamma (2 : ℝ)) *
      ∫ x in Set.Ioi (0 : ℝ), x ^ ((2 : ℝ) - 1) * Real.exp (-x) * Real.cos x))
  -- Proposition goals
  assertReifyProp "forall01" .forall01
    (← `(∀ x ∈ Set.Icc (0 : ℝ) 1, x < Real.exp x))
  assertReifyProp "forallLe01" .forall01
    (← `(∀ x : ℝ, 0 ≤ x → x ≤ 1 → x < Real.exp x))
  assertReifyProp "forallIab" .forall01
    (← `(∀ x ∈ Set.Icc (1 : ℝ) 2, 0 < Real.log x + 1))
  assertReifyProp "forallNested" .forall01
    (← `(∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, (x * y < 2) ∧ (x + y ∈ Set.Icc (-1 : ℝ) 3)))
  assertReifyProp "exists01" .exists01
    (← `(∃ x ∈ Set.Icc (0 : ℝ) 1, Real.cos x < x))
  assertReifyProp "existsIab" .exists01
    (← `(∃ x ∈ Set.Icc (1 : ℝ) 2, Real.log x > 0))
  assertReifyProp "existsLe01" .exists01
    (← `(∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ Real.cos x < x))
  assertReifyProp "sbool Term.denote pos" .realPos
    (← `(0 < testCompactSBoolProg.denote .nil)) (expectedConst? := ``testCompactSBoolProg)
  assertReifyProp "sbool Term.denote in forall" .forall01
    (← `(∀ _x ∈ Set.Icc (0 : ℝ) 1, 0 < testCompactSBoolProg.denote .nil))
  assertReifyProp "uniqueRoot cos x = x" .uniqueRoot
    (← `(∃! r ∈ Set.Icc (73908 / 100000 : ℝ) (73909 / 100000), Real.cos r = r))
    (expectedLoRat? := some (73908 / 100000)) (expectedHiRat? := some (73909 / 100000))
  assertReifyProp "uniqueRoot le bounds" .uniqueRoot
    (← `(∃! r : ℝ, (0 : ℝ) ≤ r ∧ r ≤ 1 ∧ Real.cos r = r))
    (expectedLoRat? := some 0) (expectedHiRat? := some 1)
  assertReifyProp "realPos lt" .realPos
    (← `(Real.sqrt 2 < 1.5))
  assertReifyProp "realPos gt" .realPos
    (← `(Real.exp 1 > 2.7))
  assertReifyProp "realIcc mem" .realIcc
    (← `(Real.sqrt 2 ∈ Set.Icc (1414 / 1000 : ℝ) (1415 / 1000)))
  assertReifyProp "realIcc and" .realIcc
    (← `((1.414 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.415))
  assertReifyProp "sboolConj" .sboolConj
    (← `((0 < Real.exp 1) ∧ (Real.sin 1 < 1)))
  assertReifyProp "sboolDisj" .sboolDisj
    (← `((Real.cos 0 < 0) ∨ (0 < Real.exp 0)))
  -- Axiom cleanliness check across all exported helper theorems
  assertStandardAxioms [
    ``Smooth.Tactic.ratCast_inv,
    ``Smooth.Tactic.ratCast_div,
    ``Smooth.Tactic.rat_le_of_eq_of_decide,
    ``Smooth.Tactic.reify_rat_nonneg,
    ``Smooth.Tactic.reify_zero_le_of_nonneg,
    ``Smooth.Tactic.reify_neg_le_zero_of_nonneg,
    ``Smooth.Tactic.reify_neg_le_of_nonneg,
    ``Smooth.Tactic.reify_var,
    ``Smooth.Tactic.reify_var_eq,
    ``Smooth.Tactic.reify_lam,
    ``Smooth.Tactic.reify_let,
    ``Smooth.Tactic.reify_ratLit,
    ``Smooth.Tactic.reify_pi,
    ``Smooth.Tactic.reify_unary,
    ``Smooth.Tactic.reify_binary,
    ``Smooth.Tactic.reify_powNat,
    ``Smooth.Tactic.reify_zpow_nat,
    ``Smooth.Tactic.reify_zpow_neg,
    ``Smooth.Tactic.reify_deriv,
    ``Smooth.Tactic.reify_iteratedDeriv,
    ``Smooth.Tactic.reify_integral01,
    ``Smooth.Tactic.reify_integral01_eq,
    ``Smooth.Tactic.reify_integral_Iab,
    ``Smooth.Tactic.reify_app,
    ``Smooth.Tactic.reify_denote_closed,
    ``Smooth.Tactic.reify_denote_wkClosed,
    ``Smooth.Tactic.reify_denote_fn_closed,
    ``Smooth.Tactic.reify_denote_fn_wkClosed,
    ``Smooth.Tactic.reify_denote_sbool_pos,
    ``Smooth.Tactic.image_affine_Icc01,
    ``Smooth.Tactic.reify_max01,
    ``Smooth.Tactic.reify_max01_eq,
    ``Smooth.Tactic.reify_max_Iab,
    ``Smooth.Tactic.reify_min01,
    ``Smooth.Tactic.reify_min01_eq,
    ``Smooth.Tactic.reify_min_Iab,
    ``Smooth.Tactic.reify_firstRoot,
    ``Smooth.Tactic.reify_firstRoot_eq,
    ``Smooth.Tactic.reify_firstRoot_le_eq,
    ``Smooth.Tactic.reify_gaussianIntegral,
    ``Smooth.Tactic.reify_gaussianIntegral_eq,
    ``Smooth.Tactic.reify_poissonExpectation,
    ``Smooth.Tactic.reify_poissonExpectation_mul_div,
    ``Smooth.Tactic.rat_neg_eq,
    ``Smooth.Tactic.reify_poissonExpectation_neg_eq,
    ``Smooth.Tactic.reify_poissonExpectation_mul_div_neg_eq,
    ``Smooth.Tactic.reify_gammaExpectation,
    ``Smooth.Tactic.reify_gammaExpectation_eq,
    ``Smooth.Tactic.rat_sub_one_eq,
    ``Smooth.Tactic.reify_gammaExpectation_exp_eq,
    ``Smooth.Tactic.reify_gammaExpectation_congr,
    ``Smooth.Tactic.reify_gammaExpectation_oneDiv_congr,
    ``Smooth.Tactic.reify_uniqueRoot_fn_eq,
    ``Smooth.Tactic.reify_uniqueRoot_of_eq,
    ``Smooth.Tactic.reify_uniqueRoot_le_of_eq,
    ``Smooth.Tactic.reify_lt_of_pos,
    ``Smooth.Tactic.reify_gt_of_pos,
    ``Smooth.Tactic.reify_le_of_pos,
    ``Smooth.Tactic.reify_ge_of_pos,
    ``Smooth.Tactic.reify_sbool_true_of_pos,
    ``Smooth.Tactic.reify_and_of_pos,
    ``Smooth.Tactic.reify_or_of_pos,
    ``Smooth.Tactic.reify_forallIcc01_of_pos,
    ``Smooth.Tactic.reify_forallIcc01_eq_of_pos,
    ``Smooth.Tactic.reify_forallIcc_of_pos,
    ``Smooth.Tactic.reify_forallLe01_of_pos,
    ``Smooth.Tactic.reify_forallLe_of_pos,
    ``Smooth.Tactic.reify_existsIcc01_of_pos,
    ``Smooth.Tactic.reify_existsIcc01_eq_of_pos,
    ``Smooth.Tactic.reify_existsIcc_of_pos,
    ``Smooth.Tactic.reify_existsLe01_of_pos,
    ``Smooth.Tactic.reify_existsLe_of_pos,
    ``Smooth.Tactic.reify_mem_Icc_of_bounds,
    ``Smooth.Tactic.reify_mem_Icc_rat_of_bounds,
    ``Smooth.Tactic.reify_mem_Icc_of_pos
  ]

#test_reify_suite

end Tests

end Smooth.Tactic
