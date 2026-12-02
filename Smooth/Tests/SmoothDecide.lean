module

public import Smooth.Tactic.SmoothDecide
public meta import Smooth.Tactic.SmoothDecide
public import Smooth.Lang.Stdlib

@[expose] public section

namespace Smooth.Tactic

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

def smokeHausdorffDef : Term [] smooth_ty[ R ] := smooth[
  (fun (a b : R × R) =>
    max (max01 (fun x => -(max01 (fun t => -(abs ((a.1 + (a.2 - a.1) * x) - (b.1 + (b.2 - b.1) * t)))))))
        (max01 (fun t => -(max01 (fun x => -(abs ((a.1 + (a.2 - a.1) * x) - (b.1 + (b.2 - b.1) * t))))))))
    (0, 1) (1 / 2, 2)
]

theorem smoke_hausdorff_dsl :
    smokeHausdorffDef.denote .nil ∈ Set.Icc (9 / 10 : ℝ) (11 / 10) := by
  smooth_decide

def smokeRaytraceDef : Term [] smooth_ty[ R ] := smooth[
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
