module

public import Smooth.Lang.Eval
public import Smooth.Lang.Typed
public import Smooth.Probability.OpenSets

@[expose] public section

/-!
# Language Evaluator, Typing & Open-Set Probability Tests (`Smooth.Tests.Lang`)

Extracted `decide +kernel` reflection examples and axiom checks from `Smooth.Lang.Eval`,
`Smooth.Lang.Typed`, and `Smooth.Probability.OpenSets`.
-/

namespace Smooth.Lang

/-! ### Concrete Kernel-Checked Reflection Examples (`Smooth.Lang.Eval`) -/

/-- Closed term computing `Real.sqrt 2`. -/
def termSqrt2 : Term [] .real :=
  .unaryOp .sqrt (.ratLit 2)

theorem check_termSqrt2 :
    checkClosedBound { prec := 24 } termSqrt2 (141 / 100) (142 / 100) = true := by
  decide +kernel

theorem termSqrt2_mem_Icc :
    termSqrt2.denote .nil ∈ Set.Icc ((141 / 100 : Rat) : ℝ) ((142 / 100 : Rat) : ℝ) :=
  mem_Icc_of_checkClosedBound_pure (by decide) check_termSqrt2

/-- Closed term computing the 3rd derivative of `fun x => Real.sin (Real.exp x)` at `0`. -/
def termThirdDerivSinExp : Term [] .real :=
  .nthDeriv 3 (.lam (.unaryOp .sin (.unaryOp .exp (.var .here)))) (.ratLit 0)

theorem check_termThirdDerivSinExp :
    checkClosedBound { prec := 24 } termThirdDerivSinExp (-253 / 100) (-252 / 100) = true := by
  decide +kernel

theorem termThirdDerivSinExp_mem_Icc :
    termThirdDerivSinExp.denote .nil ∈
      Set.Icc ((-253 / 100 : Rat) : ℝ) ((-252 / 100 : Rat) : ℝ) :=
  mem_Icc_of_checkClosedBound_pure (by decide) check_termThirdDerivSinExp

/-- Closed term computing the 1st derivative of `fun x => x ^ 3` at `2`. -/
def termDerivCube : Term [] .real :=
  .deriv (.lam (.powNat 3 (.var .here))) (.ratLit 2)

theorem check_termDerivCube :
    checkClosedBound { prec := 24 } termDerivCube (1199 / 100) (1201 / 100) = true := by
  decide +kernel

theorem termDerivCube_mem_Icc :
    termDerivCube.denote .nil ∈ Set.Icc ((1199 / 100 : Rat) : ℝ) ((1201 / 100 : Rat) : ℝ) :=
  mem_Icc_of_checkClosedBound_pure (by decide) check_termDerivCube

/-- Closed term computing `∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2)`. -/
def termIntegralExpNegSq : Term [] .real :=
  .integral01 (.lam (.unaryOp .exp (.unaryOp .neg (.powNat 2 (.var .here)))))

theorem check_termIntegralExpNegSq :
    checkClosedBound { prec := 16, quadDepth := 3 } termIntegralExpNegSq (70 / 100) (79 / 100) = true := by
  decide +kernel

theorem termIntegralExpNegSq_mem_Icc :
    termIntegralExpNegSq.denote .nil ∈
      Set.Icc ((70 / 100 : Rat) : ℝ) ((79 / 100 : Rat) : ℝ) := by
  refine mem_Icc_of_checkClosedBound (termRegular_integral01_closed (by decide) ?_)
    check_termIntegralExpNegSq
  have hfun :
      (Term.lam (.unaryOp .exp (.unaryOp .neg (.powNat 2 (.var .here)))) : Term [] (.fn .real .real)).denote
        .nil = fun x => Real.exp (-(x ^ 2)) := by
    funext x
    simp [Term.denote, UnaryOp.denote, DenoteEnv.lookup]
  rw [hfun]
  fun_prop

/-- Closed `.sbool` term asserting `∀ x ∈ [0, 1], x < Real.exp x`. -/
def termForallExpGtId : Term [] .sbool :=
  .forall01 (.lam (.gtReal (.unaryOp .exp (.var .here)) (.var .here)))

theorem check_termForallExpGtId :
    checkClosedSBoolPos { prec := 16, optSteps := 16 } termForallExpGtId = true := by
  decide +kernel

theorem termForallExpGtId_pos : 0 < termForallExpGtId.denote .nil := by
  refine pos_of_checkClosedSBoolPos (termRegular_forall01_closed (by decide) ?_)
    check_termForallExpGtId
  have hfun :
      (Term.lam (.gtReal (.unaryOp .exp (.var .here)) (.var .here)) : Term [] (.fn .real .sbool)).denote
        .nil = fun x => Real.exp x - x := by
    funext x
    simp [Term.denote, UnaryOp.denote, DenoteEnv.lookup]
  rw [hfun]
  fun_prop

theorem check_termIntegralExpNegSq_tight :
    checkClosedBound { prec := 24, quadDepth := 3, quadOrder := 6 }
      termIntegralExpNegSq (7468 / 10000) (7469 / 10000) = true := by
  decide +kernel

theorem termIntegralExpNegSq_tight_mem_Icc :
    (∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2))) ∈
      Set.Icc (7468 / 10000 : ℝ) (7469 / 10000) := by
  have hmem : termIntegralExpNegSq.denote .nil ∈
      Set.Icc ((7468 / 10000 : Rat) : ℝ) ((7469 / 10000 : Rat) : ℝ) :=
    mem_Icc_of_checkClosedBound
      (termRegular_integral01_closed (by decide) (by
        have hfun :
            (Term.lam (.unaryOp .exp (.unaryOp .neg (.powNat 2 (.var .here)))) :
              Term [] (.fn .real .real)).denote .nil = fun x => Real.exp (-(x ^ 2)) := by
          funext x
          simp [Term.denote, UnaryOp.denote, DenoteEnv.lookup]
        rw [hfun]
        fun_prop))
      check_termIntegralExpNegSq_tight
  have hden : termIntegralExpNegSq.denote .nil = ∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2)) := by
    simp [termIntegralExpNegSq, Term.denote, UnaryOp.denote, DenoteEnv.lookup]
  rw [hden] at hmem
  norm_num at hmem ⊢
  exact hmem

/-- Closed term computing `iteratedDeriv 2 (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1`. -/
def termSecondDerivIntegralExpMul : Term [] .real :=
  .nthDeriv 2
    (.lam (.integral01 (.lam (.unaryOp .exp (.binaryOp .mul (.var (.there .here)) (.var .here))))))
    (.ratLit 1)

theorem check_termSecondDerivIntegralExpMul :
    checkClosedBound { prec := 24, quadDepth := 2, quadOrder := 4 }
      termSecondDerivIntegralExpMul (718 / 1000) (719 / 1000) = true := by
  decide +kernel

/-- Second derivative of a parametric integral. Its regularity follows from typing. -/
theorem termSecondDerivIntegralExpMul_mem_Icc :
    iteratedDeriv 2 (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1 ∈
      Set.Icc (718 / 1000 : ℝ) (719 / 1000) := by
  have hmem := Typed.mem_Icc_of_check_typed
    (Typed.checkReg_sound termSecondDerivIntegralExpMul (by decide +kernel))
    check_termSecondDerivIntegralExpMul
  have hden : termSecondDerivIntegralExpMul.denote .nil =
      iteratedDeriv 2 (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1 := by
    simp [termSecondDerivIntegralExpMul, Term.denote, UnaryOp.denote, BinaryOp.denote,
      DenoteEnv.lookup]
  rw [hden] at hmem
  norm_num at hmem ⊢
  exact hmem

end Smooth.Lang

/-! ### Typed Regularity Examples (`Smooth.Lang.Typed`) -/

namespace Smooth.Lang.Typed

/-- `∫₀¹ log (1 + x²) dx`. Typing `log` requires a proof that its argument is positive. -/
def logOnePlusSq : Term [] .real :=
  .integral01 (.lam (.unaryOp .log
    (.binaryOp .add (.ratLit 1) (.powNat 2 (.var .here)))))

theorem logOnePlusSq_mem :
    logOnePlusSq.denote .nil ∈ Set.Icc ((26 / 100 : Rat) : ℝ) ((27 / 100 : Rat) : ℝ) :=
  mem_Icc_of_check_typed (cfg := { prec := 24, quadDepth := 3, quadOrder := 4 })
    (checkReg_sound _ (by decide +kernel)) (by decide +kernel)

/-- A two-level integral whose inner integrand captures the outer variable. -/
def nestedExpProd : Term [] .real :=
  .integral01 (.lam (.integral01 (.lam
    (.unaryOp .exp (.binaryOp .mul (.var (.there .here)) (.var .here))))))

theorem nestedExpProd_mem :
    nestedExpProd.denote .nil ∈ Set.Icc ((13 / 10 : Rat) : ℝ) ((14 / 10 : Rat) : ℝ) :=
  mem_Icc_of_check_typed (cfg := { prec := 20, quadDepth := 2, quadOrder := 2 })
    (checkReg_sound _ (by decide +kernel)) (by decide +kernel)

/-- A log-partition function. Positivity flows through the integral into `log`. -/
def logPartition : Term [] .real :=
  .unaryOp .log (.integral01 (.lam (.unaryOp .exp (.unaryOp .sin (.var .here)))))

theorem logPartition_reg : Reg logPartition := checkReg_sound _ (by decide +kernel)

/-- A variable has no positivity refinement. -/
theorem not_pos_var {Γ : List STy} (m : Member .real Γ) : ¬ HasSort .pos (.var m) := by
  intro h
  cases h

/-- `log x` for an unconstrained `x` is rejected. -/
theorem log_var_untypable {Γ : List STy} {σ : RSort} (m : Member .real Γ) :
    inferSort (.unaryOp .log (.var m)) ≠ some σ := by
  simp [inferSort, inferUnary]

end Smooth.Lang.Typed

/-! ### Open-Set Probability Worked Examples (`Smooth.Probability.OpenSets`) -/

namespace Smooth.Probability.OpenSets

open Smooth Smooth.Lang MeasureTheory Set TopologicalSpace

/-- `n` adjacent cells of width `w` starting at `a`. -/
def uniformCells (a w : Int) : Nat → List (Int × Int)
  | 0 => []
  | n + 1 => (a, a + w) :: uniformCells (a + w) w n

/-- Evaluator configuration for the examples: cells of width `2^(-7)` or finer on a `2^(-16)`
grid. -/
def exCfg : EvalConfig := { prec := 16 }

/-- The smooth Boolean `1/2 < sin x`; its boundary in `[0, 1]` is `π / 6`. -/
def sinGtHalf : Term [] (.fn .real .sbool) :=
  .lam (.gtReal (.unaryOp .sin (.var .here)) (.ratLit (1 / 2)))

theorem predFn_sinGtHalf (x : ℝ) : predFn sinGtHalf x = Real.sin x - 1 / 2 := by
  simp [predFn, sinGtHalf, Term.denote, UnaryOp.denote, DenoteEnv.lookup]

theorem check_sinGtHalf_lower :
    checkEventLower exCfg sinGtHalf (uniformCells (135 * 256) 256 121) (121 / 256) = true := by
  decide +kernel

theorem check_sinGtHalf_upper :
    checkEventUpper exCfg sinGtHalf (uniformCells 0 256 133) (123 / 256) = true := by
  decide +kernel

/-- Two-sided enclosure of `P(1/2 < sin U)`, whose exact value is `1 - π / 6 ≈ 0.4764`. -/
theorem sin_event_enclosure :
    ENNReal.ofReal ((121 / 256 : ℚ) : ℝ) ≤
        volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 1 / 2 < Real.sin x} ∧
      volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 1 / 2 < Real.sin x} ≤
        ENNReal.ofReal ((123 / 256 : ℚ) : ℝ) := by
  have hset : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 1 / 2 < Real.sin x} =
      {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 0 < predFn sinGtHalf x} := by
    ext x
    simp only [mem_ofPred_eq, predFn_sinGtHalf, sub_pos]
  rw [hset]
  exact ⟨event_lower (termRegular_of_isPureTerm _ (by decide) _) check_sinGtHalf_lower,
    event_upper (termRegular_of_isPureTerm _ (by decide) _) check_sinGtHalf_upper⟩

/-- The smooth Boolean `2 < exp x`; its boundary is the irrational point `log 2`. -/
def expGtTwo : Term [] (.fn .real .sbool) :=
  .lam (.gtReal (.unaryOp .exp (.var .here)) (.ratLit 2))

theorem predFn_expGtTwo (x : ℝ) : predFn expGtTwo x = Real.exp x - 2 := by
  simp [predFn, expGtTwo, Term.denote, UnaryOp.denote, DenoteEnv.lookup]

theorem check_expGtTwo_lower :
    checkEventLower exCfg expGtTwo (uniformCells (89 * 512) 512 39) (39 / 128) = true := by
  decide +kernel

theorem check_expGtTwo_upper :
    checkEventUpper exCfg expGtTwo (uniformCells 0 512 88) (40 / 128) = true := by
  decide +kernel

/-- Two-sided enclosure of `P(2 < exp U)`, whose exact value is `1 - log 2 ≈ 0.3069`. -/
theorem exp_event_enclosure :
    ENNReal.ofReal ((39 / 128 : ℚ) : ℝ) ≤
        volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 2 < Real.exp x} ∧
      volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 2 < Real.exp x} ≤
        ENNReal.ofReal ((40 / 128 : ℚ) : ℝ) := by
  have hset : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 2 < Real.exp x} =
      {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 0 < predFn expGtTwo x} := by
    ext x
    simp only [mem_ofPred_eq, predFn_expGtTwo, sub_pos]
  rw [hset]
  exact ⟨event_lower (termRegular_of_isPureTerm _ (by decide) _) check_expGtTwo_lower,
    event_upper (termRegular_of_isPureTerm _ (by decide) _) check_expGtTwo_upper⟩

/-- The event `1/3 < y`, to be read under the law of `X = U²`. -/
def gtThird : Term [] (.fn .real .sbool) := .lam (.gtReal (.var .here) (.ratLit (1 / 3)))

/-- The same event pulled back along `u ↦ u²`. -/
def sqGtThird : Term [] (.fn .real .sbool) :=
  .lam (.gtReal (.powNat 2 (.var .here)) (.ratLit (1 / 3)))

theorem predFn_gtThird (y : ℝ) : predFn gtThird y = y - 1 / 3 := by
  simp [predFn, gtThird, Term.denote, DenoteEnv.lookup]

theorem predFn_sqGtThird (x : ℝ) : predFn sqGtThird x = x ^ 2 - 1 / 3 := by
  simp [predFn, sqGtThird, Term.denote, DenoteEnv.lookup]

theorem continuous_gtThird : Continuous (predFn gtThird) := by
  have : predFn gtThird = fun y => y - 1 / 3 := funext predFn_gtThird
  rw [this]
  fun_prop

theorem check_sqGtThird_lower :
    checkEventLower exCfg sqGtThird (uniformCells (74 * 512) 512 54) (54 / 128) = true := by
  decide +kernel

theorem check_sqGtThird_upper :
    checkEventUpper exCfg sqGtThird (uniformCells 0 512 73) (55 / 128) = true := by
  decide +kernel

/-- Non-uniform law: for `X = U²`, `P(1/3 < X) = 1 - 1/√3 ≈ 0.4226` lies in `[54/128, 55/128]`. -/
theorem sq_law_event_enclosure :
    ENNReal.ofReal ((54 / 128 : ℚ) : ℝ) ≤
        (unitLaw.map (fun u : ℝ => u ^ 2))
          ((trueEvent gtThird continuous_gtThird : Opens ℝ) : Set ℝ) ∧
      (unitLaw.map (fun u : ℝ => u ^ 2))
          ((trueEvent gtThird continuous_gtThird : Opens ℝ) : Set ℝ) ≤
        ENNReal.ofReal ((55 / 128 : ℚ) : ℝ) := by
  have hf : Measurable (fun u : ℝ => u ^ 2) := by fun_prop
  have hcomp : ∀ x, predFn sqGtThird x = predFn gtThird ((fun u : ℝ => u ^ 2) x) := fun x => by
    rw [predFn_sqGtThird, predFn_gtThird]
  exact ⟨pushforward_event_lower hf _ hcomp (termRegular_of_isPureTerm _ (by decide) _)
      check_sqGtThird_lower,
    pushforward_event_upper hf _ hcomp (termRegular_of_isPureTerm _ (by decide) _)
      check_sqGtThird_upper⟩

end Smooth.Probability.OpenSets

section AxiomCheck

private meta def assertStandardAxioms (thmNames : List Lean.Name) :
    Lean.Elab.Command.CommandElabM Unit := do
  for nm in thmNames do
    let axs ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms nm)
    for ax in axs do
      if ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
        throwError "theorem '{nm}' depends on non-standard axiom '{ax}'"

local elab "#check_lang_test_axioms" : command =>
  assertStandardAxioms [
    ``Smooth.Lang.Typed.nestedExpProd_mem,
    ``Smooth.Lang.termSecondDerivIntegralExpMul_mem_Icc,
    ``Smooth.Probability.OpenSets.sin_event_enclosure,
    ``Smooth.Probability.OpenSets.exp_event_enclosure,
    ``Smooth.Probability.OpenSets.sq_law_event_enclosure
  ]

#check_lang_test_axioms

end AxiomCheck
