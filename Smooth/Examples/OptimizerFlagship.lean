module

public import Smooth.Lang.Optimize

@[expose] public section

/-!
# Optimizer Flagship (`Smooth.Examples.OptimizerFlagship`)

Kernel-heavy examples for `Smooth.Lang.Optimize`. This module is not imported by `Smooth`, so it
does not slow the default build. Check it with `lake build Smooth.Examples.OptimizerFlagship`.
-/

namespace Smooth.Lang.Opt

open Smooth
open MeasureTheory

/-! ### Flagship: sensitivity of a nine-voter majority

If each of nine independent voters is correct with probability `p`, the majority is correct with
probability `R(p) = 126 p⁵ - 420 p⁶ + 540 p⁷ - 315 p⁸ + 70 p⁹`, the expanded form produced by
inclusion-exclusion. Its sensitivity `R'(p) = 630 p⁴ (1 - p)⁴` is the Beta(5, 5) density and
peaks at `630 / 256 = 2.4609375`, at `p = 1 / 2`.

Enclosures of `max01 R'` at `prec := 24`, `optSteps := 64`:

* original term: `[2.460938, 107.800871]`, width `105.3`;
* optimized term: `[2.460938, 2.470588]`, width `0.0097`.

The original still has width `11.8` at `optSteps := 512`. -/

/-- The reliability polynomial of a 5-of-9 majority, in expanded monomial form. -/
def majorityReliability {Γ : List STy} : Term (.real :: Γ) .real :=
  let p : Term (.real :: Γ) .real := .var .here
  .binaryOp .add
    (.binaryOp .sub
      (.binaryOp .add
        (.binaryOp .sub
          (.binaryOp .mul (.ratLit 126) (.powNat 5 p))
          (.binaryOp .mul (.ratLit 420) (.powNat 6 p)))
        (.binaryOp .mul (.ratLit 540) (.powNat 7 p)))
      (.binaryOp .mul (.ratLit 315) (.powNat 8 p)))
    (.binaryOp .mul (.ratLit 70) (.powNat 9 p))

/-- Peak sensitivity `max_{p ∈ [0, 1]} R'(p)`. -/
def majoritySensitivity : Term [] .real :=
  .max01 (.lam (.deriv (.lam majorityReliability) (.var .here)))

/-- Shared evaluator configuration for the before/after comparison. -/
def flagshipCfg : EvalConfig := { prec := 24, optSteps := 64 }

/-- The unoptimized check fails at the flagship configuration. -/
theorem majoritySensitivity_unoptimized_fails :
    checkClosedBound flagshipCfg majoritySensitivity (246 / 100) (248 / 100) = false := by
  decide +kernel

/-- The optimized check passes at the same configuration. -/
theorem majoritySensitivity_optimized_passes :
    checkOptimizedBound flagshipCfg majoritySensitivity (246 / 100) (248 / 100) = true := by
  decide +kernel

/-- The peak sensitivity of a nine-voter majority, as a statement about Mathlib reals. -/
theorem majority9_peak_sensitivity :
    sSup ((fun p : ℝ => deriv (fun q : ℝ =>
        126 * q ^ 5 - 420 * q ^ 6 + 540 * q ^ 7 - 315 * q ^ 8 + 70 * q ^ 9) p) ''
      Set.Icc (0 : ℝ) 1) ∈ Set.Icc (246 / 100 : ℝ) (248 / 100) := by
  have h := mem_Icc_of_checkOptimizedBound majoritySensitivity_optimized_passes
  simp only [majoritySensitivity, majorityReliability, Term.denote, BinaryOp.denote,
    DenoteEnv.lookup, Rat.cast_ofNat] at h
  norm_num at h ⊢
  exact h

/-- No probability moves a nine-voter majority faster than `2.48` per unit of voter accuracy. -/
theorem majority9_sensitivity_le (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun q : ℝ =>
      126 * q ^ 5 - 420 * q ^ 6 + 540 * q ^ 7 - 315 * q ^ 8 + 70 * q ^ 9) p ≤ 248 / 100 := by
  have hcd : ContDiff ℝ 2 (fun q : ℝ =>
      126 * q ^ 5 - 420 * q ^ 6 + 540 * q ^ 7 - 315 * q ^ 8 + 70 * q ^ 9) := by fun_prop
  have hcont : Continuous (deriv (fun q : ℝ =>
      126 * q ^ 5 - 420 * q ^ 6 + 540 * q ^ 7 - 315 * q ^ 8 + 70 * q ^ 9)) :=
    hcd.continuous_deriv (by norm_num)
  have hbdd := (isCompact_Icc.image_of_continuousOn
    (hcont.continuousOn (s := Set.Icc (0 : ℝ) 1))).bddAbove
  exact (le_csSup hbdd (Set.mem_image_of_mem _ hp)).trans majority9_peak_sensitivity.2

/-- The exact-integration rule turns `∫₀¹ x (1 - x) dx` into the literal `1 / 6`. -/
example :
    checkOptimizedBound {}
      (.integral01 (.lam (.binaryOp .mul (.var .here)
        (.binaryOp .sub (.ratLit 1) (.var .here))))) (166 / 1000) (167 / 1000) = true := by
  decide +kernel

/-- A term the Bernstein rewrite makes worse: `max (1 - (x - 1/2)^12 + x/100)` on `[0, 1]`. -/
def bernsteinRegression : Term [] .real :=
  .max01 (.lam (.binaryOp .add
    (.binaryOp .sub (.ratLit 1)
      (.powNat 12 (.binaryOp .sub (.var .here) (.ratLit (1 / 2)))))
    (.binaryOp .div (.var .here) (.ratLit 100))))

/-- The original term needs little search, and a failing check exhausts its whole budget. -/
def regressionCfg : EvalConfig := { prec := 24, optSteps := 4 }

/-- The optimized form alone cannot prove this bound. -/
theorem bernsteinRegression_optimized_fails :
    checkClosedBound regressionCfg (optimize bernsteinRegression) (10097 / 10000) (10098 / 10000) =
      false := by
  decide +kernel

/-- `checkBestBound` keeps the proof available from the original term. -/
theorem bernsteinRegression_best_passes :
    checkBestBound regressionCfg bernsteinRegression (10097 / 10000) (10098 / 10000) = true := by
  decide +kernel

end Smooth.Lang.Opt

#print axioms Smooth.Lang.Opt.majoritySensitivity_unoptimized_fails
#print axioms Smooth.Lang.Opt.majoritySensitivity_optimized_passes
#print axioms Smooth.Lang.Opt.majority9_peak_sensitivity
#print axioms Smooth.Lang.Opt.majority9_sensitivity_le
#print axioms Smooth.Lang.Opt.bernsteinRegression_optimized_fails
#print axioms Smooth.Lang.Opt.bernsteinRegression_best_passes
