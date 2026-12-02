module

public import Smooth.Probability.Erf
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

@[expose] public section

/-!
# Verified Gaussian Expectations (`Smooth.Probability.Gaussian`)

Global polynomial growth bounds, exact Gaussian moments, exponentially decaying tail bounds,
and `gaussianIntegral` on `ℝ` with simultaneous integrability.
-/

namespace Smooth.Probability

open Smooth
open Smooth.Integral
open FloatLib.Numerics.Interval
open MeasureTheory
open scoped Nat Topology

/-! ## Section 2: Verified Unbounded Expectations (`gaussianIntegral`, `poissonExpectation`, `gammaExpectation`) -/

/-! ### 2A. Global Polynomial Growth, Gaussian Moments, Tail Bounds, and `gaussianIntegral` -/

/-- Exact polynomial representation when the `n`-th iterated derivative vanishes identically. -/
theorem eq_taylorPoly_of_iteratedDeriv_eq_zero {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hz : ∀ t : ℝ, iteratedDeriv n f t = 0) (x : ℝ) :
    f x = ∑ k ∈ Finset.range n, taylorCoeff k f 0 * x ^ k := by
  cases n with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      simpa [iteratedDeriv_zero] using hz x
  | succ m =>
      by_cases hx0 : x = 0
      · subst hx0
        rw [Finset.sum_range_succ']
        simp only [taylorCoeff_zero, pow_zero, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero,
          Finset.sum_const_zero, zero_add]
      · have hcd_uicc : ContDiffOn ℝ (m + 1) f (Set.uIcc 0 x) := hf.contDiffOn
        have hP_eq : taylorWithinEval f m (Set.uIcc 0 x) 0 x =
            ∑ k ∈ Finset.range (m + 1), taylorCoeff k f 0 * x ^ k := by
          rw [taylor_within_apply]
          apply Finset.sum_congr rfl
          intro k hk
          have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hu : UniqueDiffOn ℝ (Set.uIcc 0 x) := uniqueDiffOn_uIcc (Ne.symm hx0)
          have hcd_0 : ContDiffAt ℝ k f 0 :=
            hf.contDiffAt.of_le (by exact_mod_cast Nat.le_succ_of_le hk_le)
          have hiter : iteratedDerivWithin k f (Set.uIcc 0 x) 0 = iteratedDeriv k f 0 := by
            rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
              iteratedFDerivWithin_eq_iteratedFDeriv hu hcd_0 Set.left_mem_uIcc]
          rw [hiter, smul_eq_mul, sub_zero, taylorCoeff, div_eq_inv_mul]
          ring
        obtain ⟨ξ, _, hlag⟩ :=
          taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm hx0) hcd_uicc
        rw [hP_eq, hz ξ, zero_mul, zero_div, sub_eq_zero] at hlag
        exact hlag

/-- Global derivative-tower polynomial-growth bound from an `L∞` bound on the `n`-th derivative. -/
theorem abs_le_taylor_bound_of_iteratedDeriv_bound {n : ℕ} {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiff ℝ n f) (hM : ∀ t : ℝ, |iteratedDeriv n f t| ≤ M) (x : ℝ) :
    |f x| ≤ (∑ k ∈ Finset.range n, |taylorCoeff k f 0| * |x| ^ k) +
      (M / (n.factorial : ℝ)) * |x| ^ n := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  cases n with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial_zero, Nat.cast_one,
        div_one, pow_zero, mul_one]
      simpa [iteratedDeriv_zero] using hM x
  | succ m =>
      by_cases hx0 : x = 0
      · subst hx0
        simp only [abs_zero, zero_pow (Nat.succ_ne_zero m), mul_zero, add_zero]
        rw [Finset.sum_range_succ']
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m,
            |taylorCoeff (k + 1) f 0| * (0 : ℝ) ^ (k + 1) :=
          Finset.sum_nonneg fun k _ => by positivity
        simp [taylorCoeff_zero]
      · have hcd_uicc : ContDiffOn ℝ (m + 1) f (Set.uIcc 0 x) := hf.contDiffOn
        have hP_eq : taylorWithinEval f m (Set.uIcc 0 x) 0 x =
            ∑ k ∈ Finset.range (m + 1), taylorCoeff k f 0 * x ^ k := by
          rw [taylor_within_apply]
          apply Finset.sum_congr rfl
          intro k hk
          have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hu : UniqueDiffOn ℝ (Set.uIcc 0 x) := uniqueDiffOn_uIcc (Ne.symm hx0)
          have hcd_0 : ContDiffAt ℝ k f 0 :=
            hf.contDiffAt.of_le (by exact_mod_cast Nat.le_succ_of_le hk_le)
          have hiter : iteratedDerivWithin k f (Set.uIcc 0 x) 0 = iteratedDeriv k f 0 := by
            rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
              iteratedFDerivWithin_eq_iteratedFDeriv hu hcd_0 Set.left_mem_uIcc]
          rw [hiter, smul_eq_mul, sub_zero, taylorCoeff, div_eq_inv_mul]
          ring
        obtain ⟨ξ, _, hlag⟩ :=
          taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm hx0) hcd_uicc
        have hfx : f x = (∑ k ∈ Finset.range (m + 1), taylorCoeff k f 0 * x ^ k) +
            (iteratedDeriv (m + 1) f ξ / ((m + 1).factorial : ℝ)) * x ^ (m + 1) := by
          simp only [sub_zero] at hlag
          have hlag' : f x - (∑ k ∈ Finset.range (m + 1), taylorCoeff k f 0 * x ^ k) =
              (iteratedDeriv (m + 1) f ξ / ((m + 1).factorial : ℝ)) * x ^ (m + 1) := by
            rw [← hP_eq, div_mul_eq_mul_div]
            exact hlag
          exact (eq_add_of_sub_eq hlag').trans (add_comm _ _)
        rw [hfx]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_pow]
        · rw [sub_zero] at *
          rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
          gcongr
          exact hM ξ

theorem gaussianPDFReal_zero_one (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [ProbabilityTheory.gaussianPDFReal]

theorem integrable_abs_pow_mul_gaussianPDFReal (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x) volume := by
  have h2k : Integrable (fun x : ℝ => x ^ (2 * k) * Real.exp (-x ^ 2 / 2)) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (s := ((2 * k : ℕ) : ℝ))
      (by norm_num) (by linarith)
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Real.rpow_natCast]
    congr 2; ring
  have h0 : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) volume := by
    have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only
    congr 1; ring
  have hdom : Integrable (fun x : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) + x ^ (2 * k) * Real.exp (-x ^ 2 / 2)))
      volume := (h0.add h2k).const_mul _
  refine hdom.mono'
    ((continuous_abs.pow k).aestronglyMeasurable.mul
      (ProbabilityTheory.stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg x) k),
    abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_zero_one]
  have hpow : |x| ^ k ≤ 1 + x ^ (2 * k) := by
    rw [← (even_two_mul k).pow_abs]
    rcases le_or_gt |x| 1 with hle | hgt
    · exact (pow_le_one₀ (abs_nonneg x) hle).trans (le_add_of_nonneg_right (by positivity))
    · have := pow_le_pow_right₀ hgt.le (by omega : k ≤ 2 * k)
      linarith
  have hexp_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by positivity
  calc |x| ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
      ≤ (1 + x ^ (2 * k)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hpow hexp_nn
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-x ^ 2 / 2) + x ^ (2 * k) * Real.exp (-x ^ 2 / 2)) := by
        ring

theorem integrable_pow_mul_gaussianPDFReal (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x) volume := by
  refine (integrable_abs_pow_mul_gaussianPDFReal k).mono'
    ((continuous_pow k).aestronglyMeasurable.mul
      (ProbabilityTheory.stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]

theorem integrable_mul_gaussianPDFReal_of_polyGrowth {f : ℝ → ℝ} {n : ℕ} {C : ℕ → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hbound : ∀ x : ℝ, |f x| ≤ ∑ k ∈ Finset.range n, C k * |x| ^ k) :
    Integrable (fun x : ℝ => f x * ProbabilityTheory.gaussianPDFReal 0 1 x) volume := by
  have hint_sum : ∀ m : ℕ, Integrable (fun x : ℝ =>
      ∑ k ∈ Finset.range m, max (C k) 0 * (|x| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x))
      volume := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hfn : (fun x : ℝ =>
            ∑ k ∈ Finset.range (m + 1), max (C k) 0 *
              (|x| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x)) =
            (fun x : ℝ =>
              (∑ k ∈ Finset.range m, max (C k) 0 *
                (|x| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x)) +
              max (C m) 0 * (|x| ^ m * ProbabilityTheory.gaussianPDFReal 0 1 x)) := by
          ext x; exact Finset.sum_range_succ _ m
        rw [hfn]
        exact ih.add ((integrable_abs_pow_mul_gaussianPDFReal m).const_mul _)
  refine (hint_sum n).mono'
    (hf.mul (ProbabilityTheory.stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
  calc |f x| * ProbabilityTheory.gaussianPDFReal 0 1 x
      ≤ (∑ k ∈ Finset.range n, C k * |x| ^ k) * ProbabilityTheory.gaussianPDFReal 0 1 x :=
        mul_le_mul_of_nonneg_right (hbound x) (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)
    _ ≤ (∑ k ∈ Finset.range n, max (C k) 0 * |x| ^ k) *
          ProbabilityTheory.gaussianPDFReal 0 1 x := by
        refine mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg x) k))
          (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)
    _ = ∑ k ∈ Finset.range n, max (C k) 0 * (|x| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring

theorem integrable_mul_gaussianPDFReal_of_iteratedDeriv_bound {n : ℕ} {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiff ℝ n f) (hM : ∀ t : ℝ, |iteratedDeriv n f t| ≤ M) :
    Integrable (fun x : ℝ => f x * ProbabilityTheory.gaussianPDFReal 0 1 x) volume := by
  let C : ℕ → ℝ := fun k => if k < n then |taylorCoeff k f 0| else M / (n.factorial : ℝ)
  refine integrable_mul_gaussianPDFReal_of_polyGrowth (n := n + 1) (C := C)
    hf.continuous.aestronglyMeasurable fun x => ?_
  rw [Finset.sum_range_succ]
  have hlt : ∑ k ∈ Finset.range n, C k * |x| ^ k =
      ∑ k ∈ Finset.range n, |taylorCoeff k f 0| * |x| ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [C, Finset.mem_range.mp hk]
  have hn : C n * |x| ^ n = (M / (n.factorial : ℝ)) * |x| ^ n := by
    simp [C]
  rw [hlt, hn]
  exact abs_le_taylor_bound_of_iteratedDeriv_bound hf hM x

/-- Exact raw moment `E[X^k]` of a standard normal `N(0, 1)`. -/
def gaussianMoment : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => (k + 1) * gaussianMoment k

theorem gaussianMoment_even (m : ℕ) : gaussianMoment (2 * m) = Nat.doubleFactorial (2 * m - 1) := by
  induction m with
  | zero => simp [gaussianMoment]
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, gaussianMoment, ih]
      cases m with
      | zero => simp
      | succ k =>
          rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
            show 2 * (k + 1) + 2 - 1 = (2 * k + 1) + 2 by omega,
            Nat.doubleFactorial_add_two]
          ring

theorem gaussianMoment_odd (m : ℕ) : gaussianMoment (2 * m + 1) = 0 := by
  induction m with
  | zero => simp [gaussianMoment]
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, gaussianMoment, ih, mul_zero]

private theorem integrable_pow_mul_exp_neg_half_sq (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-x ^ 2 / 2)) volume := by
  have h := (integrable_pow_mul_gaussianPDFReal k).const_mul (Real.sqrt (2 * Real.pi))
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [gaussianPDFReal_zero_one]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc Real.sqrt (2 * Real.pi) * (x ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)))
      = (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) * (x ^ k * Real.exp (-x ^ 2 / 2)) := by
        ring
    _ = x ^ k * Real.exp (-x ^ 2 / 2) := by rw [mul_inv_cancel₀ hsq, one_mul]

theorem integral_pow_mul_gaussianPDFReal (k : ℕ) :
    (∫ x : ℝ, x ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x) = (gaussianMoment k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · simp only [pow_zero, one_mul, gaussianMoment, Nat.cast_one]
        exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
      · simp only [zero_add, pow_one, gaussianMoment, Nat.cast_zero]
        have h0 : (∫ x : ℝ, x * Real.exp (-x ^ 2 / 2)) = 0 := by
          have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => -Real.exp (-u ^ 2 / 2))
              (x * Real.exp (-x ^ 2 / 2)) x := by
            intro x
            have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-x) x := by
              have hp := (hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)
              convert hp using 1
              ring
            convert h1.exp.neg using 1
            ring
          exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv
            (by simpa only [pow_one] using integrable_pow_mul_exp_neg_half_sq 1)
            ((integrable_pow_mul_exp_neg_half_sq 0).neg.congr (ae_of_all _ fun u => by simp))
        have hmul : (fun x : ℝ => x * ProbabilityTheory.gaussianPDFReal 0 1 x) =
            (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-x ^ 2 / 2))) := by
          ext x; rw [gaussianPDFReal_zero_one]; ring
        rw [hmul, integral_const_mul, h0, mul_zero]
      · have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => -(u ^ (k + 1) * Real.exp (-u ^ 2 / 2)))
            (x ^ (k + 2) * Real.exp (-x ^ 2 / 2) -
              ((k + 1 : ℕ) : ℝ) * (x ^ k * Real.exp (-x ^ 2 / 2))) x := by
          intro x
          have h1 : HasDerivAt (fun u : ℝ => u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
            simpa using hasDerivAt_pow (k + 1) x
          have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
            have hu : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-x) x := by
              have hp := (hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)
              convert hp using 1
              ring
            convert hu.exp using 1
            ring
          convert (h1.mul h2).neg using 1
          push_cast
          ring
        have hzero : (∫ x : ℝ, (x ^ (k + 2) * Real.exp (-x ^ 2 / 2) -
            ((k + 1 : ℕ) : ℝ) * (x ^ k * Real.exp (-x ^ 2 / 2)))) = 0 :=
          integral_eq_zero_of_hasDerivAt_of_integrable hderiv
            ((integrable_pow_mul_exp_neg_half_sq (k + 2)).sub
              ((integrable_pow_mul_exp_neg_half_sq k).const_mul _))
            (integrable_pow_mul_exp_neg_half_sq (k + 1)).neg
        rw [integral_sub (integrable_pow_mul_exp_neg_half_sq (k + 2))
            ((integrable_pow_mul_exp_neg_half_sq k).const_mul _),
          integral_const_mul, sub_eq_zero] at hzero
        have hfun : ∀ m : ℕ, (∫ x : ℝ, x ^ m * ProbabilityTheory.gaussianPDFReal 0 1 x) =
            (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ m * Real.exp (-x ^ 2 / 2) := by
          intro m
          have heq : (fun x : ℝ => x ^ m * ProbabilityTheory.gaussianPDFReal 0 1 x) =
              (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ m * Real.exp (-x ^ 2 / 2))) := by
            ext x; rw [gaussianPDFReal_zero_one]; ring
          rw [heq, integral_const_mul]
        rw [show k + 1 + 1 = k + 2 by ring]
        rw [hfun (k + 2), hzero, gaussianMoment, Nat.cast_mul, ← ih k (by omega), hfun k]
        ring

theorem integral_pow_gaussianReal (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂(ProbabilityTheory.gaussianReal 0 1)) = (gaussianMoment k : ℝ) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h := integral_pow_mul_gaussianPDFReal k
  simpa only [smul_eq_mul, mul_comm] using h

theorem integral_even_pow_gaussianReal (m : ℕ) :
    (∫ x : ℝ, x ^ (2 * m) ∂(ProbabilityTheory.gaussianReal 0 1)) =
      (Nat.doubleFactorial (2 * m - 1) : ℝ) := by
  rw [integral_pow_gaussianReal, gaussianMoment_even]

theorem integral_odd_pow_gaussianReal (m : ℕ) :
    (∫ x : ℝ, x ^ (2 * m + 1) ∂(ProbabilityTheory.gaussianReal 0 1)) = 0 := by
  rw [integral_pow_gaussianReal, gaussianMoment_odd, Nat.cast_zero]

/-- Explicit upper bound on `∫ t in Ioi R, t^k * exp (-t^2/2)` and
    `∫ t in Iic (-R), |t|^k * exp (-t^2/2)` for `R > 0`. -/
noncomputable def gaussTailMomentBound (R : ℝ) : ℕ → ℝ
  | 0 => Real.exp (-R ^ 2 / 2) / R
  | 1 => Real.exp (-R ^ 2 / 2)
  | k + 2 => R ^ (k + 1) * Real.exp (-R ^ 2 / 2) + ((k + 1 : ℕ) : ℝ) * gaussTailMomentBound R k

theorem gaussTailMomentBound_nonneg {R : ℝ} (hR : 0 < R) (k : ℕ) :
    0 ≤ gaussTailMomentBound R k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · unfold gaussTailMomentBound; positivity
      · unfold gaussTailMomentBound; positivity
      · unfold gaussTailMomentBound
        have hk := ih k (by omega)
        positivity

theorem integral_Ioi_abs_pow_mul_exp_neg_half_sq_le {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (∫ t in Set.Ioi R, |t| ^ k * Real.exp (-t ^ 2 / 2)) ≤ gaussTailMomentBound R k := by
  have heq_abs : ∀ m : ℕ,
      (∫ t in Set.Ioi R, |t| ^ m * Real.exp (-t ^ 2 / 2)) =
        ∫ t in Set.Ioi R, t ^ m * Real.exp (-t ^ 2 / 2) := by
    intro m
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [abs_of_pos (hR.trans (Set.mem_Ioi.mp ht))]
  rw [heq_abs k]
  have hint_Ioi0 : IntegrableOn (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (Set.Ioi R) :=
    ((integrable_pow_mul_exp_neg_half_sq 0).neg.congr (ae_of_all _ fun t => by simp)).integrableOn
      (s := Set.Ioi R)
  have hint_Ioi1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2 / 2)) (Set.Ioi R) := by
    simpa only [pow_one] using
      (integrable_pow_mul_exp_neg_half_sq 1).integrableOn (s := Set.Ioi R)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · simp only [pow_zero, one_mul, gaussTailMomentBound]
        have h1 : (∫ t in Set.Ioi R, Real.exp (-t ^ 2 / 2)) ≤
            ∫ t in Set.Ioi R, (t / R) * Real.exp (-t ^ 2 / 2) := by
          have hint_div : IntegrableOn (fun t : ℝ => (t / R) * Real.exp (-t ^ 2 / 2)) (Set.Ioi R) := by
            have h0 : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2 / 2) / R) (Set.Ioi R) :=
              hint_Ioi1.div_const R
            exact h0.congr_fun (fun t _ => by dsimp only; ring) measurableSet_Ioi
          apply setIntegral_mono_on
            (by simpa only [pow_zero, one_mul] using (integrable_pow_mul_exp_neg_half_sq 0).integrableOn)
            hint_div measurableSet_Ioi
          intro t ht
          have htr : 1 ≤ t / R := (one_le_div hR).mpr (Set.mem_Ioi.mp ht).le
          simpa using mul_le_mul_of_nonneg_right htr (Real.exp_pos _).le
        have hderiv : ∀ t ∈ Set.Ici R, HasDerivAt (fun u : ℝ => -Real.exp (-u ^ 2 / 2))
            (t * Real.exp (-t ^ 2 / 2)) t := by
          intro t _
          have hu : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
            have hp := (hasDerivAt_pow 2 t).neg.div_const (2 : ℝ)
            convert hp using 1
            ring
          convert hu.exp.neg using 1
          ring
        have hbot : Filter.Tendsto (fun u : ℝ => -Real.exp (-u ^ 2 / 2)) Filter.atTop (𝓝 0) :=
          tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := R)
            (fun t ht => hderiv t ht.le) hint_Ioi1 hint_Ioi0
        have hint1 : (∫ t in Set.Ioi R, t * Real.exp (-t ^ 2 / 2)) = Real.exp (-R ^ 2 / 2) := by
          simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi1 hbot
        have hdiv : (∫ t in Set.Ioi R, (t / R) * Real.exp (-t ^ 2 / 2)) =
            Real.exp (-R ^ 2 / 2) / R := by
          have heq : (fun t : ℝ => (t / R) * Real.exp (-t ^ 2 / 2)) =
              (fun t : ℝ => R⁻¹ * (t * Real.exp (-t ^ 2 / 2))) := by
            ext t; ring
          rw [heq, integral_const_mul, hint1, div_eq_inv_mul]
          ring
        exact h1.trans_eq hdiv
      · simp only [zero_add, pow_one, gaussTailMomentBound]
        have hderiv : ∀ t ∈ Set.Ici R, HasDerivAt (fun u : ℝ => -Real.exp (-u ^ 2 / 2))
            (t * Real.exp (-t ^ 2 / 2)) t := by
          intro t _
          have hu : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
            have hp := (hasDerivAt_pow 2 t).neg.div_const (2 : ℝ)
            convert hp using 1
            ring
          convert hu.exp.neg using 1
          ring
        have hbot : Filter.Tendsto (fun u : ℝ => -Real.exp (-u ^ 2 / 2)) Filter.atTop (𝓝 0) :=
          tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := R)
            (fun t ht => hderiv t ht.le) hint_Ioi1 hint_Ioi0
        have hint1 : (∫ t in Set.Ioi R, t * Real.exp (-t ^ 2 / 2)) = Real.exp (-R ^ 2 / 2) := by
          simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi1 hbot
        exact hint1.le
      · simp only [gaussTailMomentBound]
        have hderiv : ∀ t ∈ Set.Ici R,
            HasDerivAt (fun u : ℝ => -(u ^ (k + 1) * Real.exp (-u ^ 2 / 2)))
              (t ^ (k + 2) * Real.exp (-t ^ 2 / 2) -
                ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-t ^ 2 / 2))) t := by
          intro t _
          have h1 : HasDerivAt (fun u : ℝ => u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
            simpa using hasDerivAt_pow (k + 1) t
          have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
            have hu : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
              have hp := (hasDerivAt_pow 2 t).neg.div_const (2 : ℝ)
              convert hp using 1
              ring
            convert hu.exp using 1
            ring
          convert (h1.mul h2).neg using 1
          push_cast; ring
        have hbot : Filter.Tendsto (fun u : ℝ => -(u ^ (k + 1) * Real.exp (-u ^ 2 / 2)))
            Filter.atTop (𝓝 0) :=
          tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := R)
            (fun t ht => hderiv t ht.le)
            ((integrable_pow_mul_exp_neg_half_sq (k + 2)).sub
              ((integrable_pow_mul_exp_neg_half_sq k).const_mul _)).integrableOn
            (integrable_pow_mul_exp_neg_half_sq (k + 1)).neg.integrableOn
        have hint : (∫ t in Set.Ioi R, (t ^ (k + 2) * Real.exp (-t ^ 2 / 2) -
            ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-t ^ 2 / 2)))) =
            R ^ (k + 1) * Real.exp (-R ^ 2 / 2) := by
          simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
            ((integrable_pow_mul_exp_neg_half_sq (k + 2)).sub
              ((integrable_pow_mul_exp_neg_half_sq k).const_mul _)).integrableOn hbot
        rw [integral_sub (integrable_pow_mul_exp_neg_half_sq (k + 2)).integrableOn
            ((integrable_pow_mul_exp_neg_half_sq k).const_mul _).integrableOn,
          integral_const_mul] at hint
        have hstep : (∫ t in Set.Ioi R, t ^ (k + 2) * Real.exp (-t ^ 2 / 2)) =
            R ^ (k + 1) * Real.exp (-R ^ 2 / 2) +
              ((k + 1 : ℕ) : ℝ) * ∫ t in Set.Ioi R, t ^ k * Real.exp (-t ^ 2 / 2) := by
          linarith
        rw [show k + 1 + 1 = k + 2 by ring, hstep]
        have hk := ih k (by omega)
        gcongr

theorem integral_Iic_neg_abs_pow_mul_exp_neg_half_sq_le {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (∫ t in Set.Iic (-R), |t| ^ k * Real.exp (-t ^ 2 / 2)) ≤ gaussTailMomentBound R k := by
  have heq : (∫ t in Set.Iic (-R), |t| ^ k * Real.exp (-t ^ 2 / 2)) =
      ∫ t in Set.Ioi R, |t| ^ k * Real.exp (-t ^ 2 / 2) := by
    have h1 := integral_comp_neg_Iic (c := -R) (f := fun t : ℝ => |t| ^ k * Real.exp (-t ^ 2 / 2))
    simp only [neg_neg, abs_neg, neg_sq] at h1
    exact h1
  rw [heq]
  exact integral_Ioi_abs_pow_mul_exp_neg_half_sq_le hR k

theorem integral_Ioi_abs_pow_mul_gaussianPDFReal_le {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (∫ t in Set.Ioi R, |t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * gaussTailMomentBound R k := by
  have heq : (fun t : ℝ => |t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t) =
      (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (|t| ^ k * Real.exp (-t ^ 2 / 2))) := by
    ext t; rw [gaussianPDFReal_zero_one]; ring
  rw [heq, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_Ioi_abs_pow_mul_exp_neg_half_sq_le hR k) (by positivity)

theorem integral_Iic_neg_abs_pow_mul_gaussianPDFReal_le {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (∫ t in Set.Iic (-R), |t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * gaussTailMomentBound R k := by
  have heq : (fun t : ℝ => |t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t) =
      (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (|t| ^ k * Real.exp (-t ^ 2 / 2))) := by
    ext t; rw [gaussianPDFReal_zero_one]; ring
  rw [heq, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_Iic_neg_abs_pow_mul_exp_neg_half_sq_le hR k) (by positivity)

/-- Polynomial factor `P(R, k)` satisfying `gaussTailMomentBound R k = exp (-R^2 / 2) * P(R, k)`. -/
noncomputable def gaussTailPoly (R : ℝ) : ℕ → ℝ
  | 0 => 1 / R
  | 1 => 1
  | k + 2 => R ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * gaussTailPoly R k

theorem gaussTailMomentBound_eq_exp_mul_poly (R : ℝ) (k : ℕ) :
    gaussTailMomentBound R k = Real.exp (-R ^ 2 / 2) * gaussTailPoly R k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · unfold gaussTailMomentBound gaussTailPoly; ring
      · unfold gaussTailMomentBound gaussTailPoly; ring
      · unfold gaussTailMomentBound gaussTailPoly
        rw [ih k (by omega)]
        ring

/-- Linear-time `O(k)` enclosure returning `(gaussTailPoly R k, gaussTailPoly R (k+1), R^(k+1))`. -/
def gaussTailPolyRec (pWork rCut : Nat) : Nat → SInterval × SInterval × SInterval
  | 0 =>
      let rI := SInterval.ofInt pWork rCut
      (SInterval.div pWork (SInterval.ofInt pWork 1) rI, SInterval.ofInt pWork 1, rI)
  | k + 1 =>
      let (pPrev, pCurr, rPow) := gaussTailPolyRec pWork rCut k
      let pNext := SInterval.add rPow
        (SInterval.mul pWork (SInterval.ofInt pWork ((k + 1 : Nat) : Int)) pPrev)
      (pCurr, pNext, SInterval.mul pWork rPow (SInterval.ofInt pWork rCut))

private theorem mem_gaussTailPolyRec (pWork rCut k : Nat) :
    SInterval.mem pWork (gaussTailPoly (rCut : ℝ) k) (gaussTailPolyRec pWork rCut k).1 ∧
    SInterval.mem pWork (gaussTailPoly (rCut : ℝ) (k + 1)) (gaussTailPolyRec pWork rCut k).2.1 ∧
    SInterval.mem pWork ((rCut : ℝ) ^ (k + 1)) (gaussTailPolyRec pWork rCut k).2.2 := by
  induction k with
  | zero =>
      simp only [gaussTailPolyRec, gaussTailPoly, zero_add, pow_one]
      have h1 : SInterval.mem pWork (1 : ℝ) (SInterval.ofInt pWork 1) := by
        simpa using SInterval.mem_ofInt pWork 1
      have hr : SInterval.mem pWork (rCut : ℝ) (SInterval.ofInt pWork rCut) := by
        simpa using SInterval.mem_ofInt pWork rCut
      exact ⟨SInterval.mem_div h1 hr, h1, hr⟩
  | succ k ih =>
      obtain ⟨ih0, ih1, ihPow⟩ := ih
      unfold gaussTailPolyRec
      dsimp only
      refine ⟨ih1, ?_, ?_⟩
      · unfold gaussTailPoly
        exact SInterval.mem_add ihPow
          (SInterval.mem_mul (by simpa using SInterval.mem_ofInt pWork ((k + 1 : Nat) : Int)) ih0)
      · rw [pow_succ]
        exact SInterval.mem_mul ihPow (by simpa using SInterval.mem_ofInt pWork rCut)

/-- Computable `SInterval` enclosure of `gaussTailMomentBound (rCut : ℝ) k` for `rCut ≥ 1`,
    computing `exp (-rCut^2 / 2)` once in `O(k)` time. -/
def gaussTailMomentInterval (pWork rCut k : Nat) : SInterval :=
  let e := SInterval.exp pWork (SInterval.defaultTerms pWork)
    (SInterval.ofRat pWork (-(rCut : ℚ) ^ 2 / 2))
  SInterval.mul pWork e (gaussTailPolyRec pWork rCut k).1

theorem mem_gaussTailMomentInterval (pWork rCut k : Nat) :
    SInterval.mem pWork (gaussTailMomentBound (rCut : ℝ) k)
      (gaussTailMomentInterval pWork rCut k) := by
  unfold gaussTailMomentInterval
  rw [gaussTailMomentBound_eq_exp_mul_poly]
  have hexp_mem : SInterval.mem pWork (Real.exp (-(rCut : ℝ) ^ 2 / 2))
      (SInterval.exp pWork (SInterval.defaultTerms pWork)
        (SInterval.ofRat pWork (-(rCut : ℚ) ^ 2 / 2))) := by
    refine SInterval.mem_exp (terms := SInterval.defaultTerms pWork) ?_
    have h := SInterval.mem_ofRat pWork (-(rCut : ℚ) ^ 2 / 2)
    push_cast at h
    exact h
  exact SInterval.mem_mul hexp_mem (mem_gaussTailPolyRec pWork rCut k).1

/-- Unnormalized standard normal PDF jet `exp (-x^2 / 2)` on `Carrier [order]`. -/
def gaussianUnnormPDFJet (pWork order : Nat) (x : Carrier [order]) : Carrier [order] :=
  let xSq := Carrier.mul pWork [order] x x
  let arg := Carrier.neg [order] (Carrier.scaleRat pWork [order] (1 / 2) xSq)
  Carrier.exp pWork (SInterval.defaultTerms pWork) [order] arg

theorem soundAt_gaussianUnnormPDFJet {pWork order : Nat} {x : Carrier [order]}
    {q₀ : ℝ × DomPoint []} {g : ℝ × DomPoint [] → ℝ}
    (hx : SoundAt pWork [order] x q₀ g) :
    SoundAt pWork [order] (gaussianUnnormPDFJet pWork order x) q₀
      (fun q => Real.exp (-(g q) ^ 2 / 2)) := by
  unfold gaussianUnnormPDFJet
  have hxSq := Carrier.soundAt_mul hx hx
  have hhalf : SoundAt pWork [order]
      (Carrier.scaleRat pWork [order] (1 / 2) (Carrier.mul pWork [order] x x)) q₀
      (fun q => (1 / 2 : ℝ) * (g q * g q)) := by
    have hs := Carrier.soundAt_scaleRat (q := (1 / 2 : ℚ)) hxSq
    simpa using hs
  have harg := Carrier.soundAt_neg hhalf
  have hexp := Carrier.soundAt_exp (terms := SInterval.defaultTerms pWork) harg
  refine soundAt_congr (Filter.Eventually.of_forall fun q => ?_) hexp
  dsimp only
  congr 1
  ring

/-- Standard normal PDF jet `(√(2π))⁻¹ * exp (-x^2 / 2)` on `Carrier [order]`. -/
def gaussianPDF01Jet (pWork order : Nat) (x : Carrier [order]) : Carrier [order] :=
  let invSqrt2Pi := SInterval.recip pWork (SInterval.sqrt pWork
    (SInterval.mul pWork (SInterval.ofInt pWork 2)
      (SInterval.pi pWork (SInterval.defaultTerms pWork))))
  Carrier.mul pWork [order] (Carrier.ofSInterval [order] invSqrt2Pi)
    (gaussianUnnormPDFJet pWork order x)

theorem soundAt_gaussianPDF01Jet {pWork order : Nat} {x : Carrier [order]}
    {q₀ : ℝ × DomPoint []} {g : ℝ × DomPoint [] → ℝ}
    (hx : SoundAt pWork [order] x q₀ g) :
    SoundAt pWork [order] (gaussianPDF01Jet pWork order x) q₀
      (fun q => ProbabilityTheory.gaussianPDFReal 0 1 (g q)) := by
  unfold gaussianPDF01Jet
  have htwoPi : SInterval.mem pWork (2 * Real.pi)
      (SInterval.mul pWork (SInterval.ofInt pWork 2)
        (SInterval.pi pWork (SInterval.defaultTerms pWork))) :=
    SInterval.mem_mul (by simpa using SInterval.mem_ofInt pWork 2)
      (SInterval.mem_pi pWork (SInterval.defaultTerms pWork))
  have hinv := SInterval.mem_recip (SInterval.mem_sqrt htwoPi)
  have hprod := Carrier.soundAt_mul (Carrier.soundAt_ofSInterval (s := [order]) hinv q₀)
    (soundAt_gaussianUnnormPDFJet hx)
  refine soundAt_congr (Filter.Eventually.of_forall fun q => ?_) hprod
  dsimp only
  rw [gaussianPDFReal_zero_one]

theorem mem_hi_of_nonempty {p : Nat} {y : ℝ} {I : SInterval} {u : Int}
    (hy : SInterval.mem p y I) (hu : I.hi = .finite u) :
    SInterval.mem p (BinaryGrid.value p u) I := by
  refine ⟨hy.1.trans ?_, ?_⟩
  · have h := hy.2
    rw [hu, EBound.toEReal_finite] at h
    exact h
  · rw [hu, EBound.toEReal_finite]

/-- Fast-path moment sum `∑_{k < n, even k} (j0.get k) * gaussianMoment k` for polynomials. -/
def gaussianExactMomentSum (pWork n : Nat) (j0 : Carrier [n]) : SInterval :=
  (List.range n).foldl (fun acc k =>
    if hk : k < n then
      if k % 2 = 0 then
        SInterval.add acc
          (SInterval.mul pWork (j0.get ⟨k, Nat.lt_succ_of_lt hk⟩)
            (SInterval.ofInt pWork (gaussianMoment k)))
      else acc
    else acc) SInterval.zero

private theorem mem_gaussianExactMomentSum {pWork n : Nat} {f : ℝ → ℝ} {j0 : Carrier [n]}
    (hsm : j0.smooth = true)
    (hj0 : SoundAt pWork [n] j0 (0, ()) (fun q => f q.1)) :
    SInterval.mem pWork (∑ k ∈ Finset.range n, taylorCoeff k f 0 * (gaussianMoment k : ℝ))
      (gaussianExactMomentSum pWork n j0) := by
  unfold gaussianExactMomentSum
  suffices ∀ (r : Nat) (_hr : r ≤ n),
      SInterval.mem pWork (∑ k ∈ Finset.range r, taylorCoeff k f 0 * (gaussianMoment k : ℝ))
        ((List.range r).foldl (fun acc k =>
          if hk : k < n then
            if k % 2 = 0 then
              SInterval.add acc
                (SInterval.mul pWork (j0.get ⟨k, Nat.lt_succ_of_lt hk⟩)
                  (SInterval.ofInt pWork (gaussianMoment k)))
            else acc
          else acc) SInterval.zero) by
    exact this n le_rfl
  intro r hr
  induction r with
  | zero => simp [SInterval.mem_zero_iff]
  | succ r ihr =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ]
      have hr_lt : r < n := hr
      simp only [hr_lt, ↓reduceDIte]
      by_cases hev : r % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hck : SInterval.mem pWork (taylorCoeff r f 0)
            (j0.get ⟨r, Nat.lt_succ_of_lt hr_lt⟩) :=
          (hj0.2 hsm).2.2 ⟨r, Nat.lt_succ_of_lt hr_lt⟩
        have hmom : SInterval.mem pWork (gaussianMoment r : ℝ)
            (SInterval.ofInt pWork (gaussianMoment r)) := by
          simpa using SInterval.mem_ofInt pWork (gaussianMoment r : Int)
        exact SInterval.mem_add (ihr (Nat.le_of_succ_le hr)) (SInterval.mem_mul hck hmom)
      · simp only [hev, ↓reduceIte]
        have hodd : r = 2 * (r / 2) + 1 := by omega
        have hzero : (gaussianMoment r : ℝ) = 0 := by
          rw [hodd, gaussianMoment_odd, Nat.cast_zero]
        rw [hzero, mul_zero, add_zero]
        exact ihr (Nat.le_of_succ_le hr)

/-- Unnormalized tail error radius interval
    `2 * exp (-R^2 / 2) * (∑_{k < n} |c_k| * P(R, k) + (|d_n|/n!) * P(R, n))`
    computed in `O(n)` time with a single `exp` evaluation. -/
def gaussianTailUnnormInterval (pWork n rCut : Nat) (j0 : Carrier [n]) (dN : SInterval) :
    SInterval :=
  let rI := SInterval.ofInt pWork rCut
  let p0 := SInterval.div pWork (SInterval.ofInt pWork 1) rI
  let p1 := SInterval.ofInt pWork 1
  let (prefixPoly, pN, _, _) := (List.range n).foldl (fun (acc, prev2, prev1, rPow) k =>
    let acc' :=
      if hk : k < n then
        SInterval.add acc (SInterval.mul pWork (SInterval.abs (j0.get ⟨k, Nat.lt_succ_of_lt hk⟩)) prev2)
      else acc
    let next := SInterval.add rPow
      (SInterval.mul pWork (SInterval.ofInt pWork ((k + 1 : Nat) : Int)) prev2)
    (acc', prev1, next, SInterval.mul pWork rPow rI)) (SInterval.zero, p0, p1, rI)
  let nFac := SInterval.ofInt pWork (n.factorial : Int)
  let remPoly := SInterval.mul pWork (SInterval.div pWork (SInterval.abs dN) nFac) pN
  let e := SInterval.exp pWork (SInterval.defaultTerms pWork)
    (SInterval.ofRat pWork (-(rCut : ℚ) ^ 2 / 2))
  SInterval.mulPow2 1 (SInterval.mul pWork e (SInterval.add prefixPoly remPoly))

private theorem mem_gaussianTailUnnormInterval {pWork n rCut : Nat} {f : ℝ → ℝ}
    {j0 : Carrier [n]} {dN : SInterval} {M : ℝ}
    (hsm : n = 0 ∨ j0.smooth = true)
    (hj0 : SoundAt pWork [n] j0 (0, ()) (fun q => f q.1))
    (hM : SInterval.mem pWork M (SInterval.abs dN)) :
    SInterval.mem pWork
      (2 * ((∑ k ∈ Finset.range n, |taylorCoeff k f 0| * gaussTailMomentBound (rCut : ℝ) k) +
          (M / (n.factorial : ℝ)) * gaussTailMomentBound (rCut : ℝ) n))
      (gaussianTailUnnormInterval pWork n rCut j0 dN) := by
  unfold gaussianTailUnnormInterval
  dsimp only
  set rI := SInterval.ofInt pWork rCut
  set p0 := SInterval.div pWork (SInterval.ofInt pWork 1) rI
  set p1 := SInterval.ofInt pWork 1
  have hr : SInterval.mem pWork (rCut : ℝ) rI := by simpa [rI] using SInterval.mem_ofInt pWork rCut
  have h1 : SInterval.mem pWork (1 : ℝ) p1 := by simpa [p1] using SInterval.mem_ofInt pWork 1
  have hp0 : SInterval.mem pWork (gaussTailPoly (rCut : ℝ) 0) p0 := by
    simpa [gaussTailPoly, p0] using SInterval.mem_div h1 hr
  have hfold : ∀ (r : Nat) (_hr : r ≤ n),
      let st := (List.range r).foldl (fun (acc, prev2, prev1, rPow) k =>
        let acc' :=
          if hk : k < n then
            SInterval.add acc (SInterval.mul pWork (SInterval.abs (j0.get ⟨k, Nat.lt_succ_of_lt hk⟩)) prev2)
          else acc
        let next := SInterval.add rPow
          (SInterval.mul pWork (SInterval.ofInt pWork ((k + 1 : Nat) : Int)) prev2)
        (acc', prev1, next, SInterval.mul pWork rPow rI)) (SInterval.zero, p0, p1, rI)
      SInterval.mem pWork (∑ k ∈ Finset.range r, |taylorCoeff k f 0| * gaussTailPoly (rCut : ℝ) k) st.1 ∧
      SInterval.mem pWork (gaussTailPoly (rCut : ℝ) r) st.2.1 ∧
      SInterval.mem pWork (gaussTailPoly (rCut : ℝ) (r + 1)) st.2.2.1 ∧
      SInterval.mem pWork ((rCut : ℝ) ^ (r + 1)) st.2.2.2 := by
    intro r hr_le
    induction r with
    | zero =>
        simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty,
          zero_add, pow_one]
        exact ⟨by simp [SInterval.mem_zero_iff], hp0, by simpa [gaussTailPoly] using h1, hr⟩
    | succ r ihr =>
        obtain ⟨ihAcc, ihPrev2, ihPrev1, ihPow⟩ := ihr (Nat.le_of_succ_le hr_le)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
        have hr_lt : r < n := hr_le
        dsimp only
        refine ⟨?_, ihPrev1, ?_, ?_⟩
        · simp only [hr_lt, ↓reduceDIte]
          have hsmooth : j0.smooth = true := by
            rcases hsm with rfl | hs
            · omega
            · exact hs
          have hck : SInterval.mem pWork |taylorCoeff r f 0|
              (SInterval.abs (j0.get ⟨r, Nat.lt_succ_of_lt hr_lt⟩)) :=
            SInterval.mem_abs ((hj0.2 hsmooth).2.2 ⟨r, Nat.lt_succ_of_lt hr_lt⟩)
          exact SInterval.mem_add ihAcc (SInterval.mem_mul hck ihPrev2)
        · unfold gaussTailPoly
          exact SInterval.mem_add ihPow
            (SInterval.mem_mul (by simpa using SInterval.mem_ofInt pWork ((r + 1 : Nat) : Int)) ihPrev2)
        · rw [pow_succ]
          exact SInterval.mem_mul ihPow hr
  obtain ⟨hpref, hpN, _, _⟩ := hfold n le_rfl
  have hrem := SInterval.mem_mul
    (SInterval.mem_div hM (by simpa using SInterval.mem_ofInt pWork (n.factorial : Int))) hpN
  have hexp_mem : SInterval.mem pWork (Real.exp (-(rCut : ℝ) ^ 2 / 2))
      (SInterval.exp pWork (SInterval.defaultTerms pWork)
        (SInterval.ofRat pWork (-(rCut : ℚ) ^ 2 / 2))) := by
    refine SInterval.mem_exp (terms := SInterval.defaultTerms pWork) ?_
    have h := SInterval.mem_ofRat pWork (-(rCut : ℚ) ^ 2 / 2)
    push_cast at h
    exact h
  have hmul := SInterval.mem_mulPow2 (1 : Int) (SInterval.mem_mul hexp_mem (SInterval.mem_add hpref hrem))
  have heq : (Real.exp (-(rCut : ℝ) ^ 2 / 2) *
      ((∑ k ∈ Finset.range n, |taylorCoeff k f 0| * gaussTailPoly (rCut : ℝ) k) +
        (M / (n.factorial : ℝ)) * gaussTailPoly (rCut : ℝ) n)) * (2 : ℝ) ^ (1 : Int) =
      2 * ((∑ k ∈ Finset.range n, |taylorCoeff k f 0| * gaussTailMomentBound (rCut : ℝ) k) +
        (M / (n.factorial : ℝ)) * gaussTailMomentBound (rCut : ℝ) n) := by
    rw [zpow_one, mul_comm _ (2 : ℝ)]
    congr 1
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [gaussTailMomentBound_eq_exp_mul_poly]; ring
    · rw [gaussTailMomentBound_eq_exp_mul_poly]; ring
  rwa [heq] at hmul

/-- Tail error radius interval `2 * (√(2π))⁻¹ * (∑_{k < n} |c_k| * G(R, k) + (|d_n|/n!) * G(R, n))`. -/
def gaussianTailBoundInterval (pWork n rCut : Nat) (j0 : Carrier [n]) (dN : SInterval) :
    SInterval :=
  let invSqrt2Pi := SInterval.recip pWork (SInterval.sqrt pWork
    (SInterval.mul pWork (SInterval.ofInt pWork 2)
      (SInterval.pi pWork (SInterval.defaultTerms pWork))))
  SInterval.mul pWork invSqrt2Pi (gaussianTailUnnormInterval pWork n rCut j0 dN)

private theorem mem_gaussianTailBoundInterval {pWork n rCut : Nat} {f : ℝ → ℝ}
    {j0 : Carrier [n]} {dN : SInterval} {M : ℝ}
    (hsm : n = 0 ∨ j0.smooth = true)
    (hj0 : SoundAt pWork [n] j0 (0, ()) (fun q => f q.1))
    (hM : SInterval.mem pWork M (SInterval.abs dN)) :
    SInterval.mem pWork
      (2 * (Real.sqrt (2 * Real.pi))⁻¹ *
        ((∑ k ∈ Finset.range n, |taylorCoeff k f 0| * gaussTailMomentBound (rCut : ℝ) k) +
          (M / (n.factorial : ℝ)) * gaussTailMomentBound (rCut : ℝ) n))
      (gaussianTailBoundInterval pWork n rCut j0 dN) := by
  unfold gaussianTailBoundInterval
  have htwoPi : SInterval.mem pWork (2 * Real.pi)
      (SInterval.mul pWork (SInterval.ofInt pWork 2)
        (SInterval.pi pWork (SInterval.defaultTerms pWork))) :=
    SInterval.mem_mul (by simpa using SInterval.mem_ofInt pWork 2)
      (SInterval.mem_pi pWork (SInterval.defaultTerms pWork))
  have hinv := SInterval.mem_recip (SInterval.mem_sqrt htwoPi)
  have hmul := SInterval.mem_mul hinv (mem_gaussianTailUnnormInterval (rCut := rCut) hsm hj0 hM)
  have heq : (Real.sqrt (2 * Real.pi))⁻¹ *
      (2 * ((∑ k ∈ Finset.range n, |taylorCoeff k f 0| * gaussTailMomentBound (rCut : ℝ) k) +
        (M / (n.factorial : ℝ)) * gaussTailMomentBound (rCut : ℝ) n)) =
      2 * (Real.sqrt (2 * Real.pi))⁻¹ *
        ((∑ k ∈ Finset.range n, |taylorCoeff k f 0| * gaussTailMomentBound (rCut : ℝ) k) +
          (M / (n.factorial : ℝ)) * gaussTailMomentBound (rCut : ℝ) n) := by ring
  rwa [heq] at hmul

private theorem isBounded_abs_of_mem {p : Nat} {y : ℝ} {I : SInterval}
    (hy : SInterval.mem p y I) (hbd : I.isBounded = true) :
    (SInterval.abs I).isBounded = true := by
  have hne : I.isEmpty = false := by
    cases h' : I.isEmpty
    · rfl
    · exact False.elim (SInterval.not_mem_of_isEmpty h' hy)
  rcases I with ⟨lo, hi⟩
  cases lo <;> cases hi <;> simp [SInterval.isBounded] at hbd
  unfold SInterval.abs
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp [SInterval.isBounded, SInterval.neg, EBound.neg, EBound.max]

/-- Verified `N(0, 1)` expectation enclosure with explicit parameters, combining the exact
    Gaussian-moment fast path (when `dN.isExactZero`) with central Taylor quadrature + explicit
    tail moment bounds on `(-∞, -R]` and `[R, +∞)`. -/
def gaussianIntegralWith (p n order depth rCut : Nat) (j0 : Carrier [n]) (dN : SInterval)
    (fMid : Int → Int → Carrier [order]) (fCell : Int → Int → Carrier [order + 1]) : SInterval :=
  let pWork := p + 32
  if dN.isExactZero && (n == 0 || j0.smooth) then
    SInterval.coarsen 32 (gaussianExactMomentSum pWork n j0)
  else if !(n == 0 || j0.smooth) || !dN.isBounded || rCut == 0 then
    SInterval.realLine
  else
    let s := BinaryGrid.scale pWork
    let cells := uniformPartition depth (-(rCut : Int) * s) ((rCut : Int) * s)
    let jMid := fun a b => Carrier.mul pWork [order] (fMid a b)
      (gaussianUnnormPDFJet pWork order
        (Carrier.varBox pWork order (SInterval.mulPow2 (-1) (SInterval.point (a + b)))))
    let jCell := fun a b => Carrier.mul pWork [order + 1] (fCell a b)
      (gaussianUnnormPDFJet pWork (order + 1)
        (Carrier.varBox pWork (order + 1) ⟨.finite a, .finite b⟩))
    let centralUnnorm := sumTaylorCells pWork order jMid jCell cells
    let tailRad := gaussianTailUnnormInterval pWork n rCut j0 dN
    let tailSym := SInterval.union tailRad tailRad.neg
    let invSqrt2Pi := SInterval.recip pWork (SInterval.sqrt pWork
      (SInterval.mul pWork (SInterval.ofInt pWork 2)
        (SInterval.pi pWork (SInterval.defaultTerms pWork))))
    SInterval.coarsen 32 (SInterval.mul pWork invSqrt2Pi (SInterval.add centralUnnorm tailSym))

theorem mem_gaussianIntegralWith {p n order depth rCut : Nat} {f : ℝ → ℝ}
    {j0 : Carrier [n]} {dN : SInterval}
    {fMid : Int → Int → Carrier [order]} {fCell : Int → Int → Carrier [order + 1]}
    (hcd : ContDiff ℝ n f)
    (hj0 : SoundAt (p + 32) [n] j0 (0, ()) (fun q => f q.1))
    (hdN : ∀ x : ℝ, SInterval.mem (p + 32) (iteratedDeriv n f x) dN)
    (hmid : ∀ c ∈ uniformPartition depth
        (-(rCut : Int) * BinaryGrid.scale (p + 32)) ((rCut : Int) * BinaryGrid.scale (p + 32)),
      SoundAt (p + 32) [order] (fMid c.1 c.2)
        ((BinaryGrid.value (p + 32) c.1 + BinaryGrid.value (p + 32) c.2) / 2, ()) (fun q => f q.1))
    (hcell : ∀ c ∈ uniformPartition depth
        (-(rCut : Int) * BinaryGrid.scale (p + 32)) ((rCut : Int) * BinaryGrid.scale (p + 32)),
      ∀ x ∈ Set.Icc (BinaryGrid.value (p + 32) c.1) (BinaryGrid.value (p + 32) c.2),
        SoundAt (p + 32) [order + 1] (fCell c.1 c.2) (x, ()) (fun q => f q.1)) :
    SInterval.mem p (∫ x : ℝ, f x ∂(ProbabilityTheory.gaussianReal 0 1))
      (gaussianIntegralWith p n order depth rCut j0 dN fMid fCell) := by
  set pWork := p + 32
  unfold gaussianIntegralWith
  dsimp only
  by_cases hfast : (dN.isExactZero && (n == 0 || j0.smooth)) = true
  · simp only [hfast, ↓reduceIte]
    obtain ⟨hz_exact, hsm_b⟩ : dN.isExactZero = true ∧ (n == 0 || j0.smooth) = true := by
      simpa [Bool.and_eq_true] using hfast
    apply SInterval.mem_coarsen
    have hz : ∀ t : ℝ, iteratedDeriv n f t = 0 := fun t =>
      SInterval.eq_zero_of_isExactZero hz_exact (hdN t)
    have hpoly : ∀ x : ℝ, f x = ∑ k ∈ Finset.range n, taylorCoeff k f 0 * x ^ k :=
      eq_taylorPoly_of_iteratedDeriv_eq_zero hcd hz
    have hint_f : Integrable (fun x : ℝ => f x * ProbabilityTheory.gaussianPDFReal 0 1 x) volume :=
      integrable_mul_gaussianPDFReal_of_iteratedDeriv_bound hcd fun t => by
        rw [hz t, abs_zero]
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    have heq_f : (∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x • f x) =
        ∑ k ∈ Finset.range n, taylorCoeff k f 0 * (gaussianMoment k : ℝ) := by
      have hint_term : ∀ k : ℕ, Integrable
          (fun x : ℝ => taylorCoeff k f 0 * (x ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x))
          volume := fun k => (integrable_pow_mul_gaussianPDFReal k).const_mul _
      have hint_prefix : ∀ r : ℕ, Integrable (fun x : ℝ =>
          ∑ k ∈ Finset.range r,
            taylorCoeff k f 0 * (x ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x)) volume := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
            have hfn : (fun x : ℝ => ∑ k ∈ Finset.range (r + 1),
                taylorCoeff k f 0 * (x ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x)) =
                (fun x : ℝ => (∑ k ∈ Finset.range r,
                  taylorCoeff k f 0 * (x ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x)) +
                  taylorCoeff r f 0 * (x ^ r * ProbabilityTheory.gaussianPDFReal 0 1 x)) := by
              ext x; exact Finset.sum_range_succ _ r
            rw [hfn]
            exact ihr.add (hint_term r)
      have hsum_int : ∀ r : ℕ, (∫ x : ℝ, ∑ k ∈ Finset.range r,
          taylorCoeff k f 0 * (x ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x)) =
          ∑ k ∈ Finset.range r, taylorCoeff k f 0 * (gaussianMoment k : ℝ) := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
            have hfn : (fun x : ℝ => ∑ k ∈ Finset.range (r + 1),
                taylorCoeff k f 0 * (x ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x)) =
                (fun x : ℝ => (∑ k ∈ Finset.range r,
                  taylorCoeff k f 0 * (x ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x)) +
                  taylorCoeff r f 0 * (x ^ r * ProbabilityTheory.gaussianPDFReal 0 1 x)) := by
              ext x; exact Finset.sum_range_succ _ r
            rw [hfn, integral_add (hint_prefix r) (hint_term r), ihr, integral_const_mul,
              integral_pow_mul_gaussianPDFReal, Finset.sum_range_succ]
      have hfn_eq : (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x • f x) =
          (fun x : ℝ => ∑ k ∈ Finset.range n,
            taylorCoeff k f 0 * (x ^ k * ProbabilityTheory.gaussianPDFReal 0 1 x)) := by
        ext x
        rw [smul_eq_mul, hpoly x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfn_eq, hsum_int n]
    rw [heq_f]
    cases n with
    | zero =>
        simp [gaussianExactMomentSum, SInterval.mem_zero_iff]
    | succ m =>
        have hsm : j0.smooth = true := by simpa using hsm_b
        exact mem_gaussianExactMomentSum hsm hj0
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
    by_cases hbad : (!(n == 0 || j0.smooth) || !dN.isBounded || rCut == 0) = true
    · simp only [hbad, ↓reduceIte]
      exact SInterval.mem_realLine p _
    simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    have hsm_b : (n == 0 || j0.smooth) = true := by
      cases hn0 : (n == 0 || j0.smooth) <;> simp_all
    have hsm : n = 0 ∨ j0.smooth = true := by
      rcases Bool.or_eq_true_iff.mp hsm_b with h1 | h2
      · left; exact Nat.beq_eq.mp h1
      · right; exact h2
    have hbd : dN.isBounded = true := by
      cases hdb : dN.isBounded <;> simp_all
    have hrPos : 0 < rCut := by
      by_contra h0
      have : rCut = 0 := by omega
      simp [this] at hbad
    have hrPosR : (0 : ℝ) < (rCut : ℝ) := by exact_mod_cast hrPos
    have hM_mem0 : SInterval.mem pWork |iteratedDeriv n f 0| (SInterval.abs dN) :=
      SInterval.mem_abs (hdN 0)
    have hM_bd : (SInterval.abs dN).isBounded = true := isBounded_abs_of_mem (hdN 0) hbd
    rcases h_abs : SInterval.abs dN with ⟨alo, ahi⟩
    cases ahi with
    | posInf => simp [SInterval.isBounded, h_abs] at hM_bd
    | negInf =>
        have hle := hM_mem0.2
        rw [h_abs] at hle
        simp at hle
    | finite m =>
        set M : ℝ := BinaryGrid.value pWork m
        have hM_mem : SInterval.mem pWork M (SInterval.abs dN) :=
          mem_hi_of_nonempty hM_mem0 (by simp [h_abs])
        have hM : ∀ t : ℝ, |iteratedDeriv n f t| ≤ M := by
          intro t
          have ht := (SInterval.mem_abs (hdN t)).2
          rw [h_abs, EBound.toEReal_finite, EReal.coe_le_coe_iff] at ht
          exact ht
        have hint : Integrable (fun x : ℝ => f x * ProbabilityTheory.gaussianPDFReal 0 1 x) volume :=
          integrable_mul_gaussianPDFReal_of_iteratedDeriv_bound hcd hM
        have hsplit : (∫ x : ℝ, f x ∂(ProbabilityTheory.gaussianReal 0 1)) =
            (Real.sqrt (2 * Real.pi))⁻¹ *
              ((∫ t in (-(rCut : ℝ))..(rCut : ℝ), f t * Real.exp (-t ^ 2 / 2)) +
                ((∫ t in Set.Iic (-(rCut : ℝ)), f t * Real.exp (-t ^ 2 / 2)) +
                  (∫ t in Set.Ioi (rCut : ℝ), f t * Real.exp (-t ^ 2 / 2)))) := by
          have hint_unnorm : Integrable (fun x : ℝ => f x * Real.exp (-x ^ 2 / 2)) volume := by
            have h := hint.const_mul (Real.sqrt (2 * Real.pi))
            refine h.congr (ae_of_all _ fun x => ?_)
            dsimp only
            rw [gaussianPDFReal_zero_one]
            have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            calc Real.sqrt (2 * Real.pi) * (f x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)))
                = (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) * (f x * Real.exp (-x ^ 2 / 2)) := by
                  ring
              _ = f x * Real.exp (-x ^ 2 / 2) := by rw [mul_inv_cancel₀ hsq, one_mul]
          rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
          have heq_comm : (∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x • f x) =
              (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, f x * Real.exp (-x ^ 2 / 2) := by
            rw [← integral_const_mul]
            congr 1; ext x; rw [smul_eq_mul, gaussianPDFReal_zero_one]; ring
          rw [heq_comm]
          congr 1
          rw [← intervalIntegral.integral_Iic_add_Ioi hint_unnorm.integrableOn
            hint_unnorm.integrableOn (b := (rCut : ℝ))]
          have hIic : (∫ t in Set.Iic (rCut : ℝ), f t * Real.exp (-t ^ 2 / 2)) =
              (∫ t in Set.Iic (-(rCut : ℝ)), f t * Real.exp (-t ^ 2 / 2)) +
                (∫ t in Set.Ioc (-(rCut : ℝ)) (rCut : ℝ), f t * Real.exp (-t ^ 2 / 2)) := by
            have hu : Set.Iic (-(rCut : ℝ)) ∪ Set.Ioc (-(rCut : ℝ)) (rCut : ℝ) = Set.Iic (rCut : ℝ) :=
              Set.Iic_union_Ioc_eq_Iic (by linarith : -(rCut : ℝ) ≤ (rCut : ℝ))
            rw [← hu]
            exact setIntegral_union
              (Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [Set.mem_Iic.mp ht1, ht2.1])
              measurableSet_Ioc hint_unnorm.integrableOn hint_unnorm.integrableOn
          rw [hIic, intervalIntegral.integral_of_le (by linarith : -(rCut : ℝ) ≤ (rCut : ℝ))]
          ring
        rw [hsplit]
        apply SInterval.mem_coarsen
        have hinvSqrt2Pi : SInterval.mem pWork (Real.sqrt (2 * Real.pi))⁻¹
            (SInterval.recip pWork (SInterval.sqrt pWork
              (SInterval.mul pWork (SInterval.ofInt pWork 2)
                (SInterval.pi pWork (SInterval.defaultTerms pWork))))) :=
          SInterval.mem_recip (SInterval.mem_sqrt
            (SInterval.mem_mul (by simpa using SInterval.mem_ofInt pWork 2)
              (SInterval.mem_pi pWork (SInterval.defaultTerms pWork))))
        apply SInterval.mem_mul hinvSqrt2Pi
        apply SInterval.mem_add
        · set s := BinaryGrid.scale pWork
          have hspos : 0 < s := BinaryGrid.scale_pos pWork
          have hle : -(rCut : Int) * s ≤ (rCut : Int) * s := by nlinarith
          have hpart := isValidPartition_uniformPartition depth hle
          have hvalR : BinaryGrid.value pWork ((rCut : Int) * s) = (rCut : ℝ) := by
            simp only [BinaryGrid.value, s]
            push_cast
            rw [mul_div_assoc, div_self (by exact_mod_cast hspos.ne'), mul_one]
          have hvalNegR : BinaryGrid.value pWork (-(rCut : Int) * s) = -(rCut : ℝ) := by
            simp only [BinaryGrid.value, s]
            push_cast
            rw [mul_div_assoc, div_self (by exact_mod_cast hspos.ne'), mul_one]
          rw [← hvalNegR, ← hvalR]
          refine mem_sumTaylorCells hpart ?_ ?_ ?_
          · intro c hc
            have hmid_mem : SInterval.mem pWork
                ((BinaryGrid.value pWork c.1 + BinaryGrid.value pWork c.2) / 2)
                (SInterval.mulPow2 (-1) (SInterval.point (c.1 + c.2))) := by
              have hm := SInterval.mem_mulPow2 (p := pWork) (-1 : Int)
                (x := BinaryGrid.value pWork (c.1 + c.2))
                (I := SInterval.point (c.1 + c.2))
                (by rw [SInterval.mem_point_iff])
              have heq : BinaryGrid.value pWork (c.1 + c.2) * (2 : ℝ) ^ (-1 : Int) =
                  (BinaryGrid.value pWork c.1 + BinaryGrid.value pWork c.2) / 2 := by
                rw [BinaryGrid.value_add, show (2 : ℝ) ^ (-1 : Int) = 2⁻¹ by norm_num]; ring
              rwa [heq] at hm
            exact Carrier.soundAt_mul (hmid c hc)
              (soundAt_gaussianUnnormPDFJet (Carrier.soundAt_varBox order hmid_mem))
          · intro c hc t ht
            have hmem : SInterval.mem pWork t ⟨.finite c.1, .finite c.2⟩ :=
              ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.1,
               by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.2⟩
            exact Carrier.soundAt_mul (hcell c hc t ht)
              (soundAt_gaussianUnnormPDFJet (Carrier.soundAt_varBox (order + 1) hmem))
          · intro c hc
            obtain ⟨_, hc12, _⟩ := mem_uniformPartition_bounds depth hle c hc
            have hcc_f : ContinuousOn f
                (Set.uIcc (BinaryGrid.value pWork c.1) (BinaryGrid.value pWork c.2)) :=
              hcd.continuous.continuousOn
            have hcc : ContinuousOn (fun t : ℝ => f t * Real.exp (-t ^ 2 / 2))
                (Set.uIcc (BinaryGrid.value pWork c.1) (BinaryGrid.value pWork c.2)) :=
              hcc_f.mul (by fun_prop : Continuous (fun t : ℝ => Real.exp (-t ^ 2 / 2))).continuousOn
            exact hcc.intervalIntegrable (μ := volume)
        · refine mem_sym_of_abs_le (mem_gaussianTailUnnormInterval hsm hj0 hM_mem) ?_
          have htail_one : ∀ (S : Set ℝ), MeasurableSet S →
              (∀ k : ℕ, (∫ t in S, |t| ^ k * Real.exp (-t ^ 2 / 2)) ≤
                gaussTailMomentBound (rCut : ℝ) k) →
              |∫ t in S, f t * Real.exp (-t ^ 2 / 2)| ≤
                (∑ k ∈ Finset.range n, |taylorCoeff k f 0| * gaussTailMomentBound (rCut : ℝ) k) +
                  (M / (n.factorial : ℝ)) * gaussTailMomentBound (rCut : ℝ) n := by
            intro S hSm hmomS
            have hsq_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
            have hpdf_eq : ∀ (g : ℝ → ℝ),
                (fun t : ℝ => g t * Real.exp (-t ^ 2 / 2)) =
                  (fun t : ℝ => Real.sqrt (2 * Real.pi) * (g t * ProbabilityTheory.gaussianPDFReal 0 1 t)) := by
              intro g; ext t; rw [gaussianPDFReal_zero_one]
              field_simp [hsq_pos.ne']
            have htail_pdf : ∀ k : ℕ, (∫ t in S, |t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t) ≤
                (Real.sqrt (2 * Real.pi))⁻¹ * gaussTailMomentBound (rCut : ℝ) k := by
              intro k
              have h1 : (fun t : ℝ => |t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t) =
                  (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (|t| ^ k * Real.exp (-t ^ 2 / 2))) := by
                ext t; rw [gaussianPDFReal_zero_one]; ring
              rw [h1, integral_const_mul]
              exact mul_le_mul_of_nonneg_left (hmomS k) (by positivity)
            let G : ℝ → ℝ := fun t =>
              ((∑ k ∈ Finset.range n, |taylorCoeff k f 0| * |t| ^ k) +
                (M / (n.factorial : ℝ)) * |t| ^ n) * ProbabilityTheory.gaussianPDFReal 0 1 t
            have hint_G : IntegrableOn G S := by
              let C : ℕ → ℝ := fun k => if k < n then |taylorCoeff k f 0| else M / (n.factorial : ℝ)
              have hC : Integrable (fun t : ℝ =>
                  (∑ k ∈ Finset.range (n + 1), C k * |t| ^ k) *
                    ProbabilityTheory.gaussianPDFReal 0 1 t) volume := by
                have heq : (fun t : ℝ => (∑ k ∈ Finset.range (n + 1), C k * |t| ^ k) *
                    ProbabilityTheory.gaussianPDFReal 0 1 t) =
                    (fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
                      C k * (|t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t)) := by
                  ext t; rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ => by ring
                rw [heq]
                have hf_sum : ∀ m : ℕ, Integrable (fun t : ℝ =>
                    ∑ k ∈ Finset.range m, C k * (|t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t))
                    volume := by
                  intro m
                  induction m with
                  | zero => simp
                  | succ m ihm =>
                      have hfn : (fun t : ℝ => ∑ k ∈ Finset.range (m + 1),
                          C k * (|t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t)) =
                          (fun t : ℝ => (∑ k ∈ Finset.range m,
                            C k * (|t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t)) +
                            C m * (|t| ^ m * ProbabilityTheory.gaussianPDFReal 0 1 t)) := by
                        ext t; exact Finset.sum_range_succ _ m
                      rw [hfn]
                      exact ihm.add ((integrable_abs_pow_mul_gaussianPDFReal m).const_mul _)
                exact hf_sum (n + 1)
              refine hC.integrableOn.congr_fun (fun t _ => ?_) hSm
              dsimp only [G]
              rw [Finset.sum_range_succ]
              have hlt : ∑ k ∈ Finset.range n, C k * |t| ^ k =
                  ∑ k ∈ Finset.range n, |taylorCoeff k f 0| * |t| ^ k := by
                refine Finset.sum_congr rfl fun k hk => ?_
                simp [C, Finset.mem_range.mp hk]
              have hn : C n * |t| ^ n = (M / (n.factorial : ℝ)) * |t| ^ n := by simp [C]
              rw [hlt, hn]
            have hle_int : |∫ t in S, f t * ProbabilityTheory.gaussianPDFReal 0 1 t| ≤
                ∫ t in S, G t := by
              rw [← Real.norm_eq_abs]
              refine (norm_integral_le_integral_norm _).trans ?_
              apply setIntegral_mono_on hint.integrableOn.norm hint_G hSm
              intro t _
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)]
              exact mul_le_mul_of_nonneg_right
                (abs_le_taylor_bound_of_iteratedDeriv_bound hcd hM t)
                (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)
            have hG_eq : (∫ t in S, G t) =
                (∑ k ∈ Finset.range n, |taylorCoeff k f 0| *
                  (∫ t in S, |t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t)) +
                (M / (n.factorial : ℝ)) *
                  (∫ t in S, |t| ^ n * ProbabilityTheory.gaussianPDFReal 0 1 t) := by
              have hG_fn : G = fun t =>
                  (∑ k ∈ Finset.range n,
                    |taylorCoeff k f 0| * (|t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t)) +
                  (M / (n.factorial : ℝ)) * (|t| ^ n * ProbabilityTheory.gaussianPDFReal 0 1 t) := by
                ext t; dsimp [G]; rw [add_mul, Finset.sum_mul]
                congr 1
                · refine Finset.sum_congr rfl fun k _ => by ring
                · ring
              have hint_p : ∀ r : ℕ, IntegrableOn (fun t : ℝ =>
                  ∑ k ∈ Finset.range r,
                    |taylorCoeff k f 0| * (|t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t)) S := by
                intro r
                induction r with
                | zero => simp
                | succ r ihr =>
                    have hfn : (fun t : ℝ => ∑ k ∈ Finset.range (r + 1),
                        |taylorCoeff k f 0| * (|t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t)) =
                        (fun t : ℝ => (∑ k ∈ Finset.range r,
                          |taylorCoeff k f 0| * (|t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t)) +
                          |taylorCoeff r f 0| * (|t| ^ r * ProbabilityTheory.gaussianPDFReal 0 1 t)) := by
                      ext t; exact Finset.sum_range_succ _ r
                    rw [hfn]
                    exact ihr.add ((integrable_abs_pow_mul_gaussianPDFReal r).const_mul _).integrableOn
              have hsum_int : ∀ r : ℕ, (∫ t in S, ∑ k ∈ Finset.range r,
                  |taylorCoeff k f 0| * (|t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t)) =
                  ∑ k ∈ Finset.range r, |taylorCoeff k f 0| *
                    (∫ t in S, |t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t) := by
                intro r
                induction r with
                | zero => simp
                | succ r ihr =>
                    have hfn : (fun t : ℝ => ∑ k ∈ Finset.range (r + 1),
                        |taylorCoeff k f 0| * (|t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t)) =
                        (fun t : ℝ => (∑ k ∈ Finset.range r,
                          |taylorCoeff k f 0| * (|t| ^ k * ProbabilityTheory.gaussianPDFReal 0 1 t)) +
                          |taylorCoeff r f 0| * (|t| ^ r * ProbabilityTheory.gaussianPDFReal 0 1 t)) := by
                      ext t; exact Finset.sum_range_succ _ r
                    rw [hfn, integral_add (hint_p r)
                      ((integrable_abs_pow_mul_gaussianPDFReal r).const_mul _).integrableOn,
                      ihr, integral_const_mul, Finset.sum_range_succ]
              rw [hG_fn, integral_add (hint_p n)
                ((integrable_abs_pow_mul_gaussianPDFReal n).const_mul _).integrableOn,
                hsum_int n, integral_const_mul]
            have hpdf_bound : |∫ t in S, f t * ProbabilityTheory.gaussianPDFReal 0 1 t| ≤
                (Real.sqrt (2 * Real.pi))⁻¹ *
                  ((∑ k ∈ Finset.range n, |taylorCoeff k f 0| * gaussTailMomentBound (rCut : ℝ) k) +
                    (M / (n.factorial : ℝ)) * gaussTailMomentBound (rCut : ℝ) n) := by
              refine hle_int.trans ?_
              rw [hG_eq, mul_add, Finset.mul_sum]
              refine add_le_add ?_ ?_
              · refine Finset.sum_le_sum fun k _ => ?_
                have hk := mul_le_mul_of_nonneg_left (htail_pdf k) (abs_nonneg (taylorCoeff k f 0))
                linarith
              · have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0)
                have hfac_nn : 0 ≤ M / (n.factorial : ℝ) := by positivity
                have hn := mul_le_mul_of_nonneg_left (htail_pdf n) hfac_nn
                linarith
            rw [hpdf_eq f, integral_const_mul, abs_mul, abs_of_pos hsq_pos]
            calc Real.sqrt (2 * Real.pi) * |∫ t in S, f t * ProbabilityTheory.gaussianPDFReal 0 1 t|
                ≤ Real.sqrt (2 * Real.pi) * ((Real.sqrt (2 * Real.pi))⁻¹ *
                    ((∑ k ∈ Finset.range n, |taylorCoeff k f 0| * gaussTailMomentBound (rCut : ℝ) k) +
                      (M / (n.factorial : ℝ)) * gaussTailMomentBound (rCut : ℝ) n)) :=
                  mul_le_mul_of_nonneg_left hpdf_bound hsq_pos.le
              _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]
          have hL := htail_one (Set.Iic (-(rCut : ℝ))) measurableSet_Iic
            fun k => integral_Iic_neg_abs_pow_mul_exp_neg_half_sq_le hrPosR k
          have hR := htail_one (Set.Ioi (rCut : ℝ)) measurableSet_Ioi
            fun k => integral_Ioi_abs_pow_mul_exp_neg_half_sq_le hrPosR k
          refine (abs_add_le _ _).trans ?_
          linarith

/-- Ergonomic `N(0, 1)` expectation operator taking a generic `Carrier` evaluator `eval`.
    Automatically extracts `j0` at `0`, global `dN := extractDeriv n (eval n (varBox ℝ))`
    (certifying `ContDiff ℝ n f` and `Integrable`), and midpoint/cell Taylor quadrature jets. -/
def gaussianIntegral (p n : Nat) (eval : (d : Nat) → Carrier [d] → Carrier [d]) : SInterval :=
  let pWork := p + 32
  let order := if p ≤ 24 then 10 else 14
  let depth := if p ≤ 24 then 5 else 6
  let rCut := if p ≤ 24 then 6 else 9
  let jGlobal := eval n (Carrier.varBox pWork n SInterval.realLine)
  if !jGlobal.smooth then SInterval.realLine
  else
    let j0 := eval n (Carrier.varBox pWork n SInterval.zero)
    let dN := Carrier.extractDeriv pWork n jGlobal
    let fMid := fun a b => eval order
      (Carrier.varBox pWork order (SInterval.mulPow2 (-1) (SInterval.point (a + b))))
    let fCell := fun a b => eval (order + 1)
      (Carrier.varBox pWork (order + 1) ⟨.finite a, .finite b⟩)
    gaussianIntegralWith p n order depth rCut j0 dN fMid fCell

theorem mem_gaussianIntegral {p n : Nat} {f : ℝ → ℝ}
    {eval : (d : Nat) → Carrier [d] → Carrier [d]}
    (heval : ∀ d (I : SInterval) (x : ℝ), SInterval.mem (p + 32) x I →
      SoundAt (p + 32) [d] (eval d (Carrier.varBox (p + 32) d I)) (x, ()) (fun q => f q.1)) :
    SInterval.mem p (∫ x : ℝ, f x ∂(ProbabilityTheory.gaussianReal 0 1))
      (gaussianIntegral p n eval) := by
  unfold gaussianIntegral
  dsimp only
  set pWork := p + 32
  by_cases hsm : (eval n (Carrier.varBox pWork n SInterval.realLine)).smooth = true
  · simp only [hsm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcd_at : ∀ x : ℝ, ContDiffAt ℝ n f x := by
      intro x
      exact ((heval n SInterval.realLine x (SInterval.mem_realLine pWork x)).2 hsm).2.1.self_of_nhds
    have hcd : ContDiff ℝ n f := contDiff_iff_contDiffAt.mpr hcd_at
    have hj0 := heval n SInterval.zero 0 (by simp [SInterval.mem_zero_iff])
    have hdN : ∀ x : ℝ, SInterval.mem pWork (iteratedDeriv n f x)
        (Carrier.extractDeriv pWork n (eval n (Carrier.varBox pWork n SInterval.realLine))) := by
      intro x
      exact Carrier.soundAt_extractDeriv
        (heval n SInterval.realLine x (SInterval.mem_realLine pWork x))
    refine mem_gaussianIntegralWith hcd hj0 hdN ?_ ?_
    · intro c _
      have hmid_mem : SInterval.mem pWork
          ((BinaryGrid.value pWork c.1 + BinaryGrid.value pWork c.2) / 2)
          (SInterval.mulPow2 (-1) (SInterval.point (c.1 + c.2))) := by
        have hm := SInterval.mem_mulPow2 (p := pWork) (-1 : Int)
          (x := BinaryGrid.value pWork (c.1 + c.2))
          (I := SInterval.point (c.1 + c.2))
          (by rw [SInterval.mem_point_iff])
        have heq : BinaryGrid.value pWork (c.1 + c.2) * (2 : ℝ) ^ (-1 : Int) =
            (BinaryGrid.value pWork c.1 + BinaryGrid.value pWork c.2) / 2 := by
          rw [BinaryGrid.value_add, show (2 : ℝ) ^ (-1 : Int) = 2⁻¹ by norm_num]; ring
        rwa [heq] at hm
      exact heval _ _ _ hmid_mem
    · intro c _ t ht
      have hmem : SInterval.mem pWork t ⟨.finite c.1, .finite c.2⟩ :=
        ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.1,
         by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.2⟩
      exact heval _ _ _ hmem
  · simp only [hsm, Bool.not_false, ↓reduceIte]
    exact SInterval.mem_realLine p _

theorem integrable_of_gaussianIntegral {p n : Nat} {f : ℝ → ℝ}
    {eval : (d : Nat) → Carrier [d] → Carrier [d]}
    (heval : ∀ d (I : SInterval) (x : ℝ), SInterval.mem (p + 32) x I →
      SoundAt (p + 32) [d] (eval d (Carrier.varBox (p + 32) d I)) (x, ()) (fun q => f q.1))
    (hsm : (eval n (Carrier.varBox (p + 32) n SInterval.realLine)).smooth = true)
    (hbd : (Carrier.extractDeriv (p + 32) n
      (eval n (Carrier.varBox (p + 32) n SInterval.realLine))).isBounded = true) :
    Integrable (fun x : ℝ => f x * ProbabilityTheory.gaussianPDFReal 0 1 x) volume := by
  set pWork := p + 32
  let jGlobal := eval n (Carrier.varBox pWork n SInterval.realLine)
  let dN := Carrier.extractDeriv pWork n jGlobal
  have hcd : ContDiff ℝ n f := contDiff_iff_contDiffAt.mpr fun x =>
    ((heval n SInterval.realLine x (SInterval.mem_realLine pWork x)).2 hsm).2.1.self_of_nhds
  have hdN : ∀ x : ℝ, SInterval.mem pWork (iteratedDeriv n f x) dN := fun x =>
    Carrier.soundAt_extractDeriv (heval n SInterval.realLine x (SInterval.mem_realLine pWork x))
  have hM_mem0 : SInterval.mem pWork |iteratedDeriv n f 0| (SInterval.abs dN) :=
    SInterval.mem_abs (hdN 0)
  have hM_bd : (SInterval.abs dN).isBounded = true := isBounded_abs_of_mem (hdN 0) hbd
  rcases h_abs : SInterval.abs dN with ⟨alo, ahi⟩
  cases ahi with
  | posInf => simp [SInterval.isBounded, h_abs] at hM_bd
  | negInf =>
      have hle := hM_mem0.2
      rw [h_abs] at hle
      simp at hle
  | finite m =>
      refine integrable_mul_gaussianPDFReal_of_iteratedDeriv_bound (M := BinaryGrid.value pWork m)
        hcd fun t => ?_
      have ht := (SInterval.mem_abs (hdN t)).2
      rw [h_abs, EBound.toEReal_finite, EReal.coe_le_coe_iff] at ht
      exact ht


end Smooth.Probability
