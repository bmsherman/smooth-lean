module

public import Smooth.Probability.Gamma
public import Smooth.Probability.Gaussian

@[expose] public section

/-!
# Verified Gamma Expectations (`Smooth.Probability.GammaExpectation`)

Verified expectations under `Gamma(α, 1)` on `(0, ∞)` with simultaneous `IntegrableOn` proof.
-/

namespace Smooth.Probability

open Smooth
open Smooth.Integral
open FloatLib.Numerics.Interval
open MeasureTheory
open scoped Nat Topology

/-! ### 2C. Gamma Expectation (`gammaExpectation`) on `(0, ∞)` with Simultaneous `IntegrableOn` -/

theorem integrableOn_gamma_of_polyGrowth {α C : ℝ} {m : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ x ∈ Set.Ioi (0 : ℝ), |f x| ≤ C * (1 + x) ^ m) :
    IntegrableOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * f x) (Set.Ioi 0) := by
  have hint1 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (α - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hα
  have hint2 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (α + (m : ℝ) - 1)) (Set.Ioi 0) := by
    simpa [add_sub_assoc] using Real.GammaIntegral_convergent (s := α + m) (by positivity)
  have hdom : IntegrableOn (fun x : ℝ =>
      (C * (2 : ℝ) ^ m) * (Real.exp (-x) * x ^ (α - 1) + Real.exp (-x) * x ^ (α + (m : ℝ) - 1)))
      (Set.Ioi 0) :=
    (hint1.add hint2).const_mul _
  have hm_aestr : AEStronglyMeasurable
      (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * f x) (volume.restrict (Set.Ioi 0)) := by
    have hm1 : AEStronglyMeasurable (fun x : ℝ => x ^ (α - 1) * Real.exp (-x))
        (volume.restrict (Set.Ioi 0)) :=
      hint1.aestronglyMeasurable.congr (ae_of_all _ fun x => by dsimp only; ring)
    exact hm1.mul hf
  refine hdom.mono' hm_aestr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _),
    abs_of_nonneg (Real.exp_pos _).le]
  have hpow1 : (1 + x) ^ m ≤ (2 : ℝ) ^ m * (1 + x ^ m) := by
    rcases le_or_gt x 1 with hx1 | hx1
    · have h12 : 1 + x ≤ 2 := by linarith
      have h1x : (1 : ℝ) ≤ 1 + x ^ m := le_add_of_nonneg_right (pow_nonneg hx0.le m)
      calc (1 + x) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) h12 m
        _ = (2 : ℝ) ^ m * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ m * (1 + x ^ m) := mul_le_mul_of_nonneg_left h1x (by positivity)
    · have h12 : 1 + x ≤ 2 * x := by linarith
      have h1x : x ^ m ≤ 1 + x ^ m := le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)
      calc (1 + x) ^ m ≤ (2 * x) ^ m := pow_le_pow_left₀ (by positivity) h12 m
        _ = (2 : ℝ) ^ m * x ^ m := mul_pow _ _ m
        _ ≤ (2 : ℝ) ^ m * (1 + x ^ m) := mul_le_mul_of_nonneg_left h1x (by positivity)
  have hxp : x ^ (α - 1) * x ^ m = x ^ (α + (m : ℝ) - 1) := by
    rw [← Real.rpow_natCast x m, ← Real.rpow_add hx0]
    congr 1; ring
  calc x ^ (α - 1) * Real.exp (-x) * |f x|
      ≤ x ^ (α - 1) * Real.exp (-x) * (C * (1 + x) ^ m) :=
        mul_le_mul_of_nonneg_left (hbound x hx) (by positivity)
    _ ≤ x ^ (α - 1) * Real.exp (-x) * (C * ((2 : ℝ) ^ m * (1 + x ^ m))) := by
        have hx_nn : 0 ≤ x ^ (α - 1) * Real.exp (-x) := by positivity
        gcongr
    _ = (C * (2 : ℝ) ^ m) * (Real.exp (-x) * x ^ (α - 1) +
          Real.exp (-x) * (x ^ (α - 1) * x ^ m)) := by ring
    _ = (C * (2 : ℝ) ^ m) * (Real.exp (-x) * x ^ (α - 1) +
          Real.exp (-x) * x ^ (α + (m : ℝ) - 1)) := by rw [hxp]

theorem integrableOn_gamma_of_continuousOn {α C : ℝ} {m : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Set.Ioi 0))
    (hbound : ∀ x ∈ Set.Ioi (0 : ℝ), |f x| ≤ C * (1 + x) ^ m) :
    IntegrableOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * f x) (Set.Ioi 0) :=
  integrableOn_gamma_of_polyGrowth hα hC (hf.aestronglyMeasurable measurableSet_Ioi) hbound

/-- Analytic Taylor remainder bound on `(0, ε]` for `∫_{0..ε} t^(α-1) * exp(-t) * f(t)`. -/
theorem gammaSmall_taylor_expectation_bound {α ε M : ℝ} {n0 : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (hε : 0 < ε)
    (hcd_at : ∀ x ∈ Set.Icc (0 : ℝ) ε, ContDiffAt ℝ (n0 + 1) (fun t : ℝ => Real.exp (-t) * f t) x)
    (hM : ∀ ξ ∈ Set.Icc (0 : ℝ) ε, |taylorCoeff (n0 + 1) (fun t : ℝ => Real.exp (-t) * f t) ξ| ≤ M) :
    |(∫ t in Set.Ioc (0 : ℝ) ε, t ^ (α - 1) * Real.exp (-t) * f t) -
      ∑ k ∈ Finset.range (n0 + 1),
        taylorCoeff k (fun t : ℝ => Real.exp (-t) * f t) 0 * (ε ^ (α + k) / (α + k))| ≤
      M * (ε ^ (α + ((n0 + 1 : ℕ) : ℝ)) / (α + ((n0 + 1 : ℕ) : ℝ))) := by
  let g : ℝ → ℝ := fun t => Real.exp (-t) * f t
  let P : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * t ^ k
  have hcd : ContDiffOn ℝ (n0 + 1) g (Set.Icc 0 ε) := fun x hx => (hcd_at x hx).contDiffWithinAt
  have hint_term : ∀ k : ℕ, IntegrableOn (fun t : ℝ => taylorCoeff k g 0 * t ^ (α + k - 1))
      (Set.Ioc 0 ε) := by
    intro k
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α + k - 1))).const_mul _
  have hterm_val : ∀ k : ℕ,
      (∫ t in Set.Ioc (0 : ℝ) ε, taylorCoeff k g 0 * t ^ (α + k - 1)) =
        taylorCoeff k g 0 * (ε ^ (α + k) / (α + k)) := by
    intro k
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hε.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α + k - 1))]
    have hk_pos : 0 < α + k := by positivity
    rw [show α + k - 1 + 1 = α + k by ring, Real.zero_rpow hk_pos.ne', sub_zero]
  have hint_prefix : ∀ r : ℕ, IntegrableOn (fun t : ℝ =>
      ∑ k ∈ Finset.range r, taylorCoeff k g 0 * t ^ (α + k - 1)) (Set.Ioc 0 ε) := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
        have hfn : (fun t : ℝ => ∑ k ∈ Finset.range (r + 1), taylorCoeff k g 0 * t ^ (α + k - 1)) =
            (fun t : ℝ => (∑ k ∈ Finset.range r, taylorCoeff k g 0 * t ^ (α + k - 1)) +
              taylorCoeff r g 0 * t ^ (α + r - 1)) := by
          ext t; exact Finset.sum_range_succ _ r
        rw [hfn]
        exact ihr.add (hint_term r)
  have hsum_int : (∫ t in Set.Ioc (0 : ℝ) ε,
      ∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * t ^ (α + k - 1)) =
      ∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * (ε ^ (α + k) / (α + k)) := by
    suffices ∀ r : ℕ, (∫ t in Set.Ioc (0 : ℝ) ε,
        ∑ k ∈ Finset.range r, taylorCoeff k g 0 * t ^ (α + k - 1)) =
        ∑ k ∈ Finset.range r, taylorCoeff k g 0 * (ε ^ (α + k) / (α + k)) from this (n0 + 1)
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
        have hfn : (fun t : ℝ => ∑ k ∈ Finset.range (r + 1), taylorCoeff k g 0 * t ^ (α + k - 1)) =
            (fun t : ℝ => (∑ k ∈ Finset.range r, taylorCoeff k g 0 * t ^ (α + k - 1)) +
              taylorCoeff r g 0 * t ^ (α + r - 1)) := by
          ext t; exact Finset.sum_range_succ _ r
        rw [hfn, integral_add (hint_prefix r) (hint_term r), Finset.sum_range_succ, ihr, hterm_val r]
  have hrem_pt : ∀ t ∈ Set.Ioc (0 : ℝ) ε, ∃ ξ ∈ Set.Icc (0 : ℝ) ε,
      g t - P t = taylorCoeff (n0 + 1) g ξ * t ^ (n0 + 1) := by
    intro t ht
    have ht0 : (0 : ℝ) ≠ t := Ne.symm ht.1.ne'
    have hsub_uicc : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) ε :=
      Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hε.le) ⟨ht.1.le, ht.2⟩
    have hcd_uicc : ContDiffOn ℝ (n0 + 1) g (Set.uIcc 0 t) := hcd.mono hsub_uicc
    have hP_eq : P t = taylorWithinEval g n0 (Set.uIcc 0 t) 0 t := by
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro k hk
      have hk_le : k ≤ n0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hu : UniqueDiffOn ℝ (Set.uIcc 0 t) := uniqueDiffOn_uIcc ht0
      have hcd_0 : ContDiffAt ℝ k g 0 :=
        (hcd_at 0 (Set.left_mem_Icc.mpr hε.le)).of_le (by exact_mod_cast Nat.le_succ_of_le hk_le)
      have hiter : iteratedDerivWithin k g (Set.uIcc 0 t) 0 = iteratedDeriv k g 0 := by
        rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_eq_iteratedFDeriv hu hcd_0 Set.left_mem_uIcc]
      rw [hiter, smul_eq_mul, sub_zero, taylorCoeff, div_eq_inv_mul]
      ring
    obtain ⟨ξ, hξ_mem, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ht0 hcd_uicc
    refine ⟨ξ, hsub_uicc (Set.Ioo_subset_Icc_self hξ_mem), ?_⟩
    rw [hP_eq, hlag, taylorCoeff]
    simp only [sub_zero]
    ring
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Set.left_mem_Icc.mpr hε.le))
  let Mg : ℝ := (∑ k ∈ Finset.range (n0 + 1), |taylorCoeff k g 0| * ε ^ k) + M * ε ^ (n0 + 1)
  have hMg_bd : ∀ t ∈ Set.Ioc (0 : ℝ) ε, |g t| ≤ Mg := by
    intro t ht
    obtain ⟨ξ, hξ, hrem⟩ := hrem_pt t ht
    have hg_eq : g t = P t + (g t - P t) := by ring
    rw [hg_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_pow, abs_of_pos ht.1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 k) (abs_nonneg _)
    · rw [hrem, abs_mul, abs_pow, abs_of_pos ht.1]
      exact mul_le_mul (hM ξ hξ) (pow_le_pow_left₀ ht.1.le ht.2 _) (pow_nonneg ht.1.le _) hM_nn
  have hint_full : IntegrableOn (fun t : ℝ => t ^ (α - 1) * Real.exp (-t) * f t) (Set.Ioc 0 ε) := by
    have hdom : IntegrableOn (fun t : ℝ => Mg * t ^ (α - 1)) (Set.Ioc 0 ε) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1))).const_mul Mg
    have hrpow_aestr : AEStronglyMeasurable (fun t : ℝ => t ^ (α - 1))
        (volume.restrict (Set.Ioc 0 ε)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1))).aestronglyMeasurable
    have hg_aestr : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 ε)) :=
      (hcd.continuousOn.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hm_aestr : AEStronglyMeasurable (fun t : ℝ => t ^ (α - 1) * Real.exp (-t) * f t)
        (volume.restrict (Set.Ioc 0 ε)) :=
      (hrpow_aestr.mul hg_aestr).congr (ae_of_all _ fun t => by simp only [Pi.mul_apply, g]; ring)
    refine hdom.mono' hm_aestr (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    rw [Real.norm_eq_abs, mul_assoc]
    change |t ^ (α - 1) * g t| ≤ Mg * t ^ (α - 1)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hMg_bd t ht) (Real.rpow_nonneg ht.1.le _)
  have hint_poly : IntegrableOn (fun t : ℝ =>
      ∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * t ^ (α + k - 1)) (Set.Ioc 0 ε) :=
    hint_prefix (n0 + 1)
  have hint_diff : IntegrableOn (fun t : ℝ => t ^ (α - 1) * Real.exp (-t) * f t -
      ∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * t ^ (α + k - 1)) (Set.Ioc 0 ε) :=
    hint_full.sub hint_poly
  have hint_rem : IntegrableOn (fun t : ℝ => M * t ^ (α + ((n0 + 1 : ℕ) : ℝ) - 1))
      (Set.Ioc 0 ε) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mp
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : (-1 : ℝ) < α + ((n0 + 1 : ℕ) : ℝ) - 1))).const_mul M
  have hsub_eq : (∫ t in Set.Ioc (0 : ℝ) ε, t ^ (α - 1) * Real.exp (-t) * f t) -
      ∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * (ε ^ (α + k) / (α + k)) =
      ∫ t in Set.Ioc (0 : ℝ) ε, (t ^ (α - 1) * Real.exp (-t) * f t -
        ∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * t ^ (α + k - 1)) := by
    rw [← hsum_int, integral_sub hint_full hint_poly]
  dsimp only [g] at hsub_eq
  rw [hsub_eq]
  have hle_norm : |∫ t in Set.Ioc (0 : ℝ) ε, (t ^ (α - 1) * Real.exp (-t) * f t -
      ∑ k ∈ Finset.range (n0 + 1), taylorCoeff k (fun t : ℝ => Real.exp (-t) * f t) 0 * t ^ (α + k - 1))| ≤
      ∫ t in Set.Ioc (0 : ℝ) ε, M * t ^ (α + ((n0 + 1 : ℕ) : ℝ) - 1) := by
    change |∫ t in Set.Ioc (0 : ℝ) ε, (t ^ (α - 1) * Real.exp (-t) * f t -
      ∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * t ^ (α + k - 1))| ≤ _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply setIntegral_mono_on hint_diff.norm hint_rem measurableSet_Ioc
    intro t ht
    obtain ⟨ξ, hξ, hrem⟩ := hrem_pt t ht
    have hpoly_t : (∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * t ^ (α + k - 1)) =
        t ^ (α - 1) * P t := by
      simp only [P, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have ht_eq : t ^ (α + k - 1) = t ^ (α - 1) * t ^ k := by
        rw [← Real.rpow_natCast t k, ← Real.rpow_add ht.1]
        congr 1; ring
      rw [ht_eq]; ring
    rw [Real.norm_eq_abs, mul_assoc]
    change |t ^ (α - 1) * g t -
      ∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * t ^ (α + k - 1)| ≤
      M * t ^ (α + ((n0 + 1 : ℕ) : ℝ) - 1)
    rw [hpoly_t, ← mul_sub, hrem, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
      abs_mul, abs_pow, abs_of_pos ht.1]
    have htp : t ^ (α - 1) * t ^ (n0 + 1) = t ^ (α + ((n0 + 1 : ℕ) : ℝ) - 1) := by
      rw [← Real.rpow_natCast t (n0 + 1), ← Real.rpow_add ht.1]
      congr 1; push_cast; ring
    calc t ^ (α - 1) * (|taylorCoeff (n0 + 1) g ξ| * t ^ (n0 + 1))
        = |taylorCoeff (n0 + 1) g ξ| * (t ^ (α - 1) * t ^ (n0 + 1)) := by ring
      _ = |taylorCoeff (n0 + 1) g ξ| * t ^ (α + ((n0 + 1 : ℕ) : ℝ) - 1) := by rw [htp]
      _ ≤ M * t ^ (α + ((n0 + 1 : ℕ) : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right (hM ξ hξ) (Real.rpow_nonneg ht.1.le _)
  have hrem_val : (∫ t in Set.Ioc (0 : ℝ) ε, M * t ^ (α + ((n0 + 1 : ℕ) : ℝ) - 1)) =
      M * (ε ^ (α + ((n0 + 1 : ℕ) : ℝ)) / (α + ((n0 + 1 : ℕ) : ℝ))) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hε.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α + ((n0 + 1 : ℕ) : ℝ) - 1))]
    have hp : 0 < α + ((n0 + 1 : ℕ) : ℝ) := by positivity
    rw [show α + ((n0 + 1 : ℕ) : ℝ) - 1 + 1 = α + ((n0 + 1 : ℕ) : ℝ) by ring,
      Real.zero_rpow hp.ne', sub_zero]
  exact hle_norm.trans_eq hrem_val

/-- Tail bound on `(R, ∞)` (`R ≥ 1`) for the Gamma expectation integrand under poly growth. -/
theorem gammaExpectation_tail_le {α C : ℝ} {m K : ℕ} {f : ℝ → ℝ} {R : ℝ}
    (hα : 0 < α) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hK : α + (m : ℝ) - 1 ≤ (K : ℝ))
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ x ∈ Set.Ioi (0 : ℝ), |f x| ≤ C * (1 + x) ^ m) :
    |∫ x in Set.Ioi R, x ^ (α - 1) * Real.exp (-x) * f x| ≤
      (C * (2 : ℝ) ^ m) * gammaTailMoment R K := by
  have hint_full : IntegrableOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * f x) (Set.Ioi R) :=
    (integrableOn_gamma_of_polyGrowth hα hC hf hbound).mono_set
      (Set.Ioi_subset_Ioi (by linarith))
  have hint_upper : IntegrableOn (fun x : ℝ => (C * (2 : ℝ) ^ m) * (x ^ K * Real.exp (-x)))
      (Set.Ioi R) := by
    have h := (Real.GammaIntegral_convergent (s := (K : ℝ) + 1) (by positivity)).mono_set
      (Set.Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ R))
    have h_mul : IntegrableOn (fun x : ℝ => (C * (2 : ℝ) ^ m) * (Real.exp (-x) * x ^ ((K : ℝ) + 1 - 1)))
        (Set.Ioi R) := h.const_mul _
    refine h_mul.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    rw [show (K : ℝ) + 1 - 1 = (K : ℝ) by ring, Real.rpow_natCast, mul_comm (Real.exp (-x))]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono : (∫ x in Set.Ioi R, ‖x ^ (α - 1) * Real.exp (-x) * f x‖) ≤
      ∫ x in Set.Ioi R, (C * (2 : ℝ) ^ m) * (x ^ K * Real.exp (-x)) := by
    apply setIntegral_mono_on hint_full.norm hint_upper measurableSet_Ioi
    intro x hx
    have hx1 : 1 ≤ x := hR.trans (Set.mem_Ioi.mp hx).le
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _),
      abs_of_nonneg (Real.exp_pos _).le]
    have hfx : |f x| ≤ C * ((2 : ℝ) ^ m * x ^ m) := by
      refine (hbound x hx0).trans ?_
      have h1x : 1 + x ≤ 2 * x := by linarith
      calc C * (1 + x) ^ m ≤ C * (2 * x) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1x m) hC
        _ = C * ((2 : ℝ) ^ m * x ^ m) := by rw [mul_pow]
    have hpowK : x ^ (α - 1) * x ^ m ≤ x ^ K := by
      rw [← Real.rpow_natCast x m, ← Real.rpow_add hx0, ← Real.rpow_natCast x K]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      linarith
    calc x ^ (α - 1) * Real.exp (-x) * |f x|
        ≤ x ^ (α - 1) * Real.exp (-x) * (C * ((2 : ℝ) ^ m * x ^ m)) :=
          mul_le_mul_of_nonneg_left hfx (by positivity)
      _ = (C * (2 : ℝ) ^ m) * ((x ^ (α - 1) * x ^ m) * Real.exp (-x)) := by ring
      _ ≤ (C * (2 : ℝ) ^ m) * (x ^ K * Real.exp (-x)) := by
          have hexp_nn : 0 ≤ (C * (2 : ℝ) ^ m) := by positivity
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpowK (Real.exp_pos _).le) hexp_nn
  refine hmono.trans_eq ?_
  rw [integral_const_mul, integral_Ioi_pow_mul_exp_neg_eq (by linarith : (0 : ℝ) ≤ R) K]

/-- Polynomial factor `Q(R, k)` satisfying `gammaTailMoment R k = exp (-R) * Q(R, k)`. -/
noncomputable def gammaTailPoly (R : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => R ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * gammaTailPoly R k

theorem gammaTailMoment_eq_exp_mul_poly (R : ℝ) (k : ℕ) :
    gammaTailMoment R k = Real.exp (-R) * gammaTailPoly R k := by
  induction k with
  | zero => unfold gammaTailMoment gammaTailPoly; ring
  | succ k ih =>
      unfold gammaTailMoment gammaTailPoly
      rw [ih]; ring

/-- Linear-time `O(k)` enclosure returning `(gammaTailPoly R k, R ^ k)`. -/
def gammaTailPolyRec (pWork R : Nat) : Nat → SInterval × SInterval
  | 0 => (SInterval.ofInt pWork 1, SInterval.ofInt pWork 1)
  | k + 1 =>
      let (pPrev, rPow) := gammaTailPolyRec pWork R k
      let rPow' := SInterval.mul pWork rPow (SInterval.ofInt pWork R)
      let pCurr := SInterval.add rPow'
        (SInterval.mul pWork (SInterval.ofInt pWork ((k + 1 : Nat) : Int)) pPrev)
      (pCurr, rPow')

private theorem mem_gammaTailPolyRec (pWork R k : Nat) :
    SInterval.mem pWork (gammaTailPoly (R : ℝ) k) (gammaTailPolyRec pWork R k).1 ∧
    SInterval.mem pWork ((R : ℝ) ^ k) (gammaTailPolyRec pWork R k).2 := by
  induction k with
  | zero =>
      simp only [gammaTailPolyRec, gammaTailPoly, pow_zero]
      have h1 : SInterval.mem pWork (1 : ℝ) (SInterval.ofInt pWork 1) := by
        simpa using SInterval.mem_ofInt pWork 1
      exact ⟨h1, h1⟩
  | succ k ih =>
      obtain ⟨ihP, ihPow⟩ := ih
      unfold gammaTailPolyRec gammaTailPoly
      dsimp only
      have hrPow' : SInterval.mem pWork ((R : ℝ) ^ (k + 1))
          (SInterval.mul pWork (gammaTailPolyRec pWork R k).2 (SInterval.ofInt pWork R)) := by
        rw [pow_succ]
        exact SInterval.mem_mul ihPow (by simpa using SInterval.mem_ofInt pWork R)
      exact ⟨SInterval.mem_add hrPow'
        (SInterval.mem_mul (by simpa using SInterval.mem_ofInt pWork ((k + 1 : Nat) : Int)) ihP),
        hrPow'⟩

/-- Computable `SInterval` enclosure of `gammaTailMoment (R : ℝ) k`, computing `exp (-R)` once
    in `O(k)` time. -/
def gammaTailMomentInterval (pWork R k : Nat) : SInterval :=
  let e := SInterval.exp pWork (SInterval.defaultTerms pWork) (SInterval.ofInt pWork (-(R : Int)))
  SInterval.mul pWork e (gammaTailPolyRec pWork R k).1

theorem mem_gammaTailMomentInterval (pWork R k : Nat) :
    SInterval.mem pWork (gammaTailMoment (R : ℝ) k) (gammaTailMomentInterval pWork R k) := by
  unfold gammaTailMomentInterval
  rw [gammaTailMoment_eq_exp_mul_poly]
  have hexp_mem : SInterval.mem pWork (Real.exp (-(R : ℝ)))
      (SInterval.exp pWork (SInterval.defaultTerms pWork) (SInterval.ofInt pWork (-(R : Int)))) := by
    refine SInterval.mem_exp (terms := SInterval.defaultTerms pWork) ?_
    have h := SInterval.mem_ofInt pWork (-(R : Int))
    push_cast at h; exact h
  exact SInterval.mem_mul hexp_mem (mem_gammaTailPolyRec pWork R k).1

/-- Analytic enclosure of `∫ t in Ioc 0 ε, t^(α-1) * exp(-t) * f(t)` using Taylor jets of
    `g(t) = exp(-t) * f(t)` at `0` and on `[0, ε]`, computing `ε ^ α` once and stepping by `* ε`. -/
def gammaSmallExpectationInterval (pWork n0 : Nat) (αI epsI : SInterval)
    (jG0 : Carrier [n0]) (jGCell : Carrier [n0 + 1]) : SInterval :=
  let cRem := SInterval.abs (jGCell.get ⟨n0 + 1, Nat.lt_succ_self (n0 + 1)⟩)
  if !jG0.smooth || !jGCell.smooth || !αI.isPos || !epsI.isPos || !cRem.isBounded then
    SInterval.realLine
  else
    let terms := SInterval.defaultTerms pWork
    let logEps := SInterval.log pWork terms epsI
    let powAlpha := SInterval.exp pWork terms (SInterval.mul pWork αI logEps)
    let (poly, powRem) := (List.range (n0 + 1)).foldl (fun (acc, powK) k =>
      let acc' :=
        if hk : k < n0 + 1 then
          let expK := SInterval.add αI (SInterval.ofInt pWork k)
          let term := SInterval.mul pWork (jG0.get ⟨k, hk⟩) (SInterval.div pWork powK expK)
          SInterval.add acc term
        else acc
      (acc', SInterval.mul pWork powK epsI)) (SInterval.zero, powAlpha)
    let expRem := SInterval.add αI (SInterval.ofInt pWork ((n0 + 1 : Nat) : Int))
    let remRad := SInterval.mul pWork cRem (SInterval.div pWork powRem expRem)
    SInterval.add poly (SInterval.union remRad remRad.neg)

private theorem mem_gammaSmallExpectationInterval {pWork n0 : Nat} {α ε : ℝ}
    {αI epsI : SInterval} {f : ℝ → ℝ}
    {jG0 : Carrier [n0]} {jGCell : Carrier [n0 + 1]}
    (hα : SInterval.mem pWork α αI)
    (hε : SInterval.mem pWork ε epsI)
    (hjG0 : SoundAt pWork [n0] jG0 (0, ()) (fun q => Real.exp (-q.1) * f q.1))
    (hjGCell : ∀ x ∈ Set.Icc (0 : ℝ) ε,
      SoundAt pWork [n0 + 1] jGCell (x, ()) (fun q => Real.exp (-q.1) * f q.1)) :
    SInterval.mem pWork (∫ t in Set.Ioc (0 : ℝ) ε, t ^ (α - 1) * Real.exp (-t) * f t)
      (gammaSmallExpectationInterval pWork n0 αI epsI jG0 jGCell) := by
  unfold gammaSmallExpectationInterval
  dsimp only
  by_cases hbad : (!jG0.smooth || !jGCell.smooth || !αI.isPos || !epsI.isPos ||
      !(SInterval.abs (jGCell.get ⟨n0 + 1, Nat.lt_succ_self (n0 + 1)⟩)).isBounded) = true
  · simp only [hbad, ↓reduceIte]
    exact SInterval.mem_realLine pWork _
  simp only [hbad, Bool.false_eq_true, ↓reduceIte]
  have hsm0 : jG0.smooth = true := by cases h : jG0.smooth <;> simp_all
  have hsmC : jGCell.smooth = true := by cases h : jGCell.smooth <;> simp_all
  have hαPosB : αI.isPos = true := by cases h : αI.isPos <;> simp_all
  have hεPosB : epsI.isPos = true := by cases h : epsI.isPos <;> simp_all
  have hremBd : (SInterval.abs (jGCell.get ⟨n0 + 1, Nat.lt_succ_self (n0 + 1)⟩)).isBounded = true := by
    cases h : (SInterval.abs (jGCell.get ⟨n0 + 1, Nat.lt_succ_self (n0 + 1)⟩)).isBounded <;> simp_all
  have hα_pos : 0 < α := SInterval.pos_of_isPos hαPosB hα
  have hε_pos : 0 < ε := SInterval.pos_of_isPos hεPosB hε
  let g : ℝ → ℝ := fun t => Real.exp (-t) * f t
  have hcd_at : ∀ x ∈ Set.Icc (0 : ℝ) ε, ContDiffAt ℝ (n0 + 1) g x := fun x hx =>
    ((hjGCell x hx).2 hsmC).2.1.self_of_nhds
  let cRem := SInterval.abs (jGCell.get ⟨n0 + 1, Nat.lt_succ_self (n0 + 1)⟩)
  have hc0 : SInterval.mem pWork |taylorCoeff (n0 + 1) g 0| cRem :=
    SInterval.mem_abs (((hjGCell 0 (Set.left_mem_Icc.mpr hε_pos.le)).2 hsmC).2.2
      ⟨n0 + 1, Nat.lt_succ_self (n0 + 1)⟩)
  rcases hrem_eq : cRem with ⟨rlo, rhi⟩
  cases rhi with
  | posInf => simp [cRem, SInterval.isBounded, hrem_eq] at hremBd
  | negInf =>
      have := hc0.2
      rw [hrem_eq] at this
      simp at this
  | finite rm =>
      set M : ℝ := BinaryGrid.value pWork rm
      have hM_mem : SInterval.mem pWork M cRem :=
        mem_hi_of_nonempty hc0 (by simp [hrem_eq])
      have hM : ∀ ξ ∈ Set.Icc (0 : ℝ) ε, |taylorCoeff (n0 + 1) g ξ| ≤ M := by
        intro ξ hξ
        have ht := (SInterval.mem_abs (((hjGCell ξ hξ).2 hsmC).2.2
          ⟨n0 + 1, Nat.lt_succ_self (n0 + 1)⟩)).2
        change _ ≤ cRem.hi.toEReal pWork at ht
        rw [hrem_eq, EBound.toEReal_finite, EReal.coe_le_coe_iff] at ht
        exact ht
      set logEps := SInterval.log pWork (SInterval.defaultTerms pWork) epsI
      set powAlpha := SInterval.exp pWork (SInterval.defaultTerms pWork) (SInterval.mul pWork αI logEps)
      have hpowAlpha : SInterval.mem pWork (ε ^ α) powAlpha := by
        have hlogEps : SInterval.mem pWork (Real.log ε) logEps :=
          SInterval.mem_log (terms := SInterval.defaultTerms pWork) hε
        have hexp := SInterval.mem_exp (terms := SInterval.defaultTerms pWork) (SInterval.mem_mul hα hlogEps)
        rw [Real.rpow_def_of_pos hε_pos, mul_comm (Real.log ε)]
        exact hexp
      have hfold : ∀ (r : Nat) (_hr : r ≤ n0 + 1),
          let res := (List.range r).foldl (fun (acc, powK) k =>
            let acc' :=
              if hk : k < n0 + 1 then
                let expK := SInterval.add αI (SInterval.ofInt pWork k)
                let term := SInterval.mul pWork (jG0.get ⟨k, hk⟩) (SInterval.div pWork powK expK)
                SInterval.add acc term
              else acc
            (acc', SInterval.mul pWork powK epsI)) (SInterval.zero, powAlpha)
          SInterval.mem pWork
            (∑ k ∈ Finset.range r, taylorCoeff k g 0 * (ε ^ (α + k) / (α + k))) res.1 ∧
          SInterval.mem pWork (ε ^ (α + (r : ℝ))) res.2 := by
        intro r hr
        induction r with
        | zero =>
            simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty,
              Nat.cast_zero, add_zero]
            exact ⟨by simp [SInterval.mem_zero_iff], hpowAlpha⟩
        | succ r ihr =>
            obtain ⟨ihPoly, ihPow⟩ := ihr (Nat.le_of_succ_le hr)
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              Finset.sum_range_succ]
            have hr_lt : r < n0 + 1 := hr
            dsimp only
            refine ⟨?_, ?_⟩
            · simp only [hr_lt, ↓reduceDIte]
              have hck : SInterval.mem pWork (taylorCoeff r g 0) (jG0.get ⟨r, hr_lt⟩) :=
                (hjG0.2 hsm0).2.2 ⟨r, hr_lt⟩
              have hdiv := SInterval.mem_div ihPow
                (SInterval.mem_add hα (by simpa using SInterval.mem_ofInt pWork (r : Int)))
              exact SInterval.mem_add ihPoly (SInterval.mem_mul hck hdiv)
            · have hmul := SInterval.mem_mul ihPow hε
              have heq : ε ^ (α + (r : ℝ)) * ε = ε ^ (α + ((r + 1 : Nat) : ℝ)) := by
                conv_rhs => rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.rpow_add hε_pos, Real.rpow_one]
              rwa [heq] at hmul
      obtain ⟨hpoly, hpowRem⟩ := hfold (n0 + 1) le_rfl
      have hrem_rad := SInterval.mem_mul hM_mem (SInterval.mem_div hpowRem
        (SInterval.mem_add hα (by simpa using SInterval.mem_ofInt pWork ((n0 + 1 : Nat) : Int))))
      have hsplit : (∫ t in Set.Ioc (0 : ℝ) ε, t ^ (α - 1) * Real.exp (-t) * f t) =
          (∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * (ε ^ (α + k) / (α + k))) +
            ((∫ t in Set.Ioc (0 : ℝ) ε, t ^ (α - 1) * Real.exp (-t) * f t) -
              ∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * (ε ^ (α + k) / (α + k))) := by
        ring
      rw [hsplit]
      have hrem_bd : |(∫ t in Set.Ioc (0 : ℝ) ε, t ^ (α - 1) * Real.exp (-t) * f t) -
          ∑ k ∈ Finset.range (n0 + 1), taylorCoeff k g 0 * (ε ^ (α + k) / (α + k))| ≤
          M * (ε ^ (α + ((n0 + 1 : ℕ) : ℝ)) / (α + ((n0 + 1 : ℕ) : ℝ))) := by
        dsimp only [g]
        exact gammaSmall_taylor_expectation_bound hα_pos hε_pos hcd_at hM
      exact SInterval.mem_add hpoly
        (mem_sym_of_abs_le hrem_rad (by simpa only [Nat.cast_add, Nat.cast_one] using hrem_bd))

private theorem value_scale_sub3 (p : Nat) :
    BinaryGrid.value (p + 32) (BinaryGrid.scale (p + 29)) = (1 / 8 : ℝ) := by
  simp only [BinaryGrid.value, BinaryGrid.scale_eq_pow]
  push_cast
  rw [show p + 32 = (p + 29) + 3 by omega, pow_add]
  have hne : (2 : ℝ) ^ (p + 29) ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- Verified Gamma expectation enclosure with explicit cutoff/quadrature parameters. -/
def gammaExpectationWith (p n0 order depth rCut : Nat) (epsGrid : Int)
    (αI cI : SInterval) (m K : Nat)
    (jG0 : Carrier [n0]) (jGCell : Carrier [n0 + 1])
    (fMid : Int → Int → Carrier [order]) (fCell : Int → Int → Carrier [order + 1]) : SInterval :=
  let pWork := p + 32
  let terms := SInterval.defaultTerms pWork
  let s := BinaryGrid.scale pWork
  if !αI.isPos || !αI.isBounded || !cI.lo.isNonneg || !cI.isBounded || rCut == 0 ||
      epsGrid ≤ 0 || (rCut : Int) * s < epsGrid then
    SInterval.realLine
  else
    let epsI := SInterval.point epsGrid
    let iSmall := gammaSmallExpectationInterval pWork n0 αI epsI jG0 jGCell
    let cells := uniformPartition depth epsGrid ((rCut : Int) * s)
    let jMid := fun a b => Carrier.mul pWork [order] (fMid a b)
      (gammaIntegrandJet pWork terms order αI
        (Carrier.varBox pWork order (SInterval.mulPow2 (-1) (SInterval.point (a + b)))))
    let jCell := fun a b => Carrier.mul pWork [order + 1] (fCell a b)
      (gammaIntegrandJet pWork terms (order + 1) αI
        (Carrier.varBox pWork (order + 1) ⟨.finite a, .finite b⟩))
    let iMid := sumTaylorCells pWork order jMid jCell cells
    let tailRad := SInterval.mul pWork
      (SInterval.mul pWork cI (SInterval.pow pWork (SInterval.ofInt pWork 2) m))
      (gammaTailMomentInterval pWork rCut K)
    let iTail := SInterval.union tailRad tailRad.neg
    let total := SInterval.add iSmall (SInterval.add iMid iTail)
    SInterval.div p (SInterval.coarsen 32 total)
      (gammaFnWithTerms p (SInterval.defaultTerms p) (SInterval.coarsen 32 αI))

theorem mem_gammaExpectationWith {p n0 order depth rCut : Nat} {epsGrid : Int}
    {α C : ℝ} {αI cI : SInterval} {m K : Nat} {f : ℝ → ℝ}
    {jG0 : Carrier [n0]} {jGCell : Carrier [n0 + 1]}
    {fMid : Int → Int → Carrier [order]} {fCell : Int → Int → Carrier [order + 1]}
    (hα : SInterval.mem (p + 32) α αI)
    (hC : SInterval.mem (p + 32) C cI)
    (hK : α + (m : ℝ) - 1 ≤ (K : ℝ))
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hbound : ∀ x ∈ Set.Ioi (0 : ℝ), |f x| ≤ C * (1 + x) ^ m)
    (hjG0 : SoundAt (p + 32) [n0] jG0 (0, ()) (fun q => Real.exp (-q.1) * f q.1))
    (hjGCell : ∀ x ∈ Set.Icc (0 : ℝ) (BinaryGrid.value (p + 32) epsGrid),
      SoundAt (p + 32) [n0 + 1] jGCell (x, ()) (fun q => Real.exp (-q.1) * f q.1))
    (hmid : ∀ c ∈ uniformPartition depth epsGrid ((rCut : Int) * BinaryGrid.scale (p + 32)),
      SoundAt (p + 32) [order] (fMid c.1 c.2)
        ((BinaryGrid.value (p + 32) c.1 + BinaryGrid.value (p + 32) c.2) / 2, ()) (fun q => f q.1))
    (hcell : ∀ c ∈ uniformPartition depth epsGrid ((rCut : Int) * BinaryGrid.scale (p + 32)),
      ∀ x ∈ Set.Icc (BinaryGrid.value (p + 32) c.1) (BinaryGrid.value (p + 32) c.2),
        SoundAt (p + 32) [order + 1] (fCell c.1 c.2) (x, ()) (fun q => f q.1)) :
    SInterval.mem p
      ((Real.Gamma α)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-x) * f x)
      (gammaExpectationWith p n0 order depth rCut epsGrid αI cI m K jG0 jGCell fMid fCell) := by
  set pWork := p + 32
  set terms := SInterval.defaultTerms pWork
  set s := BinaryGrid.scale pWork
  unfold gammaExpectationWith
  dsimp only
  split_ifs with hbad
  · exact SInterval.mem_realLine p _
  have hαPosB : αI.isPos = true := by
    cases h : αI.isPos <;> simp_all
  have hcNonnegB : cI.lo.isNonneg = true := by
    cases h : cI.lo.isNonneg <;> simp_all
  have hrPos : 1 ≤ rCut := by
    have hne : (rCut == 0) = false := by
      cases h : (rCut == 0) <;> simp_all
    have : rCut ≠ 0 := fun h0 => by simp [h0] at hne
    omega
  have hepsPosG : 0 < epsGrid := by
    have hnot : ¬(epsGrid ≤ 0) := by
      by_contra hle; simp [hle] at hbad
    omega
  have hleG : epsGrid ≤ (rCut : Int) * s := by
    have hnot : ¬((rCut : Int) * s < epsGrid) := by
      by_contra hlt
      simp only [s, pWork] at hlt
      simp [hlt] at hbad
    omega
  have hα_pos : 0 < α := SInterval.pos_of_isPos hαPosB hα
  have hC_nn : 0 ≤ C := SInterval.nonneg_of_isNonneg hcNonnegB hC
  set ε : ℝ := BinaryGrid.value pWork epsGrid
  have hε_pos : 0 < ε := by
    rw [show ε = BinaryGrid.value pWork epsGrid from rfl, ← BinaryGrid.value_zero pWork,
      BinaryGrid.value_lt_value_iff]
    exact hepsPosG
  have hR_ge1 : (1 : ℝ) ≤ (rCut : ℝ) := by exact_mod_cast hrPos
  have hvalR : BinaryGrid.value pWork ((rCut : Int) * s) = (rCut : ℝ) := by
    simp only [BinaryGrid.value, s]
    push_cast
    rw [mul_div_assoc, div_self (by exact_mod_cast (BinaryGrid.scale_pos pWork).ne'), mul_one]
  have hεR : ε ≤ (rCut : ℝ) := by
    rw [← hvalR, BinaryGrid.value_le_value_iff]
    exact hleG
  have hint_full : IntegrableOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * f x) (Set.Ioi 0) :=
    integrableOn_gamma_of_continuousOn hα_pos hC_nn hf_cont hbound
  have hsplit : (∫ x in Set.Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-x) * f x) =
      (∫ x in Set.Ioc (0 : ℝ) ε, x ^ (α - 1) * Real.exp (-x) * f x) +
        ((∫ x in ε..(rCut : ℝ), x ^ (α - 1) * Real.exp (-x) * f x) +
          (∫ x in Set.Ioi (rCut : ℝ), x ^ (α - 1) * Real.exp (-x) * f x)) := by
    have hu1 : Set.Ioc (0 : ℝ) (rCut : ℝ) ∪ Set.Ioi (rCut : ℝ) = Set.Ioi (0 : ℝ) := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro (⟨h1, _⟩ | h1)
        · exact h1
        · linarith
      · intro hx
        by_cases hxr : x ≤ (rCut : ℝ)
        · left; exact ⟨hx, hxr⟩
        · right; exact lt_of_not_ge hxr
    have hd1 : Disjoint (Set.Ioc (0 : ℝ) (rCut : ℝ)) (Set.Ioi (rCut : ℝ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, Set.mem_Ioi.mp hx2]
    have hu2 : Set.Ioc (0 : ℝ) ε ∪ Set.Ioc ε (rCut : ℝ) = Set.Ioc (0 : ℝ) (rCut : ℝ) := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hεR⟩
        · exact ⟨hε_pos.trans h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hxε : x ≤ ε
        · left; exact ⟨h1, hxε⟩
        · right; exact ⟨lt_of_not_ge hxε, h2⟩
    have hd2 : Disjoint (Set.Ioc (0 : ℝ) ε) (Set.Ioc ε (rCut : ℝ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
    have hi1 : IntegrableOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * f x)
        (Set.Ioc (0 : ℝ) (rCut : ℝ)) :=
      hint_full.mono_set fun _ hx => hx.1
    have hi2 : IntegrableOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * f x)
        (Set.Ioi (rCut : ℝ)) :=
      hint_full.mono_set (Set.Ioi_subset_Ioi (by linarith))
    have hi3 : IntegrableOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * f x)
        (Set.Ioc (0 : ℝ) ε) :=
      hi1.mono_set fun _ hx => ⟨hx.1, hx.2.trans hεR⟩
    have hi4 : IntegrableOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * f x)
        (Set.Ioc ε (rCut : ℝ)) :=
      hi1.mono_set fun _ hx => ⟨hε_pos.trans hx.1, hx.2⟩
    rw [← hu1, setIntegral_union hd1 measurableSet_Ioi hi1 hi2,
      ← hu2, setIntegral_union hd2 measurableSet_Ioc hi3 hi4,
      intervalIntegral.integral_of_le hεR]
    ring
  rw [hsplit]
  rw [mul_comm, ← div_eq_mul_inv]
  refine SInterval.mem_div (SInterval.mem_coarsen ?_)
    (mem_gammaFnWithTerms (SInterval.mem_coarsen hα))
  refine SInterval.mem_add
    (mem_gammaSmallExpectationInterval hα (by rw [SInterval.mem_point_iff]) hjG0 hjGCell)
    (SInterval.mem_add ?_ ?_)
  · have hpart := isValidPartition_uniformPartition depth hleG
    have hgoal : (∫ x in ε..(rCut : ℝ), x ^ (α - 1) * Real.exp (-x) * f x) =
        ∫ x in (BinaryGrid.value pWork epsGrid)..(BinaryGrid.value pWork ((rCut : Int) * s)),
          x ^ (α - 1) * Real.exp (-x) * f x := by
      rw [hvalR]
    rw [hgoal]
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
      have hprod := Carrier.soundAt_mul (hmid c hc)
        (soundAt_gammaIntegrandJet (terms := terms) hα (Carrier.soundAt_varBox order hmid_mem))
      refine soundAt_congr (Filter.Eventually.of_forall fun q => ?_) hprod
      dsimp only; ring
    · intro c hc t ht
      have hmem : SInterval.mem pWork t ⟨.finite c.1, .finite c.2⟩ :=
        ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.1,
         by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.2⟩
      have hprod := Carrier.soundAt_mul (hcell c hc t ht)
        (soundAt_gammaIntegrandJet (terms := terms) hα (Carrier.soundAt_varBox (order + 1) hmem))
      refine soundAt_congr (Filter.Eventually.of_forall fun q => ?_) hprod
      dsimp only; ring
    · intro c hc
      obtain ⟨hc1, hc12, _⟩ := mem_uniformPartition_bounds depth hleG c hc
      have hc1_pos : 0 < BinaryGrid.value pWork c.1 := by
        have : ε ≤ BinaryGrid.value pWork c.1 :=
          (BinaryGrid.value_le_value_iff pWork epsGrid c.1).2 hc1
        linarith
      have hcc_f : ContinuousOn f
          (Set.uIcc (BinaryGrid.value pWork c.1) (BinaryGrid.value pWork c.2)) :=
        hf_cont.mono fun x hx => by
          rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff pWork c.1 c.2).2 hc12)] at hx
          exact lt_of_lt_of_le hc1_pos hx.1
      have hcc_pow : ContinuousOn (fun x : ℝ => x ^ (α - 1))
          (Set.uIcc (BinaryGrid.value pWork c.1) (BinaryGrid.value pWork c.2)) := by
        rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff pWork c.1 c.2).2 hc12)]
        refine ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl ?_
        linarith [hx.1, hc1_pos]
      have hcc : ContinuousOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * f x)
          (Set.uIcc (BinaryGrid.value pWork c.1) (BinaryGrid.value pWork c.2)) :=
        (hcc_pow.mul continuous_neg.rexp.continuousOn).mul hcc_f
      exact hcc.intervalIntegrable (μ := volume)
  · have hrad : SInterval.mem pWork ((C * (2 : ℝ) ^ m) * gammaTailMoment (rCut : ℝ) K)
        (SInterval.mul pWork
          (SInterval.mul pWork cI (SInterval.pow pWork (SInterval.ofInt pWork 2) m))
          (gammaTailMomentInterval pWork rCut K)) :=
      SInterval.mem_mul
        (SInterval.mem_mul hC (SInterval.mem_pow (by simpa using SInterval.mem_ofInt pWork 2) m))
        (mem_gammaTailMomentInterval pWork rCut K)
    exact mem_sym_of_abs_le hrad
      (gammaExpectation_tail_le hα_pos hC_nn hR_ge1 hK
        (hf_cont.aestronglyMeasurable measurableSet_Ioi) hbound)

/-- Verified Gamma expectation enclosure `(Γ α)⁻¹ * ∫_{Ioi 0} x^(α-1) * exp(-x) * f(x) dx`
    for `α > 0`, taking a generic `Carrier` evaluator `eval` (certifying smoothness on `[0, ∞)`
    and `IntegrableOn`). -/
def gammaExpectation (p : Nat) (αI cI : SInterval) (m : Nat)
    (eval : (d : Nat) → Carrier [d] → Carrier [d]) : SInterval :=
  let pWork := p + 32
  let jNonneg := eval 0 (Carrier.varBox pWork 0 SInterval.nonnegRay)
  if !αI.isPos || !αI.isBounded || !cI.lo.isNonneg || !cI.isBounded || !jNonneg.smooth then
    SInterval.realLine
  else
    match αI.hi with
    | .finite aHi =>
        let K := ⌈BinaryGrid.toRat pWork aHi⌉.toNat + m
        let n0 := if p ≤ 24 then 12 else 20
        let order := if p ≤ 24 then 10 else 14
        let depth := if p ≤ 24 then 6 else 7
        let rCut := if p ≤ 24 then max 36 (2 * K + 24) else max (p + 20) (2 * K + p + 24)
        let epsGrid := BinaryGrid.scale (p + 29)
        let gEval := fun d (tJet : Carrier [d]) =>
          Carrier.mul pWork [d]
            (Carrier.exp pWork (SInterval.defaultTerms pWork) [d] (Carrier.neg [d] tJet))
            (eval d tJet)
        let jG0 := gEval n0 (Carrier.varBox pWork n0 SInterval.zero)
        let jGCell := gEval (n0 + 1) (Carrier.varBox pWork (n0 + 1) ⟨.finite 0, .finite epsGrid⟩)
        let fMid := fun a b =>
          eval order (Carrier.varBox pWork order (SInterval.mulPow2 (-1) (SInterval.point (a + b))))
        let fCell := fun a b =>
          eval (order + 1) (Carrier.varBox pWork (order + 1) ⟨.finite a, .finite b⟩)
        gammaExpectationWith p n0 order depth rCut epsGrid αI cI m K jG0 jGCell fMid fCell
    | _ => SInterval.realLine

theorem mem_gammaExpectation {p : Nat} {α C : ℝ} {αI cI : SInterval} {m : Nat} {f : ℝ → ℝ}
    {eval : (d : Nat) → Carrier [d] → Carrier [d]}
    (hα : SInterval.mem (p + 32) α αI)
    (hC : SInterval.mem (p + 32) C cI)
    (heval : ∀ d (I : SInterval) (x : ℝ), SInterval.mem (p + 32) x I →
      SoundAt (p + 32) [d] (eval d (Carrier.varBox (p + 32) d I)) (x, ()) (fun q => f q.1))
    (hbound : ∀ x ∈ Set.Ioi (0 : ℝ), |f x| ≤ C * (1 + x) ^ m) :
    SInterval.mem p
      ((Real.Gamma α)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-x) * f x)
      (gammaExpectation p αI cI m eval) := by
  unfold gammaExpectation
  dsimp only
  set pWork := p + 32
  by_cases hbad : (!αI.isPos || !αI.isBounded || !cI.lo.isNonneg || !cI.isBounded ||
      !(eval 0 (Carrier.varBox (p + 32) 0 SInterval.nonnegRay)).smooth) = true
  · erw [hbad]
    simp only [↓reduceIte]
    exact SInterval.mem_realLine p _
  have hbad' : (!αI.isPos || !αI.isBounded || !cI.lo.isNonneg || !cI.isBounded ||
      !(eval 0 (Carrier.varBox (p + 32) 0 SInterval.nonnegRay)).smooth) = false :=
    Bool.eq_false_iff.mpr hbad
  erw [hbad']
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hαBd : αI.isBounded = true := by
    cases h : αI.isBounded <;> simp_all
  have hsm_nn : (eval 0 (Carrier.varBox pWork 0 SInterval.nonnegRay)).smooth = true := by
    by_contra hneg
    have hf : (eval 0 (Carrier.varBox pWork 0 SInterval.nonnegRay)).smooth = false :=
      Bool.eq_false_iff.mpr hneg
    exact hbad (by simp [pWork, hf])
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    intro x hx
    have hmem : SInterval.mem pWork x SInterval.nonnegRay := by
      constructor <;> simp [SInterval.nonnegRay, BinaryGrid.value_zero]
      exact_mod_cast (Set.mem_Ioi.mp hx).le
    have hc := ((heval 0 SInterval.nonnegRay x hmem).2 hsm_nn).1
    exact (ContinuousAt.comp (f := fun t : ℝ => ((t, ()) : DomPoint [0])) hc
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  cases hα_hi : αI.hi with
  | negInf =>
      exfalso
      rcases αI with ⟨alo, ahi⟩
      simp only at hα_hi
      rw [hα_hi] at hαBd
      cases alo <;> simp [SInterval.isBounded] at hαBd
  | posInf =>
      exfalso
      rcases αI with ⟨alo, ahi⟩
      simp only at hα_hi
      rw [hα_hi] at hαBd
      cases alo <;> simp [SInterval.isBounded] at hαBd
  | finite aHi =>
      dsimp only
      have hK : α + (m : ℝ) - 1 ≤
          ((⌈BinaryGrid.toRat pWork aHi⌉.toNat + m : ℕ) : ℝ) := by
        have h1 : α ≤ BinaryGrid.value pWork aHi := by
          have h := hα.2
          rw [hα_hi, EBound.toEReal_finite, EReal.coe_le_coe_iff] at h
          exact h
        have h2 : BinaryGrid.value pWork aHi = (BinaryGrid.toRat pWork aHi : ℝ) :=
          (BinaryGrid.cast_toRat pWork aHi).symm
        have h3 : (BinaryGrid.toRat pWork aHi : ℝ) ≤ (⌈BinaryGrid.toRat pWork aHi⌉ : ℝ) := by
          exact_mod_cast Int.le_ceil (BinaryGrid.toRat pWork aHi)
        have h4 : (⌈BinaryGrid.toRat pWork aHi⌉ : ℝ) ≤ (⌈BinaryGrid.toRat pWork aHi⌉.toNat : ℝ) := by
          exact_mod_cast Int.self_le_toNat ⌈BinaryGrid.toRat pWork aHi⌉
        push_cast
        linarith
      refine mem_gammaExpectationWith hα hC hK hf_cont hbound ?_ ?_ ?_ ?_
      · have hzero : SInterval.mem pWork 0 SInterval.zero := by simp [SInterval.mem_zero_iff]
        exact Carrier.soundAt_mul
          (Carrier.soundAt_exp (terms := SInterval.defaultTerms pWork)
            (Carrier.soundAt_neg (Carrier.soundAt_varBox (if p ≤ 24 then 12 else 20) hzero)))
          (heval (if p ≤ 24 then 12 else 20) SInterval.zero 0 hzero)
      · intro x hx
        have hmem : SInterval.mem pWork x ⟨.finite 0, .finite (BinaryGrid.scale (p + 29))⟩ := by
          refine ⟨by simpa [EBound.toEReal_finite, BinaryGrid.value_zero] using hx.1,
            by simpa [EBound.toEReal_finite] using hx.2⟩
        exact Carrier.soundAt_mul
          (Carrier.soundAt_exp (terms := SInterval.defaultTerms pWork)
            (Carrier.soundAt_neg (Carrier.soundAt_varBox _ hmem)))
          (heval _ ⟨.finite 0, .finite (BinaryGrid.scale (p + 29))⟩ x hmem)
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

theorem integrableOn_of_gammaExpectation {p : Nat} {α C : ℝ} {αI cI : SInterval} {m : Nat}
    {f : ℝ → ℝ} {eval : (d : Nat) → Carrier [d] → Carrier [d]}
    (hα : SInterval.mem (p + 32) α αI) (hαPos : αI.isPos = true)
    (hC : SInterval.mem (p + 32) C cI) (hCNn : cI.lo.isNonneg = true)
    (heval : ∀ d (I : SInterval) (x : ℝ), SInterval.mem (p + 32) x I →
      SoundAt (p + 32) [d] (eval d (Carrier.varBox (p + 32) d I)) (x, ()) (fun q => f q.1))
    (hsm : (eval 0 (Carrier.varBox (p + 32) 0 SInterval.nonnegRay)).smooth = true)
    (hbound : ∀ x ∈ Set.Ioi (0 : ℝ), |f x| ≤ C * (1 + x) ^ m) :
    IntegrableOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * f x) (Set.Ioi 0) := by
  have hf_cont : ContinuousOn f (Set.Ioi 0) := fun x hx => by
    have hmem : SInterval.mem (p + 32) x SInterval.nonnegRay := by
      constructor <;> simp [SInterval.nonnegRay, BinaryGrid.value_zero]
      exact_mod_cast (Set.mem_Ioi.mp hx).le
    have hc := ((heval 0 SInterval.nonnegRay x hmem).2 hsm).1
    exact (ContinuousAt.comp (f := fun t : ℝ => ((t, ()) : DomPoint [0])) hc
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  exact integrableOn_gamma_of_continuousOn
    (SInterval.pos_of_isPos hαPos hα) (SInterval.nonneg_of_isNonneg hCNn hC) hf_cont hbound


end Smooth.Probability
