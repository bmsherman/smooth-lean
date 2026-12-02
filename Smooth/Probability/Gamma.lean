module

public import Smooth.Probability.Erf
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Verified Gamma and Log-Gamma Functions (`Smooth.Probability.Gamma`)

Verified enclosures of `Real.Gamma` and `Real.log (Real.Gamma x)` on `(0, ∞)` using
three-region recurrence/Stirling/quadrature decomposition.
-/

namespace Smooth.Probability

open Smooth
open Smooth.Integral
open FloatLib.Numerics.Interval
open MeasureTheory
open scoped Nat Topology

/-! ### 1C. Gamma Function `gammaFn` and `logGamma` on `(0, ∞)` -/

theorem Gamma_two : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 from by norm_num, Real.Gamma_add_one one_ne_zero, one_mul,
    Real.Gamma_one]

theorem Gamma_le_one_on_Icc_one_two {x : ℝ} (hx : x ∈ Set.Icc 1 2) : Real.Gamma x ≤ 1 := by
  have hx' : x = (2 - x) * 1 + (x - 1) * 2 := by ring
  have hconv := Real.convexOn_Gamma.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by linarith [hx.2] : 0 ≤ 2 - x)
    (by linarith [hx.1] : 0 ≤ x - 1) (by ring : (2 - x) + (x - 1) = 1)
  rw [smul_eq_mul, smul_eq_mul, ← hx', smul_eq_mul, smul_eq_mul, Real.Gamma_one, Gamma_two] at hconv
  linarith

theorem Gamma_monotoneOn_Ici_two : MonotoneOn Real.Gamma (Set.Ici 2) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  have hslope := (convexOn_iff_slope_mono_adjacent.mp Real.convexOn_Gamma).2
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_two hx
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le hxpos hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | h2x
  · have h := hslope (x := 1) (y := 2) (z := y)
      (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hypos (by norm_num) hlt
    simp only [Real.Gamma_one, Gamma_two, sub_self, zero_div] at h
    have hnum : 0 ≤ Real.Gamma y - 1 := by
      rwa [le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at h
    linarith [Gamma_two]
  · have h1 := hslope (x := 1) (y := 2) (z := x)
      (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hxpos (by norm_num) h2x
    have h2 := hslope (x := 2) (y := x) (z := y)
      (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) hypos h2x hlt
    have h1_rhs : 0 ≤ (Real.Gamma x - Real.Gamma 2) / (x - 2) := by
      have heq : (Real.Gamma 2 - Real.Gamma 1) / (2 - 1) = 0 := by
        rw [Real.Gamma_one, Gamma_two]; norm_num
      linarith [heq, h1]
    have h12 : 0 ≤ (Real.Gamma y - Real.Gamma x) / (y - x) := h1_rhs.trans h2
    have hnum : 0 ≤ Real.Gamma y - Real.Gamma x := by
      rwa [le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at h12
    linarith

theorem Gamma_antitoneOn_Ioc_zero_one : AntitoneOn Real.Gamma (Set.Ioc 0 1) := by
  have h32 : Real.Gamma (3 / 2) < 1 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 from by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    have hsqrt : Real.sqrt Real.pi < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_four]
    linarith
  have hslope_neg : (Real.Gamma (3 / 2) - Real.Gamma 1) / (3 / 2 - 1) < 0 := by
    rw [Real.Gamma_one]
    exact div_neg_of_neg_of_pos (sub_neg.mpr h32) (by norm_num)
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  have hslope := (convexOn_iff_slope_mono_adjacent.mp Real.convexOn_Gamma).2
  rcases eq_or_lt_of_le (Set.mem_Ioc.mp hy).2 with hy1 | hy1
  · subst hy1
    have h := hslope (x := x) (y := 1) (z := 3 / 2)
      (Set.mem_Ioc.mp hx).1 (by norm_num : (3 / 2 : ℝ) ∈ Set.Ioi 0) hlt (by norm_num)
    have hneg : (Real.Gamma 1 - Real.Gamma x) / (1 - x) < 0 := h.trans_lt hslope_neg
    have hnum : Real.Gamma 1 - Real.Gamma x < 0 :=
      (div_neg_iff.mp hneg).elim (fun ⟨_, hb⟩ => absurd (sub_pos.mpr hlt) hb.not_gt)
        (fun ⟨ha, _⟩ => ha)
    linarith
  · have h1 := hslope (x := x) (y := y) (z := 1)
      (Set.mem_Ioc.mp hx).1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hlt hy1
    have h2 := hslope (x := y) (y := 1) (z := 3 / 2)
      (Set.mem_Ioc.mp hy).1 (by norm_num : (3 / 2 : ℝ) ∈ Set.Ioi 0) hy1 (by norm_num)
    have hneg : (Real.Gamma y - Real.Gamma x) / (y - x) < 0 := (h1.trans h2).trans_lt hslope_neg
    have hnum : Real.Gamma y - Real.Gamma x < 0 :=
      (div_neg_iff.mp hneg).elim (fun ⟨_, hb⟩ => absurd (sub_pos.mpr hlt) hb.not_gt)
        (fun ⟨ha, _⟩ => ha)
    linarith

theorem Gamma_shift_nat_add {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + k) = (∏ j ∈ Finset.range k, (x + j)) * Real.Gamma x := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hxk : x + k ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hxk, ih,
        Finset.prod_range_succ]
      ring

theorem log_Gamma_shift_nat_add {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.log (Real.Gamma (x + k)) =
      (∑ j ∈ Finset.range k, Real.log (x + j)) + Real.log (Real.Gamma x) := by
  rw [Gamma_shift_nat_add hx k, Real.log_mul, Real.log_prod]
  · intro j _; positivity
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  · exact (Real.Gamma_pos_of_pos hx).ne'

/-- Analytic `exp(-t)` Taylor integral on `(0, ε]` against `t^(α - 1)`:
    `∫ t in 0..ε, exp (-t) * t ^ (α - 1)` for `α > 0` and `0 < ε`. -/
theorem gammaSmall_taylor_bound {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (N : ℕ) :
    |(∫ t in Set.Ioc (0 : ℝ) ε, Real.exp (-t) * t ^ (α - 1)) -
        ∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ k / (k.factorial : ℝ) * (ε ^ (α + k) / (α + k))| ≤
      ε ^ (α + N) / ((N.factorial : ℝ) * (α + N)) := by
  have hint_full : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (α - 1)) (Set.Ioc 0 ε) :=
    (Real.GammaIntegral_convergent hα).mono_set Set.Ioc_subset_Ioi_self
  have hterm : ∀ k : ℕ,
      (∫ t in Set.Ioc (0 : ℝ) ε, ((-t) ^ k / (k.factorial : ℝ)) * t ^ (α - 1)) =
        (-1 : ℝ) ^ k / (k.factorial : ℝ) * (ε ^ (α + k) / (α + k)) := by
    intro k
    have hfun : ∀ t ∈ Set.Ioc (0 : ℝ) ε,
        ((-t) ^ k / (k.factorial : ℝ)) * t ^ (α - 1) =
          ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ (α + k - 1) := by
      intro t ht
      have htpos : 0 < t := ht.1
      have hpow : (-t) ^ k = (-1 : ℝ) ^ k * t ^ (k : ℝ) := by
        rw [neg_eq_neg_one_mul, mul_pow, Real.rpow_natCast]
      have hr : t ^ (k : ℝ) * t ^ (α - 1) = t ^ (α + k - 1) := by
        rw [← Real.rpow_add htpos]
        congr 1
        ring
      calc ((-t) ^ k / (k.factorial : ℝ)) * t ^ (α - 1)
          = ((-1 : ℝ) ^ k * t ^ (k : ℝ) / (k.factorial : ℝ)) * t ^ (α - 1) := by rw [hpow]
        _ = ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (t ^ (k : ℝ) * t ^ (α - 1)) := by ring
        _ = ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ (α + k - 1) := by rw [hr]
    rw [setIntegral_congr_fun measurableSet_Ioc hfun, integral_const_mul,
      ← intervalIntegral.integral_of_le hε.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α + k - 1))]
    have hpos_exp : 0 < α + k := by positivity
    rw [show α + k - 1 + 1 = α + k by ring, Real.zero_rpow hpos_exp.ne', sub_zero]
  have hint_term : ∀ k : ℕ,
      IntegrableOn (fun t : ℝ => ((-t) ^ k / (k.factorial : ℝ)) * t ^ (α - 1)) (Set.Ioc 0 ε) := by
    intro k
    have hint_r : IntegrableOn (fun t : ℝ => ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ (α + k - 1))
        (Set.Ioc 0 ε) := by
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α + k - 1))).const_mul _
    refine hint_r.congr_fun (fun t ht => ?_) measurableSet_Ioc
    have htpos : 0 < t := ht.1
    have hpow : (-t) ^ k = (-1 : ℝ) ^ k * t ^ (k : ℝ) := by
      rw [neg_eq_neg_one_mul, mul_pow, Real.rpow_natCast]
    have hr : t ^ (k : ℝ) * t ^ (α - 1) = t ^ (α + k - 1) := by
      rw [← Real.rpow_add htpos]; congr 1; ring
    calc ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ (α + k - 1)
        = ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (t ^ (k : ℝ) * t ^ (α - 1)) := by rw [hr]
      _ = ((-1 : ℝ) ^ k * t ^ (k : ℝ) / (k.factorial : ℝ)) * t ^ (α - 1) := by ring
      _ = ((-t) ^ k / (k.factorial : ℝ)) * t ^ (α - 1) := by rw [← hpow]
  have hint_prefix : ∀ M : ℕ, IntegrableOn (fun t : ℝ =>
      ∑ k ∈ Finset.range M, ((-t) ^ k / (k.factorial : ℝ)) * t ^ (α - 1)) (Set.Ioc 0 ε) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
        have hsum_eq : (fun t : ℝ =>
            ∑ k ∈ Finset.range (M + 1), ((-t) ^ k / (k.factorial : ℝ)) * t ^ (α - 1)) =
            (fun t : ℝ => (∑ k ∈ Finset.range M, ((-t) ^ k / (k.factorial : ℝ)) * t ^ (α - 1)) +
              ((-t) ^ M / (M.factorial : ℝ)) * t ^ (α - 1)) := by
          ext t; exact Finset.sum_range_succ _ M
        rw [hsum_eq]
        exact ih.add (hint_term M)
  have hsum_int : (∫ t in Set.Ioc (0 : ℝ) ε,
      ∑ k ∈ Finset.range N, ((-t) ^ k / (k.factorial : ℝ)) * t ^ (α - 1)) =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (k.factorial : ℝ) * (ε ^ (α + k) / (α + k)) := by
    induction N with
    | zero => simp
    | succ N ih =>
        have hsum_eq : (fun t : ℝ =>
            ∑ k ∈ Finset.range (N + 1), ((-t) ^ k / (k.factorial : ℝ)) * t ^ (α - 1)) =
            (fun t : ℝ => (∑ k ∈ Finset.range N, ((-t) ^ k / (k.factorial : ℝ)) * t ^ (α - 1)) +
              ((-t) ^ N / (N.factorial : ℝ)) * t ^ (α - 1)) := by
          ext t; exact Finset.sum_range_succ _ N
        rw [hsum_eq, integral_add (hint_prefix N) (hint_term N), Finset.sum_range_succ, ih, hterm N]
  have hint_sum : IntegrableOn (fun t : ℝ =>
      ∑ k ∈ Finset.range N, ((-t) ^ k / (k.factorial : ℝ)) * t ^ (α - 1)) (Set.Ioc 0 ε) :=
    hint_prefix N
  have hdiff : (∫ t in Set.Ioc (0 : ℝ) ε, Real.exp (-t) * t ^ (α - 1)) -
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (k.factorial : ℝ) * (ε ^ (α + k) / (α + k)) =
      ∫ t in Set.Ioc (0 : ℝ) ε, expNegResidual N t * t ^ (α - 1) := by
    rw [← hsum_int, ← integral_sub hint_full hint_sum]
    congr 1; ext t
    unfold expNegResidual
    rw [sub_mul, Finset.sum_mul]
  rw [hdiff]
  have hint_bound : IntegrableOn (fun t : ℝ => t ^ (α + N - 1) / (N.factorial : ℝ)) (Set.Ioc 0 ε) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α + N - 1))).div_const _
  have hle_norm : ‖∫ t in Set.Ioc (0 : ℝ) ε, expNegResidual N t * t ^ (α - 1)‖ ≤
      ∫ t in Set.Ioc (0 : ℝ) ε, t ^ (α + N - 1) / (N.factorial : ℝ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    apply setIntegral_mono_on ((hint_full.sub hint_sum).congr_fun (fun t _ => by
      simp only [Pi.sub_apply]; unfold expNegResidual; rw [sub_mul, Finset.sum_mul]) measurableSet_Ioc).norm
      hint_bound measurableSet_Ioc
    intro t ht
    have htpos : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg htpos.le _)]
    have hres := (expNegResidual_sign_and_abs (N := N) htpos.le).2
    calc |expNegResidual N t| * t ^ (α - 1)
        ≤ (t ^ N / (N.factorial : ℝ)) * t ^ (α - 1) :=
          mul_le_mul_of_nonneg_right hres (Real.rpow_nonneg htpos.le _)
      _ = t ^ (α + N - 1) / (N.factorial : ℝ) := by
          rw [← Real.rpow_natCast t N, div_mul_eq_mul_div, ← Real.rpow_add htpos]
          congr 2; ring
  have hbound_val : (∫ t in Set.Ioc (0 : ℝ) ε, t ^ (α + N - 1) / (N.factorial : ℝ)) =
      ε ^ (α + N) / ((N.factorial : ℝ) * (α + N)) := by
    rw [integral_div, ← intervalIntegral.integral_of_le hε.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α + N - 1))]
    have hpos_exp : 0 < α + N := by positivity
    rw [show α + N - 1 + 1 = α + N by ring, Real.zero_rpow hpos_exp.ne', sub_zero, div_div]
    ring
  simpa only [Real.norm_eq_abs] using hle_norm.trans_eq hbound_val

/-- Tail integral `∫ t in Ioi R, t ^ k * exp (-t)` recurrence (`R ≥ 0`). -/
noncomputable def gammaTailMoment (R : ℝ) : ℕ → ℝ
  | 0 => Real.exp (-R)
  | k + 1 => R ^ (k + 1) * Real.exp (-R) + ((k + 1 : ℕ) : ℝ) * gammaTailMoment R k

theorem gammaTailMoment_nonneg {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 ≤ gammaTailMoment R k := by
  induction k with
  | zero => exact (Real.exp_pos _).le
  | succ k ih =>
      unfold gammaTailMoment
      positivity

theorem integral_Ioi_pow_mul_exp_neg_eq {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    (∫ t in Set.Ioi R, t ^ k * Real.exp (-t)) = gammaTailMoment R k := by
  induction k with
  | zero =>
      simp only [pow_zero, one_mul, gammaTailMoment]
      exact integral_exp_neg_Ioi R
  | succ k ih =>
      have hint_k : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-t)) (Set.Ioi R) := by
        have h := (Real.GammaIntegral_convergent (s := ((k : ℝ) + 1)) (by positivity)).mono_set
          (Set.Ioi_subset_Ioi hR)
        refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have heq : ((k : ℝ) + 1) - 1 = (k : ℕ) := by ring
        dsimp only
        rw [heq, Real.rpow_natCast, mul_comm]
      have hint_succ : IntegrableOn (fun t : ℝ => t ^ (k + 1) * Real.exp (-t)) (Set.Ioi R) := by
        have h := (Real.GammaIntegral_convergent (s := ((k + 1 : ℕ) : ℝ) + 1) (by positivity)).mono_set
          (Set.Ioi_subset_Ioi hR)
        refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have heq : (((k + 1 : ℕ) : ℝ) + 1) - 1 = ((k + 1 : ℕ) : ℝ) := by ring
        dsimp only
        rw [heq, Real.rpow_natCast, mul_comm]
      have hderiv : ∀ t ∈ Set.Ici R,
          HasDerivAt (fun u : ℝ => -(u ^ (k + 1) * Real.exp (-u)))
            (t ^ (k + 1) * Real.exp (-t) - ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-t))) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
          simpa using hasDerivAt_pow (k + 1) t
        have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        have hm := (h1.mul h2).neg
        convert hm using 1
        ring
      have htend : Filter.Tendsto (fun u : ℝ => -(u ^ (k + 1) * Real.exp (-u))) Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun u : ℝ => u ^ ((k + 1 : ℕ) : ℝ) * Real.exp (-1 * u))
            Filter.atTop (𝓝 0) :=
          tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k + 1 : ℕ) : ℝ) 1 zero_lt_one
        have heq : (fun u : ℝ => -(u ^ (k + 1) * Real.exp (-u))) =ᶠ[Filter.atTop]
            (fun u : ℝ => -(u ^ ((k + 1 : ℕ) : ℝ) * Real.exp (-1 * u))) := by
          filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
          rw [Real.rpow_natCast, neg_one_mul]
        exact Filter.Tendsto.congr' heq.symm (by simpa using h1.neg)
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
        (hint_succ.sub (hint_k.const_mul ((k + 1 : ℕ) : ℝ))) htend
      rw [integral_sub hint_succ (hint_k.const_mul _), integral_const_mul, ih] at hftc
      unfold gammaTailMoment
      linarith

/-- Recursive partial sum for `∫ t in 0..1, exp (-t) * t ^ (x - 1)`. -/
def gamma01Rec (pWork : Nat) (xI : SInterval) : Nat → SInterval × SInterval
  | 0 => (SInterval.zero, SInterval.ofInt pWork 1)
  | k + 1 =>
      let (acc, invF) := gamma01Rec pWork xI k
      let term := SInterval.div pWork invF (SInterval.add xI (SInterval.ofInt pWork (k : Int)))
      let signed := if k % 2 = 0 then term else SInterval.neg term
      let acc' := SInterval.add acc signed
      let invF' := SInterval.div pWork invF (SInterval.ofInt pWork ((k + 1 : Nat) : Int))
      (acc', invF')

private theorem mem_gamma01Rec (pWork N : Nat) {x : ℝ} {xI : SInterval}
    (hx : SInterval.mem pWork x xI) :
    SInterval.mem pWork
      (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (k.factorial : ℝ) * (1 / (x + k)))
      (gamma01Rec pWork xI N).1 ∧
    SInterval.mem pWork (1 / (N.factorial : ℝ)) (gamma01Rec pWork xI N).2 := by
  induction N with
  | zero =>
      simp only [gamma01Rec, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
        Nat.cast_one, div_one]
      exact ⟨by simp [SInterval.mem_zero_iff], by simpa using SInterval.mem_ofInt pWork 1⟩
  | succ k ih =>
      unfold gamma01Rec
      dsimp only
      rcases ih with ⟨ihAcc, ihF⟩
      have hden : SInterval.mem pWork (x + k) (SInterval.add xI (SInterval.ofInt pWork (k : Int))) :=
        SInterval.mem_add hx (by simpa using SInterval.mem_ofInt pWork (k : Int))
      have hterm := SInterval.mem_div ihF hden
      have hsigned : SInterval.mem pWork
          ((-1 : ℝ) ^ k / (k.factorial : ℝ) * (1 / (x + k)))
          (if k % 2 = 0 then
            SInterval.div pWork (gamma01Rec pWork xI k).2
              (SInterval.add xI (SInterval.ofInt pWork (k : Int)))
           else
            SInterval.neg (SInterval.div pWork (gamma01Rec pWork xI k).2
              (SInterval.add xI (SInterval.ofInt pWork (k : Int))))) := by
        by_cases hev : k % 2 = 0
        · simp only [hev, ↓reduceIte]
          have hpow1 : (-1 : ℝ) ^ k = 1 := (Nat.even_iff.mpr hev).neg_one_pow
          simpa [hpow1, div_eq_mul_inv] using hterm
        · simp only [hev, ↓reduceIte]
          have hpow1 : (-1 : ℝ) ^ k = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
          have hneg := SInterval.mem_neg hterm
          simpa [hpow1, div_eq_mul_inv, neg_mul] using hneg
      have hacc := SInterval.mem_add ihAcc hsigned
      rw [← Finset.sum_range_succ] at hacc
      refine ⟨hacc, ?_⟩
      have hk1 : SInterval.mem pWork ((k + 1 : Nat) : ℝ)
          (SInterval.ofInt pWork ((k + 1 : Nat) : Int)) := by
        simpa using SInterval.mem_ofInt pWork ((k + 1 : Nat) : Int)
      have hnext := SInterval.mem_div ihF hk1
      have heq : (1 / (k.factorial : ℝ)) / ((k + 1 : Nat) : ℝ) = 1 / ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, div_div, mul_comm]
      rwa [heq] at hnext

/-- Enclosure of `∫ t in 0..1, exp(-t) * t^(x-1)` for `x ∈ xI ⊆ [1, 2]`. -/
def gamma01Encl (pWork N : Nat) (xI : SInterval) : SInterval :=
  let (acc, invF) := gamma01Rec pWork xI N
  let rem := SInterval.div pWork invF (SInterval.add xI (SInterval.ofInt pWork (N : Int)))
  SInterval.add acc (SInterval.union rem (SInterval.neg rem))

theorem mem_gamma01Encl (pWork N : Nat) {x : ℝ} {xI : SInterval}
    (hxpos : 0 < x) (hx : SInterval.mem pWork x xI) :
    SInterval.mem pWork (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1))
      (gamma01Encl pWork N xI) := by
  have hrec := mem_gamma01Rec pWork N hx
  have hden : SInterval.mem pWork (x + N) (SInterval.add xI (SInterval.ofInt pWork (N : Int))) :=
    SInterval.mem_add hx (by simpa using SInterval.mem_ofInt pWork (N : Int))
  have hrem : SInterval.mem pWork (1 / ((N.factorial : ℝ) * (x + N)))
      (SInterval.div pWork (gamma01Rec pWork xI N).2
        (SInterval.add xI (SInterval.ofInt pWork (N : Int)))) := by
    have hd := SInterval.mem_div hrec.2 hden
    rwa [div_div] at hd
  have htb := gammaSmall_taylor_bound hxpos zero_lt_one N
  simp only [Real.one_rpow, one_div] at htb
  have hdiff_bound : |(∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1)) -
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (k.factorial : ℝ) * (1 / (x + k))| ≤
      1 / ((N.factorial : ℝ) * (x + N)) := by
    simpa [one_div] using htb
  have herr := mem_sym_of_abs_le hrem hdiff_bound
  have hadd := SInterval.mem_add hrec.1 herr
  have heq : (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (k.factorial : ℝ) * (1 / (x + k))) +
      ((∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1)) -
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (k.factorial : ℝ) * (1 / (x + k))) =
      ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1) := by ring
  rw [heq] at hadd
  exact hadd

/-- Jet evaluator for the Euler gamma integrand `t ↦ exp(-t) * t^(x-1)`. -/
def gammaIntegrandJet (pWork terms d : Nat) (xI : SInterval) (tJet : Carrier [d]) :
    Carrier [d] :=
  let expNegT := Carrier.exp pWork terms [d] (Carrier.neg [d] tJet)
  let xMinusOne := Carrier.ofSInterval [d] (SInterval.sub xI (SInterval.ofInt pWork 1))
  let tPow := Carrier.positivePowWithTerms pWork terms [d] tJet xMinusOne
  Carrier.mul pWork [d] expNegT tPow

theorem soundAt_gammaIntegrandJet {pWork terms d : Nat} {x : ℝ} {xI : SInterval}
    {tJet : Carrier [d]} {t₀ : ℝ}
    (hx : SInterval.mem pWork x xI)
    (ht : SoundAt pWork [d] tJet (t₀, ()) (fun q => q.1)) :
    SoundAt pWork [d] (gammaIntegrandJet pWork terms d xI tJet) (t₀, ())
      (fun q => Real.exp (-q.1) * q.1 ^ (x - 1)) := by
  unfold gammaIntegrandJet
  have hexp := Carrier.soundAt_exp (terms := terms) (Carrier.soundAt_neg ht)
  have hx1 : SoundAt pWork [d]
      (Carrier.ofSInterval [d] (SInterval.sub xI (SInterval.ofInt pWork 1)))
      ((t₀, ()) : DomPoint [d]) (fun _ => x - 1) :=
    Carrier.soundAt_ofSInterval (s := [d])
      (SInterval.mem_sub hx (by simpa using SInterval.mem_ofInt pWork 1)) (t₀, ())
  have hpow := Carrier.soundAt_positivePowWithTerms (terms := terms) ht hx1
  exact Carrier.soundAt_mul hexp hpow

/-- Midpoint jet for `gammaMidEncl`. -/
def gammaMidJet (pWork terms order : Nat) (xI : SInterval) (a b : Int) : Carrier [order] :=
  gammaIntegrandJet pWork terms order xI
    (Carrier.varBox pWork order (SInterval.mulPow2 (-1) (SInterval.point (a + b))))

/-- Cell jet for `gammaMidEncl`. -/
def gammaCellJet (pWork terms order : Nat) (xI : SInterval) (a b : Int) : Carrier [order + 1] :=
  gammaIntegrandJet pWork terms (order + 1) xI
    (Carrier.varBox pWork (order + 1) ⟨.finite a, .finite b⟩)

/-- Enclosure of `∫ t in 1..R, exp(-t) * t^(x-1)` via Taylor quadrature. -/
def gammaMidEncl (pWork terms order depth R : Nat) (xI : SInterval) : SInterval :=
  let s := BinaryGrid.scale pWork
  let cells := uniformPartition depth s ((R : Int) * s)
  sumTaylorCells pWork order (gammaMidJet pWork terms order xI)
    (gammaCellJet pWork terms order xI) cells

theorem mem_gammaMidEncl {pWork terms order depth R : Nat} (hR : 1 ≤ R)
    {x : ℝ} {xI : SInterval} (hx : SInterval.mem pWork x xI) :
    SInterval.mem pWork (∫ t in Set.Ioc (1 : ℝ) (R : ℝ), Real.exp (-t) * t ^ (x - 1))
      (gammaMidEncl pWork terms order depth R xI) := by
  have h1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  rw [← intervalIntegral.integral_of_le h1R]
  set s := BinaryGrid.scale pWork
  have hspos : 0 < s := BinaryGrid.scale_pos pWork
  have hle : s ≤ (R : Int) * s := by nlinarith
  have hpart := isValidPartition_uniformPartition depth hle
  have hval1 : BinaryGrid.value pWork s = 1 := BinaryGrid.value_scale pWork
  have hvalR : BinaryGrid.value pWork ((R : Int) * s) = (R : ℝ) := by
    simp [BinaryGrid.value, s]
    rw [mul_div_assoc, div_self (by exact_mod_cast hspos.ne'), mul_one]
  unfold gammaMidEncl
  dsimp only
  change SInterval.mem pWork (∫ t in (1 : ℝ)..(R : ℝ), Real.exp (-t) * t ^ (x - 1))
    (sumTaylorCells pWork order (gammaMidJet pWork terms order xI)
      (gammaCellJet pWork terms order xI) (uniformPartition depth s ((R : Int) * s)))
  have hgoal : (∫ t in (1 : ℝ)..(R : ℝ), Real.exp (-t) * t ^ (x - 1)) =
      ∫ t in (BinaryGrid.value pWork s)..(BinaryGrid.value pWork ((R : Int) * s)),
        Real.exp (-t) * t ^ (x - 1) := by
    rw [hval1, hvalR]
  rw [hgoal]
  refine mem_sumTaylorCells hpart ?_ ?_ ?_
  · intro c hc
    have hmid_mem : SInterval.mem pWork ((BinaryGrid.value pWork c.1 + BinaryGrid.value pWork c.2) / 2)
        (SInterval.mulPow2 (-1) (SInterval.point (c.1 + c.2))) := by
      have hm := SInterval.mem_mulPow2 (p := pWork) (-1 : Int)
        (x := BinaryGrid.value pWork (c.1 + c.2))
        (I := SInterval.point (c.1 + c.2))
        (by rw [SInterval.mem_point_iff])
      have heq : BinaryGrid.value pWork (c.1 + c.2) * (2 : ℝ) ^ (-1 : Int) =
          (BinaryGrid.value pWork c.1 + BinaryGrid.value pWork c.2) / 2 := by
        rw [BinaryGrid.value_add, show (2 : ℝ) ^ (-1 : Int) = 2⁻¹ by norm_num]
        ring
      rwa [heq] at hm
    dsimp only [gammaMidJet]
    exact soundAt_gammaIntegrandJet (terms := terms) hx (Carrier.soundAt_varBox order hmid_mem)
  · intro c hc t ht
    have hmem : SInterval.mem pWork t ⟨.finite c.1, .finite c.2⟩ :=
      ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.1,
       by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.2⟩
    dsimp only [gammaCellJet]
    exact soundAt_gammaIntegrandJet (terms := terms) hx (Carrier.soundAt_varBox (order + 1) hmem)
  · intro c hc
    obtain ⟨hc1, hc12, _⟩ := mem_uniformPartition_bounds depth hle c hc
    have hc1R : 1 ≤ BinaryGrid.value pWork c.1 := by
      rw [← hval1, BinaryGrid.value_le_value_iff]
      exact hc1
    have hcc : ContinuousOn (fun t : ℝ => Real.exp (-t) * t ^ (x - 1))
        (Set.uIcc (BinaryGrid.value pWork c.1) (BinaryGrid.value pWork c.2)) := by
      rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff pWork c.1 c.2).2 hc12)]
      refine ContinuousOn.mul (continuous_neg.rexp.continuousOn) ?_
      refine ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_
      linarith [ht.1, hc1R]
    exact hcc.intervalIntegrable (μ := volume)

/-- Exponential tail upper bound `[0, (R + 1) * exp (-R)]` for `∫ t in Ioi R, exp(-t) * t^(x-1)`
    when `1 ≤ x ≤ 2` and `1 ≤ R`. -/
def gammaTailUpper (pWork R : Nat) : SInterval :=
  let b := SInterval.mul pWork (SInterval.ofInt pWork (R + 1))
    (SInterval.exp pWork (SInterval.defaultTerms pWork) (SInterval.ofInt pWork (-(R : Int))))
  ⟨.finite 0, b.hi⟩

theorem mem_gammaTailUpper {pWork R : Nat} (hR : 1 ≤ R) {x : ℝ} (hx : x ∈ Set.Icc 1 2) :
    SInterval.mem pWork (∫ t in Set.Ioi (R : ℝ), Real.exp (-t) * t ^ (x - 1))
      (gammaTailUpper pWork R) := by
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := by linarith
  have hint_full : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x - 1)) (Set.Ioi (R : ℝ)) :=
    (Real.GammaIntegral_convergent (by linarith [hx.1] : 0 < x)).mono_set (Set.Ioi_subset_Ioi hR_nn)
  have hint_upper : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi (R : ℝ)) := by
    have h := (Real.GammaIntegral_convergent (s := 2) (by norm_num)).mono_set
      (Set.Ioi_subset_Ioi hR_nn)
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  have hnn : 0 ≤ ∫ t in Set.Ioi (R : ℝ), Real.exp (-t) * t ^ (x - 1) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt hR_nn (Set.mem_Ioi.mp ht)
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
  have hle : (∫ t in Set.Ioi (R : ℝ), Real.exp (-t) * t ^ (x - 1)) ≤
      ((R : ℝ) + 1) * Real.exp (-(R : ℝ)) := by
    have hmono : (∫ t in Set.Ioi (R : ℝ), Real.exp (-t) * t ^ (x - 1)) ≤
        ∫ t in Set.Ioi (R : ℝ), t * Real.exp (-t) := by
      apply setIntegral_mono_on hint_full hint_upper measurableSet_Ioi
      intro t ht
      have ht1 : 1 ≤ t := hR_ge1.trans (Set.mem_Ioi.mp ht).le
      have hpow : t ^ (x - 1) ≤ t ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hx.2])
      rw [Real.rpow_one] at hpow
      rw [mul_comm t (Real.exp (-t))]
      exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    have heq : (∫ t in Set.Ioi (R : ℝ), t * Real.exp (-t)) =
        ((R : ℝ) + 1) * Real.exp (-(R : ℝ)) := by
      have h1 := integral_Ioi_pow_mul_exp_neg_eq hR_nn 1
      simp only [gammaTailMoment, pow_one] at h1
      rw [h1]
      ring
    exact hmono.trans_eq heq
  have hb1 : SInterval.mem pWork ((R : ℝ) + 1) (SInterval.ofInt pWork (R + 1)) := by
    have h := SInterval.mem_ofInt pWork (R + 1)
    push_cast at h
    exact h
  have hb2 : SInterval.mem pWork (Real.exp (-(R : ℝ)))
      (SInterval.exp pWork (SInterval.defaultTerms pWork) (SInterval.ofInt pWork (-(R : Int)))) := by
    refine SInterval.mem_exp (terms := SInterval.defaultTerms pWork) ?_
    have h := SInterval.mem_ofInt pWork (-(R : Int))
    push_cast at h
    exact h
  have hb := SInterval.mem_mul hb1 hb2
  have hle_ereal : (((∫ t in Set.Ioi (R : ℝ), Real.exp (-t) * t ^ (x - 1) : ℝ)) : EReal) ≤
      ((((R : ℝ) + 1) * Real.exp (-(R : ℝ)) : ℝ) : EReal) := by
    exact_mod_cast hle
  have hhi : (((∫ t in Set.Ioi (R : ℝ), Real.exp (-t) * t ^ (x - 1) : ℝ)) : EReal) ≤
      (SInterval.mul pWork (SInterval.ofInt pWork (R + 1))
        (SInterval.exp pWork (SInterval.defaultTerms pWork) (SInterval.ofInt pWork (-(R : Int))))).hi.toEReal pWork :=
    hle_ereal.trans hb.2
  unfold gammaTailUpper
  refine ⟨?_, hhi⟩
  simp only [EBound.toEReal_finite, BinaryGrid.value_zero]
  exact_mod_cast hnn

/-- Verified `Real.Gamma` enclosure for `I ⊆ [1, 2]` (no subdivision), with exact fast path
    at `x = 1` and `x = 2`. -/
def gammaOn12Cell (p terms : Nat) (I : SInterval) : SInterval :=
  if I == SInterval.ofInt p 1 || I == SInterval.ofInt p 2 then
    SInterval.ofInt p 1
  else
    let shift := if p ≤ 16 then 16 else 32
    let pWork := p + shift
    let xI := I.shiftLeft shift
    let n0 := if p ≤ 16 then 12 else 20
    let order := if p ≤ 16 then 6 else 7
    let rCut := if p ≤ 16 then 17 else if p ≤ 24 then 25 else 41
    let depth := if p ≤ 16 then 5 else if p ≤ 24 then 6 else 7
    let p01 := gamma01Encl pWork n0 xI
    let pMid := gammaMidEncl pWork terms order depth rCut xI
    let pTail := gammaTailUpper pWork rCut
    let total := SInterval.add p01 (SInterval.add pMid pTail)
    SInterval.coarsen shift (SInterval.join total (SInterval.unitInterval pWork))

theorem mem_gammaOn12Cell {p terms : Nat} {x : ℝ} {I : SInterval}
    (hx12 : x ∈ Set.Icc 1 2) (hx : SInterval.mem p x I) :
    SInterval.mem p (Real.Gamma x) (gammaOn12Cell p terms I) := by
  unfold gammaOn12Cell
  dsimp only
  by_cases h12 : (I == SInterval.ofInt p 1 || I == SInterval.ofInt p 2) = true
  · simp only [h12, ↓reduceIte]
    have h2ne : ((2 : ℝ) ^ p) ≠ 0 := by positivity
    rcases Bool.or_eq_true_iff.1 h12 with h1 | h2
    · rw [beq_iff_eq.mp h1] at hx
      have hx1 : x = 1 := by
        rcases hx with ⟨hlo, hhi⟩
        simp only [SInterval.ofInt, SInterval.point, EBound.toEReal_finite, EReal.coe_le_coe_iff,
          BinaryGrid.value, FloatLib.Numerics.Kernel.Z.shiftLeft_eq, Int.shiftLeft_eq,
          BinaryGrid.scale_eq_pow, one_mul, Int.cast_pow, Int.cast_ofNat, div_self h2ne] at hlo hhi
        linarith
      rw [hx1, Real.Gamma_one]
      simpa using SInterval.mem_ofInt p 1
    · rw [beq_iff_eq.mp h2] at hx
      have hx2 : x = 2 := by
        rcases hx with ⟨hlo, hhi⟩
        simp only [SInterval.ofInt, SInterval.point, EBound.toEReal_finite, EReal.coe_le_coe_iff,
          BinaryGrid.value, FloatLib.Numerics.Kernel.Z.shiftLeft_eq, Int.shiftLeft_eq,
          BinaryGrid.scale_eq_pow, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc,
          div_self h2ne, mul_one] at hlo hhi
        linarith
      rw [hx2, Gamma_two]
      simpa using SInterval.mem_ofInt p 1
  simp only [h12, Bool.false_eq_true, ↓reduceIte]
  set shift := if p ≤ 16 then 16 else 32
  set pWork := p + shift
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx12.1
  have hxW : SInterval.mem pWork x (I.shiftLeft shift) := SInterval.mem_shiftLeft hx
  set n0 := if p ≤ 16 then 12 else 20
  set order := if p ≤ 16 then 6 else 7
  set rCut := if p ≤ 16 then 17 else if p ≤ 24 then 25 else 41
  set depth := if p ≤ 16 then 5 else if p ≤ 24 then 6 else 7
  have hrCut : 1 ≤ rCut := by
    by_cases h1 : p ≤ 16 <;> by_cases h2 : p ≤ 24 <;> simp [rCut, h1, h2]
  have h1r : (1 : ℝ) ≤ (rCut : ℝ) := by exact_mod_cast hrCut
  have hsplit : Real.Gamma x =
      (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1)) +
      ((∫ t in Set.Ioc (1 : ℝ) (rCut : ℝ), Real.exp (-t) * t ^ (x - 1)) +
       (∫ t in Set.Ioi (rCut : ℝ), Real.exp (-t) * t ^ (x - 1))) := by
    rw [Real.Gamma_eq_integral hxpos]
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent hxpos
    have h1 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1)) =
        (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1)) +
        (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1)) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
    have h2 : (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1)) =
        (∫ t in Set.Ioc (1 : ℝ) (rCut : ℝ), Real.exp (-t) * t ^ (x - 1)) +
        (∫ t in Set.Ioi (rCut : ℝ), Real.exp (-t) * t ^ (x - 1)) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi h1r, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hint.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one)))
        (hint.mono_set (Set.Ioi_subset_Ioi (by linarith)))]
    linarith
  have h01 := mem_gamma01Encl pWork n0 hxpos hxW
  have hmid := mem_gammaMidEncl (pWork := pWork) (terms := terms) (order := order) (depth := depth) hrCut hxW
  have htail := mem_gammaTailUpper (pWork := pWork) hrCut hx12
  have htot := SInterval.mem_add h01 (SInterval.mem_add hmid htail)
  rw [← hsplit] at htot
  have h01_gam : SInterval.mem pWork (Real.Gamma x) (SInterval.unitInterval pWork) :=
    SInterval.mem_unitInterval (Real.Gamma_pos_of_pos hxpos).le (Gamma_le_one_on_Icc_one_two hx12)
  exact SInterval.mem_coarsen (SInterval.mem_join htot h01_gam)

/-- Verified `Real.Gamma` enclosure on `[1, 2]` with 3-level adaptive bisection for wide intervals. -/
def gammaOn12 (p terms : Nat) (I : SInterval) : SInterval :=
  let rec go (depth : Nat) (J : SInterval) : SInterval :=
    if J.isEmpty then SInterval.empty
    else
      match depth with
      | 0 => gammaOn12Cell p terms J
      | d + 1 =>
          match J with
          | ⟨.finite a, .finite b⟩ =>
              if b - a ≤ (BinaryGrid.scale p) / 4 then gammaOn12Cell p terms J
              else
                let sp := J.split
                SInterval.union (go d sp.1) (go d sp.2)
          | _ => gammaOn12Cell p terms J
  go 3 (I.join ⟨.finite (BinaryGrid.scale p), .finite (2 * BinaryGrid.scale p)⟩)

theorem mem_gammaOn12 {p terms : Nat} {x : ℝ} {I : SInterval}
    (hx12 : x ∈ Set.Icc 1 2) (hx : SInterval.mem p x I) :
    SInterval.mem p (Real.Gamma x) (gammaOn12 p terms I) := by
  have hI12 : SInterval.mem p x
      (I.join ⟨.finite (BinaryGrid.scale p), .finite (2 * BinaryGrid.scale p)⟩) := by
    refine SInterval.mem_join hx ⟨?_, ?_⟩
    · simp only [EBound.toEReal_finite, BinaryGrid.value_scale]
      exact_mod_cast hx12.1
    · simp only [EBound.toEReal_finite, BinaryGrid.value, Int.cast_mul, Int.cast_ofNat]
      have hs : (BinaryGrid.scale p : ℝ) ≠ 0 := by
        exact_mod_cast (BinaryGrid.scale_pos p).ne'
      rw [mul_div_assoc, div_self hs, mul_one]
      exact_mod_cast hx12.2
  suffices ∀ (d : Nat) (J : SInterval), SInterval.mem p x J →
      SInterval.mem p (Real.Gamma x) (gammaOn12.go p terms d J) from
    this 3 _ hI12
  intro d
  induction d with
  | zero =>
      intro J hJ
      unfold gammaOn12.go
      by_cases hemp : J.isEmpty = true
      · exact False.elim (SInterval.not_mem_of_isEmpty hemp hJ)
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      exact mem_gammaOn12Cell hx12 hJ
  | succ d ih =>
      intro J hJ
      unfold gammaOn12.go
      by_cases hemp : J.isEmpty = true
      · exact False.elim (SInterval.not_mem_of_isEmpty hemp hJ)
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i a b
        by_cases hw : b - a ≤ (BinaryGrid.scale p) / 4
        · simp only [hw, ↓reduceIte]
          exact mem_gammaOn12Cell hx12 hJ
        · simp only [hw, ↓reduceIte]
          rcases SInterval.mem_split hJ with hl | hr
          · exact SInterval.mem_union_left (ih _ hl)
          · exact SInterval.mem_union_right (ih _ hr)
      · exact mem_gammaOn12Cell hx12 hJ

/-- Recursive point enclosure of `Real.Gamma q` for `1 ≤ q` via downward recurrence to `[1, 2]`,
    parameterized by a base enclosure `on12` valid on `[1, 2]`. -/
def gammaPointAboveOneWith (p : Nat) (on12 : ℚ → SInterval) (q : ℚ) : Nat → SInterval
  | 0 => on12 q
  | fuel + 1 =>
      if q ≤ 2 then on12 q
      else SInterval.mul p (SInterval.ofRat p (q - 1))
        (gammaPointAboveOneWith p on12 (q - 1) fuel)

private theorem mem_gammaPointAboveOneWith {p : Nat} {on12 : ℚ → SInterval}
    (hon12 : ∀ r : ℚ, 1 ≤ r → r ≤ 2 → SInterval.mem p (Real.Gamma (r : ℝ)) (on12 r)) :
    ∀ (fuel : Nat) {q : ℚ}, 1 ≤ q → q ≤ (fuel : ℚ) + 2 →
      SInterval.mem p (Real.Gamma (q : ℝ)) (gammaPointAboveOneWith p on12 q fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro q h1 h2
      simp only [Nat.cast_zero, zero_add] at h2
      simpa [gammaPointAboveOneWith] using hon12 q h1 h2
  | succ fuel ih =>
      intro q h1 h2
      unfold gammaPointAboveOneWith
      by_cases hq2 : q ≤ 2
      · simp only [hq2, ↓reduceIte]
        exact hon12 q h1 hq2
      · simp only [hq2, ↓reduceIte]
        have hqgt2 : 2 < q := lt_of_not_ge hq2
        have hq1_ge : 1 ≤ q - 1 := by linarith
        have hq1_le : q - 1 ≤ (fuel : ℚ) + 2 := by push_cast at h2 ⊢; linarith
        have hrec := ih hq1_ge hq1_le
        have hm := SInterval.mem_mul
          (by have h := SInterval.mem_ofRat p (q - 1); push_cast at h; exact h) hrec
        push_cast at hm
        have hne : (q : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by linarith : (1 : ℚ) < q)
          linarith
        have heq : ((q : ℝ) - 1) * Real.Gamma ((q : ℝ) - 1) = Real.Gamma (q : ℝ) := by
          have hadd := Real.Gamma_add_one hne
          simpa [sub_add_cancel] using hadd.symm
        rwa [heq] at hm

/-- Point enclosure of `Real.Gamma q` for any positive rational `q > 0`, parameterized by a
    base enclosure `on12` valid on `[1, 2]`. -/
def gammaPointWith (p : Nat) (on12 : ℚ → SInterval) (q : ℚ) : SInterval :=
  if q ≤ 0 then SInterval.realLine
  else if q < 1 then
    SInterval.div p (on12 (q + 1)) (SInterval.ofRat p q)
  else
    gammaPointAboveOneWith p on12 q ⌈q⌉.toNat

theorem mem_gammaPointWith {p : Nat} {on12 : ℚ → SInterval}
    (hon12 : ∀ r : ℚ, 1 ≤ r → r ≤ 2 → SInterval.mem p (Real.Gamma (r : ℝ)) (on12 r)) (q : ℚ) :
    SInterval.mem p (Real.Gamma (q : ℝ)) (gammaPointWith p on12 q) := by
  unfold gammaPointWith
  by_cases hq0 : q ≤ 0
  · simp only [hq0, ↓reduceIte]
    exact SInterval.mem_realLine p _
  simp only [hq0, ↓reduceIte]
  have hqpos : 0 < q := lt_of_not_ge hq0
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  by_cases hq1 : q < 1
  · simp only [hq1, ↓reduceIte]
    have hg : SInterval.mem p (Real.Gamma ((q : ℝ) + 1)) (on12 (q + 1)) := by
      have hb := hon12 (q + 1) (by linarith) (by linarith)
      simpa [Rat.cast_add, Rat.cast_one] using hb
    have hdiv := SInterval.mem_div hg (SInterval.mem_ofRat p q)
    rw [Real.Gamma_add_one hqr.ne', mul_div_cancel_left₀ _ hqr.ne'] at hdiv
    exact hdiv
  · simp only [hq1, ↓reduceIte]
    have hge1 : 1 ≤ q := le_of_not_gt hq1
    have hle : q ≤ (⌈q⌉.toNat : ℚ) + 2 := by
      have hceil : q ≤ (⌈q⌉ : ℚ) := Int.le_ceil q
      have hceil_nn : 0 ≤ ⌈q⌉ := Int.ceil_nonneg (by linarith)
      have hcast : (⌈q⌉.toNat : ℚ) = (⌈q⌉ : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hceil_nn
      linarith
    exact mem_gammaPointAboveOneWith hon12 ⌈q⌉.toNat hge1 hle

/-- Point enclosure of `Real.Gamma q` for any positive rational `q > 0`. -/
def gammaPoint (p terms : Nat) (q : ℚ) : SInterval :=
  gammaPointWith p (fun r => gammaOn12 p terms (SInterval.ofRat p r)) q

theorem mem_gammaPoint (p terms : Nat) (q : ℚ) :
    SInterval.mem p (Real.Gamma (q : ℝ)) (gammaPoint p terms q) :=
  mem_gammaPointWith
    (fun r h1 h2 => mem_gammaOn12 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩ (SInterval.mem_ofRat p r)) q

private theorem join_lo_ne_negInf (I : SInterval) (a : Int) (b : EBound) :
    (I.join ⟨.finite a, b⟩).lo ≠ .negInf := by
  cases I with
  | mk lo hi =>
      cases lo <;> simp [SInterval.join, EBound.max]

private theorem join_hi_ne_posInf (I : SInterval) (a : EBound) (b : Int) :
    (I.join ⟨a, .finite b⟩).hi ≠ .posInf := by
  cases I with
  | mk lo hi =>
      cases hi <;> simp [SInterval.join, EBound.min]

/-- Shared 3-region enclosure on `(0, ∞)` for functions antitone on `(0, 1]`, enclosed by
    `midFn` on `[1, 2]`, and monotone on `[2, ∞)` (used by both `gammaFn` and `logGamma`). -/
def encloseOnPosThreeRegion (p : Nat) (ptFn : ℚ → SInterval) (midFn : SInterval → SInterval)
    (I : SInterval) : SInterval :=
  if I.isEmpty then SInterval.empty
  else if !I.isPos then SInterval.realLine
  else
    let s := BinaryGrid.scale p
    let p1 := I.join ⟨.finite 0, .finite s⟩
    let p2 := I.join ⟨.finite s, .finite (2 * s)⟩
    let p3 := I.join ⟨.finite (2 * s), .posInf⟩
    let e1 := match p1 with
      | ⟨.finite a, .finite b⟩ =>
          if b < a then SInterval.empty
          else if a == b then ptFn (BinaryGrid.toRat p a)
          else ⟨(ptFn (BinaryGrid.toRat p b)).lo, (ptFn (BinaryGrid.toRat p a)).hi⟩
      | _ => SInterval.empty
    let e2 := if p2.isEmpty then SInterval.empty else midFn p2
    let e3 := match p3 with
      | ⟨.finite a, .finite b⟩ =>
          if b < a then SInterval.empty
          else if a == b then ptFn (BinaryGrid.toRat p a)
          else ⟨(ptFn (BinaryGrid.toRat p a)).lo, (ptFn (BinaryGrid.toRat p b)).hi⟩
      | ⟨.finite a, .posInf⟩ => ⟨(ptFn (BinaryGrid.toRat p a)).lo, .posInf⟩
      | _ => SInterval.empty
    SInterval.union e1 (SInterval.union e2 e3)

private theorem mem_encloseOnPosThreeRegion {p : Nat} {f : ℝ → ℝ}
    {ptFn : ℚ → SInterval} {midFn : SInterval → SInterval} {x : ℝ} {I : SInterval}
    (hx : SInterval.mem p x I)
    (hpt : ∀ q : ℚ, SInterval.mem p (f (q : ℝ)) (ptFn q))
    (hanti : AntitoneOn f (Set.Ioc 0 1))
    (hmid : ∀ J : SInterval, x ∈ Set.Icc (1 : ℝ) 2 → SInterval.mem p x J →
      SInterval.mem p (f x) (midFn J))
    (hmono : MonotoneOn f (Set.Ici 2)) :
    SInterval.mem p (f x) (encloseOnPosThreeRegion p ptFn midFn I) := by
  unfold encloseOnPosThreeRegion
  by_cases hemp : I.isEmpty = true
  · exact False.elim (SInterval.not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  by_cases hpos : I.isPos = true
  · simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hxpos : 0 < x := SInterval.pos_of_isPos hpos hx
    set s := BinaryGrid.scale p
    have hs1 : BinaryGrid.value p s = 1 := BinaryGrid.value_scale p
    have hs2 : BinaryGrid.value p (2 * s) = 2 := by
      simp only [BinaryGrid.value, s]
      have hsne : (BinaryGrid.scale p : ℝ) ≠ 0 := by
        exact_mod_cast (BinaryGrid.scale_pos p).ne'
      push_cast
      rw [mul_div_assoc, div_self hsne, mul_one]
    rcases le_or_gt x 1 with hx1 | hx1
    · apply SInterval.mem_union_left
      have hp1 : SInterval.mem p x (I.join ⟨.finite 0, .finite s⟩) :=
        SInterval.mem_join hx ⟨by simp [BinaryGrid.value_zero]; exact_mod_cast hxpos.le,
          by simp [hs1]; exact_mod_cast hx1⟩
      cases hp1_eq : I.join ⟨.finite 0, .finite s⟩ with
      | mk lo hi =>
        cases lo with
        | negInf => exact False.elim (join_lo_ne_negInf I 0 (.finite s) (by rw [hp1_eq]))
        | posInf => rw [hp1_eq] at hp1; have := hp1.1; simp at this
        | finite a =>
            cases hi with
            | negInf => rw [hp1_eq] at hp1; have := hp1.2; simp at this
            | posInf => exact False.elim (join_hi_ne_posInf I (.finite 0) s (by rw [hp1_eq]))
            | finite b =>
                dsimp only
                rw [hp1_eq] at hp1
                have ha_x : BinaryGrid.value p a ≤ x := by have := hp1.1; simp at this; exact this
                have hx_b : x ≤ BinaryGrid.value p b := by have := hp1.2; simp at this; exact this
                have hab : a ≤ b := (BinaryGrid.value_le_value_iff p a b).1 (ha_x.trans hx_b)
                have hnot : ¬(b < a) := by omega
                simp only [hnot, ↓reduceIte]
                have ha_pos : 0 < BinaryGrid.value p a := by
                  have hI_mem : SInterval.mem p (BinaryGrid.value p a) I := by
                    have hhi_le : (BinaryGrid.value p a : EReal) ≤ I.hi.toEReal p := by
                      have h_ab : (BinaryGrid.value p a : EReal) ≤ (BinaryGrid.value p b : EReal) := by
                        exact_mod_cast ha_x.trans hx_b
                      have hb_hi : (BinaryGrid.value p b : EReal) ≤ I.hi.toEReal p := by
                        have hhi' : (I.join ⟨.finite 0, .finite s⟩).hi = EBound.min I.hi (.finite s) := rfl
                        rw [hp1_eq] at hhi'
                        have hmin := min_le_left (I.hi.toEReal p) (EBound.toEReal p (.finite s))
                        rw [← EBound.toEReal_min, ← hhi'] at hmin
                        simpa using hmin
                      exact h_ab.trans hb_hi
                    have hmax : (I.lo.toEReal p) ≤ ((BinaryGrid.value p a : ℝ) : EReal) := by
                      have hlo' : (I.join ⟨.finite 0, .finite s⟩).lo = EBound.max I.lo (.finite 0) := rfl
                      rw [hp1_eq] at hlo'
                      have := le_max_left (I.lo.toEReal p) (EBound.toEReal p (.finite 0))
                      rw [← EBound.toEReal_max, ← hlo'] at this
                      simpa using this
                    exact ⟨hmax, hhi_le⟩
                  exact SInterval.pos_of_isPos hpos hI_mem
                have hb_le1 : BinaryGrid.value p b ≤ 1 := by
                  have hhi' : (I.join ⟨.finite 0, .finite s⟩).hi = EBound.min I.hi (.finite s) := rfl
                  rw [hp1_eq] at hhi'
                  have := min_le_right (I.hi.toEReal p) (EBound.toEReal p (.finite s))
                  rw [← EBound.toEReal_min, ← hhi'] at this
                  simp only [EBound.toEReal_finite, hs1, EReal.coe_le_coe_iff] at this
                  exact this
                have ha_mem : BinaryGrid.value p a ∈ Set.Ioc 0 1 := ⟨ha_pos, ha_x.trans hx1⟩
                have hx_mem : x ∈ Set.Ioc 0 1 := ⟨hxpos, hx1⟩
                have hb_mem : BinaryGrid.value p b ∈ Set.Ioc 0 1 :=
                  ⟨lt_of_lt_of_le ha_pos (ha_x.trans hx_b), hb_le1⟩
                have hga := hpt (BinaryGrid.toRat p a)
                simp only [BinaryGrid.cast_toRat] at hga
                by_cases haeq : (a == b) = true
                · simp only [haeq, ↓reduceIte]
                  have habEq : a = b := beq_iff_eq.mp haeq
                  subst habEq
                  have hxEq : x = BinaryGrid.value p a := le_antisymm hx_b ha_x
                  rw [hxEq]; exact hga
                · simp only [haeq, Bool.false_eq_true, ↓reduceIte]
                  have hgb := hpt (BinaryGrid.toRat p b)
                  simp only [BinaryGrid.cast_toRat] at hgb
                  have hmono1 : (f (BinaryGrid.value p b) : EReal) ≤ (f x : EReal) := by
                    exact_mod_cast hanti hx_mem hb_mem hx_b
                  have hmono2 : (f x : EReal) ≤ (f (BinaryGrid.value p a) : EReal) := by
                    exact_mod_cast hanti ha_mem hx_mem ha_x
                  exact ⟨hgb.1.trans hmono1, hmono2.trans hga.2⟩
    · rcases le_or_gt x 2 with hx2 | hx2
      · apply SInterval.mem_union_right
        apply SInterval.mem_union_left
        have hp2 : SInterval.mem p x (I.join ⟨.finite s, .finite (2 * s)⟩) :=
          SInterval.mem_join hx ⟨by simp [hs1]; exact_mod_cast hx1.le,
            by simp [hs2]; exact_mod_cast hx2⟩
        have hne : (I.join ⟨.finite s, .finite (2 * s)⟩).isEmpty = false := by
          by_contra h
          have : (I.join ⟨.finite s, .finite (2 * s)⟩).isEmpty = true := by
            cases h' : (I.join ⟨.finite s, .finite (2 * s)⟩).isEmpty <;> simp_all
          exact SInterval.not_mem_of_isEmpty this hp2
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact hmid _ ⟨hx1.le, hx2⟩ hp2
      · apply SInterval.mem_union_right
        apply SInterval.mem_union_right
        have hp3 : SInterval.mem p x (I.join ⟨.finite (2 * s), .posInf⟩) :=
          SInterval.mem_join hx ⟨by simp [hs2]; exact_mod_cast hx2.le, by simp⟩
        cases hp3_eq : I.join ⟨.finite (2 * s), .posInf⟩ with
        | mk lo hi =>
          cases lo with
          | negInf => exact False.elim (join_lo_ne_negInf I (2 * s) .posInf (by rw [hp3_eq]))
          | posInf => rw [hp3_eq] at hp3; have := hp3.1; simp at this
          | finite a =>
              rw [hp3_eq] at hp3
              have ha_ge2 : 2 ≤ BinaryGrid.value p a := by
                have hlo' : (I.join ⟨.finite (2 * s), .posInf⟩).lo = EBound.max I.lo (.finite (2 * s)) := rfl
                rw [hp3_eq] at hlo'
                have := le_max_right (I.lo.toEReal p) (EBound.toEReal p (.finite (2 * s)))
                rw [← EBound.toEReal_max, ← hlo'] at this
                simp only [EBound.toEReal_finite, hs2, EReal.coe_le_coe_iff] at this
                exact this
              have ha_x : BinaryGrid.value p a ≤ x := by have := hp3.1; simp at this; exact this
              have hga := hpt (BinaryGrid.toRat p a)
              simp only [BinaryGrid.cast_toRat] at hga
              have hmono1 : (f (BinaryGrid.value p a) : EReal) ≤ (f x : EReal) := by
                exact_mod_cast hmono ha_ge2 hx2.le ha_x
              cases hi with
              | negInf => have := hp3.2; simp at this
              | posInf =>
                  dsimp only
                  exact ⟨hga.1.trans hmono1, by simp⟩
              | finite b =>
                  dsimp only
                  have hx_b : x ≤ BinaryGrid.value p b := by have := hp3.2; simp at this; exact this
                  have hab : a ≤ b := (BinaryGrid.value_le_value_iff p a b).1 (ha_x.trans hx_b)
                  have hnot : ¬(b < a) := by omega
                  simp only [hnot, ↓reduceIte]
                  by_cases haeq : (a == b) = true
                  · simp only [haeq, ↓reduceIte]
                    have habEq : a = b := beq_iff_eq.mp haeq
                    subst habEq
                    have hxEq : x = BinaryGrid.value p a := le_antisymm hx_b ha_x
                    rw [hxEq]; exact hga
                  · simp only [haeq, Bool.false_eq_true, ↓reduceIte]
                    have hgb := hpt (BinaryGrid.toRat p b)
                    simp only [BinaryGrid.cast_toRat] at hgb
                    have hmono2 : (f x : EReal) ≤ (f (BinaryGrid.value p b) : EReal) := by
                      exact_mod_cast hmono hx2.le (ha_ge2.trans (ha_x.trans hx_b)) hx_b
                    exact ⟨hga.1.trans hmono1, hmono2.trans hgb.2⟩
  · simp only [hpos, Bool.not_false, ↓reduceIte]
    exact SInterval.mem_realLine p _

/-- Verified `SInterval` enclosure of `Real.Gamma` on `(0, ∞)` with explicit `terms` depth.
    Returns `realLine` if `I` is not strictly positive (`!I.isPos`). -/
def gammaFnWithTerms (p terms : Nat) (I : SInterval) : SInterval :=
  encloseOnPosThreeRegion p (gammaPoint p terms) (gammaOn12 p terms) I

/-- Verified `SInterval` enclosure of `Real.Gamma` on `(0, ∞)` using `defaultTerms`. -/
def gammaFn (p : Nat) (I : SInterval) : SInterval :=
  gammaFnWithTerms p (SInterval.defaultTerms p) I

theorem mem_gammaFnWithTerms {p terms : Nat} {x : ℝ} {I : SInterval} (hx : SInterval.mem p x I) :
    SInterval.mem p (Real.Gamma x) (gammaFnWithTerms p terms I) :=
  mem_encloseOnPosThreeRegion hx (mem_gammaPoint p terms) Gamma_antitoneOn_Ioc_zero_one
    (fun _ h12 hJ => mem_gammaOn12 h12 hJ) Gamma_monotoneOn_Ici_two

theorem mem_gammaFn {p : Nat} {x : ℝ} {I : SInterval} (hx : SInterval.mem p x I) :
    SInterval.mem p (Real.Gamma x) (gammaFn p I) :=
  mem_gammaFnWithTerms hx

/-- Recursive point enclosure of `Real.log (Real.Gamma q)` for `1 ≤ q` via downward recurrence. -/
def logGammaPointAboveOne (p terms : Nat) (q : ℚ) : Nat → SInterval
  | 0 => SInterval.log p terms (gammaOn12 p terms (SInterval.ofRat p q))
  | fuel + 1 =>
      if q ≤ 2 then SInterval.log p terms (gammaOn12 p terms (SInterval.ofRat p q))
      else SInterval.add
        (SInterval.log p terms (SInterval.ofRat p (q - 1)))
        (logGammaPointAboveOne p terms (q - 1) fuel)

private theorem mem_logGammaPointAboveOne {p terms : Nat} :
    ∀ (fuel : Nat) {q : ℚ}, 1 ≤ q → q ≤ (fuel : ℚ) + 2 →
      SInterval.mem p (Real.log (Real.Gamma (q : ℝ))) (logGammaPointAboveOne p terms q fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro q h1 h2
      have h12 : (q : ℝ) ∈ Set.Icc 1 2 :=
        ⟨by exact_mod_cast h1, by simp only [Nat.cast_zero, zero_add] at h2; exact_mod_cast h2⟩
      simpa [logGammaPointAboveOne] using SInterval.mem_log (mem_gammaOn12 h12 (SInterval.mem_ofRat p q))
  | succ fuel ih =>
      intro q h1 h2
      unfold logGammaPointAboveOne
      by_cases hq2 : q ≤ 2
      · simp only [hq2, ↓reduceIte]
        have h12 : (q : ℝ) ∈ Set.Icc 1 2 := ⟨by exact_mod_cast h1, by exact_mod_cast hq2⟩
        exact SInterval.mem_log (mem_gammaOn12 h12 (SInterval.mem_ofRat p q))
      · simp only [hq2, ↓reduceIte]
        have hqgt2 : 2 < q := lt_of_not_ge hq2
        have hq1_ge : 1 ≤ q - 1 := by linarith
        have hq1_le : q - 1 ≤ (fuel : ℚ) + 2 := by push_cast at h2; linarith
        have hrec := ih hq1_ge hq1_le
        have hlog1 := SInterval.mem_log (terms := terms)
          (by have h := SInterval.mem_ofRat p (q - 1); push_cast at h; exact h)
        have hadd := SInterval.mem_add hlog1 hrec
        have hq1pos : 0 < (q : ℝ) - 1 := by
          have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by linarith : (1 : ℚ) < q)
          linarith
        have hgampos : 0 < Real.Gamma ((q : ℝ) - 1) := Real.Gamma_pos_of_pos hq1pos
        have heq : Real.log ((q : ℝ) - 1) + Real.log (Real.Gamma ((q - 1 : ℚ) : ℝ)) =
            Real.log (Real.Gamma (q : ℝ)) := by
          push_cast
          rw [← Real.log_mul hq1pos.ne' hgampos.ne', ← Real.Gamma_add_one hq1pos.ne', sub_add_cancel]
        rwa [heq] at hadd

/-- Point enclosure of `Real.log (Real.Gamma q)` for any positive rational `q > 0`. -/
def logGammaPoint (p terms : Nat) (q : ℚ) : SInterval :=
  if q ≤ 0 then SInterval.realLine
  else if q < 1 then
    SInterval.sub
      (SInterval.log p terms (gammaOn12 p terms (SInterval.ofRat p (q + 1))))
      (SInterval.log p terms (SInterval.ofRat p q))
  else
    logGammaPointAboveOne p terms q ⌈q⌉.toNat

theorem mem_logGammaPoint (p terms : Nat) (q : ℚ) :
    SInterval.mem p (Real.log (Real.Gamma (q : ℝ))) (logGammaPoint p terms q) := by
  unfold logGammaPoint
  by_cases hq0 : q ≤ 0
  · simp only [hq0, ↓reduceIte]
    exact SInterval.mem_realLine p _
  simp only [hq0, ↓reduceIte]
  have hqpos : 0 < q := lt_of_not_ge hq0
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  by_cases hq1 : q < 1
  · simp only [hq1, ↓reduceIte]
    have h12 : (q : ℝ) + 1 ∈ Set.Icc 1 2 := ⟨by linarith, by
      have : (q : ℝ) < 1 := by exact_mod_cast hq1
      linarith⟩
    have hof := SInterval.mem_ofRat p (q + 1)
    push_cast at hof
    have h1 := SInterval.mem_log (terms := terms) (mem_gammaOn12 (terms := terms) h12 hof)
    have h2 := SInterval.mem_log (terms := terms) (SInterval.mem_ofRat p q)
    have hsub := SInterval.mem_sub h1 h2
    have hgampos : 0 < Real.Gamma (q : ℝ) := Real.Gamma_pos_of_pos hqr
    have heq : Real.log (Real.Gamma ((q : ℝ) + 1)) - Real.log (q : ℝ) =
        Real.log (Real.Gamma (q : ℝ)) := by
      rw [Real.Gamma_add_one hqr.ne', Real.log_mul hqr.ne' hgampos.ne']
      ring
    rwa [heq] at hsub
  · simp only [hq1, ↓reduceIte]
    have hge1 : 1 ≤ q := le_of_not_gt hq1
    have hle : q ≤ (⌈q⌉.toNat : ℚ) + 2 := by
      have hceil : q ≤ (⌈q⌉ : ℚ) := Int.le_ceil q
      have hceil_nn : 0 ≤ ⌈q⌉ := Int.ceil_nonneg (by linarith)
      have hcast : (⌈q⌉.toNat : ℚ) = (⌈q⌉ : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hceil_nn
      linarith
    exact mem_logGammaPointAboveOne ⌈q⌉.toNat hge1 hle

/-- Verified `SInterval` enclosure of `Real.log ∘ Real.Gamma` on `(0, ∞)` with explicit `terms`. -/
def logGammaWithTerms (p terms : Nat) (I : SInterval) : SInterval :=
  encloseOnPosThreeRegion p (logGammaPoint p terms)
    (fun J => SInterval.join (SInterval.log p terms (gammaOn12 p terms J)) ⟨.negInf, .finite 0⟩) I

/-- Verified `SInterval` enclosure of `Real.log ∘ Real.Gamma` on `(0, ∞)`. -/
def logGamma (p : Nat) (I : SInterval) : SInterval :=
  logGammaWithTerms p (SInterval.defaultTerms p) I

theorem mem_logGammaWithTerms {p terms : Nat} {x : ℝ} {I : SInterval} (hx : SInterval.mem p x I) :
    SInterval.mem p (Real.log (Real.Gamma x)) (logGammaWithTerms p terms I) :=
  mem_encloseOnPosThreeRegion (f := fun t => Real.log (Real.Gamma t)) hx (mem_logGammaPoint p terms)
    (fun a ha b hb hab => Real.log_le_log (Real.Gamma_pos_of_pos hb.1)
      (Gamma_antitoneOn_Ioc_zero_one ha hb hab))
    (fun _ h12 hJ => by
      refine SInterval.mem_join (SInterval.mem_log (mem_gammaOn12 h12 hJ)) ⟨by simp, ?_⟩
      simp only [EBound.toEReal_finite, BinaryGrid.value_zero]
      exact_mod_cast Real.log_nonpos (Real.Gamma_pos_of_pos (by linarith [h12.1])).le
        (Gamma_le_one_on_Icc_one_two h12))
    (fun a ha b hb hab => Real.log_le_log (Real.Gamma_pos_of_pos (by linarith [Set.mem_Ici.mp ha]))
      (Gamma_monotoneOn_Ici_two ha hb hab))

theorem mem_logGamma {p : Nat} {x : ℝ} {I : SInterval} (hx : SInterval.mem p x I) :
    SInterval.mem p (Real.log (Real.Gamma x)) (logGamma p I) :=
  mem_logGammaWithTerms hx


end Smooth.Probability
