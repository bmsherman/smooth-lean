module

public import Smooth.Core.JetElementary
public import Smooth.Primitives.Integral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Alternating `exp(-u)` Remainder and Verified `erf` (`Smooth.Probability.Erf`)

Alternating Taylor remainder bounds for `exp(-u)` (`u ≥ 0`) and verified enclosure of the
error function `erf` on both `SInterval` and arbitrary-order `Carrier s`.
-/

namespace Smooth.Probability

open Smooth
open Smooth.Integral
open FloatLib.Numerics.Interval
open MeasureTheory
open scoped Nat Topology

/-! ### Alternating Taylor Remainder for `exp (-u)` (`u ≥ 0`) -/

/-- Taylor residual `exp (-u) - ∑_{k < N} (-u)^k / k!`. -/
noncomputable def expNegResidual (N : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u) - ∑ k ∈ Finset.range N, (-u) ^ k / (k.factorial : ℝ)

private theorem hasDerivAt_expNegResidual (N : ℕ) (t : ℝ) :
    HasDerivAt (fun x => expNegResidual (N + 1) x) (-expNegResidual N t) t := by
  unfold expNegResidual
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ k ∈ Finset.range (N + 1), (-x) ^ k / (k.factorial : ℝ))
      (-∑ k ∈ Finset.range N, (-t) ^ k / (k.factorial : ℝ)) t := by
    have hterm : ∀ k ∈ Finset.range (N + 1),
        HasDerivAt (fun x : ℝ => (-x) ^ k / (k.factorial : ℝ))
          (if k = 0 then 0 else -((-t) ^ (k - 1) / ((k - 1).factorial : ℝ))) t := by
      intro k _
      cases k with
      | zero => simp [hasDerivAt_const]
      | succ j =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          have hd : HasDerivAt (fun x : ℝ => (-x) ^ (j + 1))
              ((j + 1 : ℕ) * (-t) ^ j * (-1)) t :=
            ((hasDerivAt_neg t).pow (j + 1))
          convert hd.div_const ((j + 1).factorial : ℝ) using 1
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          field_simp [hj1, hfac]
    have hsum' := HasDerivAt.fun_sum hterm
    convert hsum' using 1
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, Finset.sum_neg_distrib]
  convert hexp.sub hsum using 1
  ring

theorem expNegResidual_sign_and_abs {N : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (-1 : ℝ) ^ N * expNegResidual N u ∧
      |expNegResidual N u| ≤ u ^ N / (N.factorial : ℝ) := by
  induction N generalizing u with
  | zero =>
      simp only [expNegResidual, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul,
        Nat.factorial_zero, Nat.cast_one, div_one]
      refine ⟨(Real.exp_pos (-u)).le, ?_⟩
      rw [abs_of_pos (Real.exp_pos (-u)), Real.exp_le_one_iff]
      linarith
  | succ N ih =>
      have h0 : expNegResidual (N + 1) 0 = 0 := by
        simp [expNegResidual, Finset.sum_range_succ']
      have hcont : Continuous (fun t => expNegResidual N t) := by
        unfold expNegResidual
        fun_prop
      have hftc : expNegResidual (N + 1) u = -∫ t in (0 : ℝ)..u, expNegResidual N t := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hasDerivAt_expNegResidual N t)
          (hcont.neg.intervalIntegrable 0 u)
        rw [h0, sub_zero, intervalIntegral.integral_neg] at h
        linarith
      constructor
      · have heq : (-1 : ℝ) ^ (N + 1) * expNegResidual (N + 1) u =
            ∫ t in (0 : ℝ)..u, (-1 : ℝ) ^ N * expNegResidual N t := by
          rw [hftc, pow_succ', neg_mul, one_mul, neg_mul_neg,
            ← intervalIntegral.integral_const_mul]
        rw [heq]
        apply intervalIntegral.integral_nonneg hu
        intro t ht
        exact (ih ht.1).1
      · rw [hftc, abs_neg]
        have hle1 : |∫ t in (0 : ℝ)..u, expNegResidual N t| ≤
            ∫ t in (0 : ℝ)..u, |expNegResidual N t| :=
          intervalIntegral.abs_integral_le_integral_abs hu
        have hle2 : (∫ t in (0 : ℝ)..u, |expNegResidual N t|) ≤
            ∫ t in (0 : ℝ)..u, t ^ N / (N.factorial : ℝ) := by
          apply intervalIntegral.integral_mono_on hu (hcont.abs.intervalIntegrable 0 u)
            (((continuous_pow N).div_const _).intervalIntegrable 0 u)
          intro t ht
          exact (ih ht.1).2
        have hpow : (∫ t in (0 : ℝ)..u, t ^ N / (N.factorial : ℝ)) =
            u ^ (N + 1) / ((N + 1).factorial : ℝ) := by
          rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero N),
            sub_zero, div_div, Nat.factorial_succ, Nat.cast_mul, mul_comm]
          push_cast; ring
        exact hle1.trans (hle2.trans_eq hpow)

/-! ### 1B. Error Function `erf` (`SInterval` + arbitrary-order `Carrier s`) -/

/-- Helper: symmetric enclosure `I ∪ (-I)` contains any `y` with `|y| ≤ R` when `R ∈ I`. -/
theorem mem_sym_of_abs_le {p : Nat} {y R : ℝ} {I : SInterval}
    (hR : SInterval.mem p R I) (hy : |y| ≤ R) :
    SInterval.mem p y (I.union I.neg) := by
  rcases abs_le.mp hy with ⟨hlo, hhi⟩
  exact ⟨(SInterval.mem_union_right (SInterval.mem_neg hR)).1.trans (by exact_mod_cast hlo),
    (by exact_mod_cast hhi : (y : EReal) ≤ (R : EReal)).trans (SInterval.mem_union_left hR).2⟩

/-- Classical error function `erf(x) = (2 / √π) * ∫ t in 0..x, exp (-t^2)`. -/
noncomputable def erfReal (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

@[simp]
theorem erfReal_zero : erfReal 0 = 0 := by
  simp [erfReal]

theorem erfReal_neg (x : ℝ) : erfReal (-x) = -erfReal x := by
  unfold erfReal
  have h : (∫ t in (0 : ℝ)..(-x), Real.exp (-t ^ 2)) =
      -(∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) := by
    have hcomp := intervalIntegral.integral_comp_neg (fun t : ℝ => Real.exp (-t ^ 2))
      (a := 0) (b := x)
    simp only [neg_zero, neg_sq] at hcomp
    conv_lhs => rw [intervalIntegral.integral_symm, ← hcomp]
  rw [h, mul_neg]

theorem erfReal_mono : Monotone erfReal := by
  intro x y hxy
  unfold erfReal
  have hc : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hint1 : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume 0 x :=
    (continuous_neg.comp (continuous_pow 2)).rexp.intervalIntegrable 0 x
  have hint2 : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume 0 y :=
    (continuous_neg.comp (continuous_pow 2)).rexp.intervalIntegrable 0 y
  have hsub : (∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2)) - (∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) =
      ∫ t in x..y, Real.exp (-t ^ 2) :=
    intervalIntegral.integral_interval_sub_left hint2 hint1
  have hnn : 0 ≤ ∫ t in x..y, Real.exp (-t ^ 2) :=
    intervalIntegral.integral_nonneg hxy (fun t _ => (Real.exp_pos _).le)
  linarith

theorem erfReal_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erfReal x := by
  simpa using erfReal_mono hx

theorem abs_erfReal_le_one (x : ℝ) : |erfReal x| ≤ 1 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → erfReal y ≤ 1 := by
    intro y hy
    unfold erfReal
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h1 : (∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2)) =
        ∫ t in Set.Ioc (0 : ℝ) y, Real.exp (-t ^ 2) :=
      intervalIntegral.integral_of_le hy
    have hint_oi : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioi 0) := by
      simpa using (integrable_exp_neg_mul_sq zero_lt_one).integrableOn
    have hle : (∫ t in Set.Ioc (0 : ℝ) y, Real.exp (-t ^ 2)) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
      apply setIntegral_mono_set hint_oi
      · exact ae_of_all _ (fun t => (Real.exp_pos _).le)
      · exact Filter.Eventually.of_forall fun _ h => Set.Ioc_subset_Ioi_self h
    have hgauss : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2)) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi 1
    calc (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2)
        ≤ (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) := by
          apply mul_le_mul_of_nonneg_left (h1 ▸ hle.trans_eq hgauss) (by positivity)
      _ = 1 := by field_simp [hsqrt_pos.ne']
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (erfReal_nonneg hx)]
    exact hnonneg x hx
  · rw [abs_of_nonpos (by simpa using erfReal_mono hx), ← erfReal_neg]
    exact hnonneg (-x) (neg_nonneg.mpr hx)

theorem hasDerivAt_erfReal (x : ℝ) :
    HasDerivAt erfReal ((2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2)) x := by
  unfold erfReal
  have hcont : Continuous (fun t : ℝ => Real.exp (-t ^ 2)) :=
    (continuous_neg.comp (continuous_pow 2)).rexp
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (nhds x))
    hcont.continuousAt
  exact hftc.const_mul (2 / Real.sqrt Real.pi)

theorem contDiff_erfReal (n : ℕ) : ContDiff ℝ n erfReal := by
  induction n with
  | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun x => (hasDerivAt_erfReal x).continuousAt
  | succ n _ =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hasDerivAt_erfReal x).differentiableAt, fun h => by simp at h, ?_⟩
      have hderiv : deriv erfReal = fun x : ℝ => (2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) :=
        funext fun x => (hasDerivAt_erfReal x).deriv
      rw [hderiv]
      exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)

theorem erfReal_taylor_bound {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    |(∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) -
        ∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1 : ℕ))| ≤
      x ^ (2 * N + 1) / ((N.factorial : ℝ) * (2 * N + 1 : ℕ)) := by
  have hint_exp : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume 0 x :=
    (continuous_neg.comp (continuous_pow 2)).rexp.intervalIntegrable 0 x
  have hsum_int : (∫ t in (0 : ℝ)..x,
      ∑ k ∈ Finset.range N, (-t ^ 2) ^ k / (k.factorial : ℝ)) =
      ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1 : ℕ)) := by
    have hterm : ∀ k ∈ Finset.range N,
        (∫ t in (0 : ℝ)..x, (-t ^ 2) ^ k / (k.factorial : ℝ)) =
          (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1 : ℕ)) := by
      intro k _
      have heq : (fun t : ℝ => (-t ^ 2) ^ k / (k.factorial : ℝ)) =
          (fun t : ℝ => ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ (2 * k)) := by
        ext t
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
        ring
      rw [heq, intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero (2 * k)), sub_zero]
      push_cast
      field_simp
    induction N with
    | zero => simp
    | succ N ih =>
        have h1 : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range N,
            (-t ^ 2) ^ k / (k.factorial : ℝ)) volume 0 x :=
          Continuous.intervalIntegrable (by fun_prop) 0 x
        have h2 : IntervalIntegrable (fun t : ℝ => (-t ^ 2) ^ N / (N.factorial : ℝ))
            volume 0 x :=
          Continuous.intervalIntegrable (by fun_prop) 0 x
        have hsum_eq : (fun t : ℝ => ∑ k ∈ Finset.range (N + 1),
            (-t ^ 2) ^ k / (k.factorial : ℝ)) =
            (fun t : ℝ => (∑ k ∈ Finset.range N, (-t ^ 2) ^ k / (k.factorial : ℝ)) +
              (-t ^ 2) ^ N / (N.factorial : ℝ)) := by
          ext t; exact Finset.sum_range_succ _ N
        rw [hsum_eq, intervalIntegral.integral_add h1 h2, Finset.sum_range_succ,
          ih (fun k hk => hterm k (Finset.mem_range.mpr
            (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))),
          hterm N (Finset.mem_range.mpr (Nat.lt_succ_self N))]
  have hint_sum : IntervalIntegrable
      (fun t : ℝ => ∑ k ∈ Finset.range N, (-t ^ 2) ^ k / (k.factorial : ℝ)) volume 0 x :=
    Continuous.intervalIntegrable (by fun_prop) 0 x
  have hdiff : (∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) -
      ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1 : ℕ)) =
      ∫ t in (0 : ℝ)..x, expNegResidual N (t ^ 2) := by
    rw [← hsum_int, ← intervalIntegral.integral_sub hint_exp hint_sum]
    rfl
  rw [hdiff]
  have hcont_res : Continuous (fun t : ℝ => expNegResidual N (t ^ 2)) := by
    unfold expNegResidual
    fun_prop
  have hle1 : |∫ t in (0 : ℝ)..x, expNegResidual N (t ^ 2)| ≤
      ∫ t in (0 : ℝ)..x, |expNegResidual N (t ^ 2)| :=
    intervalIntegral.abs_integral_le_integral_abs hx
  have hle2 : (∫ t in (0 : ℝ)..x, |expNegResidual N (t ^ 2)|) ≤
      ∫ t in (0 : ℝ)..x, t ^ (2 * N) / (N.factorial : ℝ) := by
    apply intervalIntegral.integral_mono_on hx (hcont_res.abs.intervalIntegrable 0 x)
      (((continuous_pow (2 * N)).div_const _).intervalIntegrable 0 x)
    intro t _
    have h := (expNegResidual_sign_and_abs (N := N) (sq_nonneg t)).2
    simpa only [← pow_mul, mul_comm N 2] using h
  have hpow : (∫ t in (0 : ℝ)..x, t ^ (2 * N) / (N.factorial : ℝ)) =
      x ^ (2 * N + 1) / ((N.factorial : ℝ) * (2 * N + 1 : ℕ)) := by
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero (2 * N)),
      sub_zero, div_div]
    push_cast
    ring
  exact hle1.trans (hle2.trans_eq hpow)

theorem erfReal_tail_lower {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) ≤ erfReal x := by
  have hint_oi : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq zero_lt_one).integrableOn
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2)) =
      (∫ t in Set.Ioc (0 : ℝ) x, Real.exp (-t ^ 2)) +
      (∫ t in Set.Ioi x, Real.exp (-t ^ 2)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_oi.mono_set Set.Ioc_subset_Ioi_self) (hint_oi.mono_set (Set.Ioi_subset_Ioi hx.le))]
  have hgauss : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2)) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hint_tail_mul : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2)) (Set.Ioi x) := by
    have hfull : Integrable (fun t : ℝ => t * Real.exp (-t ^ 2)) := by
      simpa using integrable_mul_exp_neg_mul_sq zero_lt_one
    exact hfull.integrableOn
  have hderiv : ∀ t ∈ Set.Ici x,
      HasDerivAt (fun u : ℝ => -(Real.exp (-u ^ 2) / 2)) (t * Real.exp (-t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -u ^ 2) (-2 * t) t := by
      have hp := (hasDerivAt_pow 2 t).neg
      convert hp using 1
      ring
    have h2 := (h1.exp.div_const 2).neg
    convert h2 using 1
    ring
  have htend : Filter.Tendsto (fun u : ℝ => -(Real.exp (-u ^ 2) / 2)) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => Real.exp (-u ^ 2)) Filter.atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hmul := (Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (by norm_num : (-1 : ℝ) < 0)
      simp only [neg_one_mul] at hmul
      exact hmul
    simpa using (h1.div_const (2 : ℝ)).neg
  have htail_eq : (∫ t in Set.Ioi x, t * Real.exp (-t ^ 2)) = Real.exp (-x ^ 2) / 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_tail_mul htend
    simpa using h
  have htail_le : (∫ t in Set.Ioi x, Real.exp (-t ^ 2)) ≤
      (1 / x) * (Real.exp (-x ^ 2) / 2) := by
    have hmono : (∫ t in Set.Ioi x, Real.exp (-t ^ 2)) ≤
        ∫ t in Set.Ioi x, (1 / x) * (t * Real.exp (-t ^ 2)) := by
      apply setIntegral_mono_on (hint_oi.mono_set (Set.Ioi_subset_Ioi hx.le))
        (hint_tail_mul.const_mul (1 / x)) measurableSet_Ioi
      intro t ht
      have hxt : x < t := Set.mem_Ioi.mp ht
      have hratio : 1 ≤ (1 / x) * t := by
        rw [one_div, inv_mul_eq_div, one_le_div hx]
        exact hxt.le
      calc Real.exp (-t ^ 2) = 1 * Real.exp (-t ^ 2) := (one_mul _).symm
        _ ≤ ((1 / x) * t) * Real.exp (-t ^ 2) :=
          mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le
        _ = (1 / x) * (t * Real.exp (-t ^ 2)) := by ring
    rw [integral_const_mul, htail_eq] at hmono
    exact hmono
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h0x : (∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) =
      ∫ t in Set.Ioc (0 : ℝ) x, Real.exp (-t ^ 2) :=
    intervalIntegral.integral_of_le hx.le
  unfold erfReal
  rw [h0x]
  have hsub : (∫ t in Set.Ioc (0 : ℝ) x, Real.exp (-t ^ 2)) =
      Real.sqrt Real.pi / 2 - ∫ t in Set.Ioi x, Real.exp (-t ^ 2) := by linarith [hsplit, hgauss]
  rw [hsub, mul_sub]
  have h1 : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
    field_simp [hsqrt_pos.ne']
  have h2 : (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi x, Real.exp (-t ^ 2) ≤
      Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) := by
    calc (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi x, Real.exp (-t ^ 2)
        ≤ (2 / Real.sqrt Real.pi) * ((1 / x) * (Real.exp (-x ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left htail_le (by positivity)
      _ = Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) := by
          field_simp [hsqrt_pos.ne', hx.ne']
  linarith

/-- Interval enclosure for `2 / √π` at precision `p`. -/
def twoOverSqrtPiInterval (p : Nat) : SInterval :=
  let terms := SInterval.defaultTerms p
  SInterval.div p (SInterval.ofInt p 2) (SInterval.sqrt p (SInterval.pi p terms))

theorem mem_twoOverSqrtPiInterval (p : Nat) :
    SInterval.mem p (2 / Real.sqrt Real.pi) (twoOverSqrtPiInterval p) := by
  unfold twoOverSqrtPiInterval
  exact SInterval.mem_div (by simpa using SInterval.mem_ofInt p 2)
    (SInterval.mem_sqrt (SInterval.mem_pi p (SInterval.defaultTerms p)))

def erfTaylorRec (pWork : Nat) (q : ℚ) : Nat → SInterval × SInterval
  | 0 => (SInterval.zero, SInterval.ofRat pWork q)
  | k + 1 =>
      let (acc, u) := erfTaylorRec pWork q k
      let term := SInterval.div pWork u (SInterval.ofInt pWork ((2 * k + 1 : Nat) : Int))
      let signed := if k % 2 = 0 then term else SInterval.neg term
      let acc' := SInterval.add acc signed
      let u' := SInterval.mul pWork u (SInterval.ofRat pWork (q ^ 2 / ((k + 1 : Nat) : ℚ)))
      (acc', u')

theorem mem_erfTaylorRec (pWork : Nat) (q : ℚ) (N : Nat) :
    SInterval.mem pWork
      (∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ k * (q : ℝ) ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1 : ℕ)))
      (erfTaylorRec pWork q N).1 ∧
    SInterval.mem pWork ((q : ℝ) ^ (2 * N + 1) / (N.factorial : ℝ))
      (erfTaylorRec pWork q N).2 := by
  induction N with
  | zero =>
      simp only [erfTaylorRec, Finset.range_zero, Finset.sum_empty, Nat.mul_zero, zero_add,
        pow_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact ⟨by simp [SInterval.mem_zero_iff], SInterval.mem_ofRat pWork q⟩
  | succ k ih =>
      unfold erfTaylorRec
      dsimp only
      rcases ih with ⟨ihAcc, ihU⟩
      have hden : SInterval.mem pWork ((2 * k + 1 : Nat) : ℝ)
          (SInterval.ofInt pWork ((2 * k + 1 : Nat) : Int)) := by
        simpa using SInterval.mem_ofInt pWork ((2 * k + 1 : Nat) : Int)
      have hterm := SInterval.mem_div ihU hden
      have hsigned : SInterval.mem pWork
          ((-1 : ℝ) ^ k * (q : ℝ) ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1 : ℕ)))
          (if k % 2 = 0 then
            SInterval.div pWork (erfTaylorRec pWork q k).2
              (SInterval.ofInt pWork ((2 * k + 1 : Nat) : Int))
           else
            SInterval.neg (SInterval.div pWork (erfTaylorRec pWork q k).2
              (SInterval.ofInt pWork ((2 * k + 1 : Nat) : Int)))) := by
        by_cases hev : k % 2 = 0
        · simp only [hev, ↓reduceIte]
          have hpow1 : (-1 : ℝ) ^ k = 1 := (Nat.even_iff.mpr hev).neg_one_pow
          simpa [hpow1, div_div] using hterm
        · simp only [hev, ↓reduceIte]
          have hpow1 : (-1 : ℝ) ^ k = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
          have hneg := SInterval.mem_neg hterm
          simpa [hpow1, div_div, neg_div] using hneg
      have hacc := SInterval.mem_add ihAcc hsigned
      rw [← Finset.sum_range_succ] at hacc
      refine ⟨hacc, ?_⟩
      have hstep : SInterval.mem pWork ((q : ℝ) ^ 2 / ((k + 1 : Nat) : ℝ))
          (SInterval.ofRat pWork (q ^ 2 / ((k + 1 : Nat) : ℚ))) := by
        have hm := SInterval.mem_ofRat pWork (q ^ 2 / ((k + 1 : Nat) : ℚ))
        push_cast at hm
        simpa only [Nat.cast_add, Nat.cast_one] using hm
      have hu := SInterval.mem_mul ihU hstep
      have heq : ((q : ℝ) ^ (2 * k + 1) / (k.factorial : ℝ)) * ((q : ℝ) ^ 2 / ((k + 1 : Nat) : ℝ)) =
          (q : ℝ) ^ (2 * (k + 1) + 1) / ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from by omega,
          pow_add]
        ring
      rwa [heq] at hu

/-- Tail lower/upper enclosure `[1 - exp(-q^2) / (√π * q), 1]` for `erf(q)` when `0 < q`. -/
def erfTailNonneg (pWork : Nat) (q : ℚ) : SInterval :=
  let qI := SInterval.ofRat pWork q
  let expNegQ2 := SInterval.exp pWork (SInterval.defaultTerms pWork) (SInterval.ofRat pWork (-(q ^ 2)))
  let denom := SInterval.mul pWork
    (SInterval.sqrt pWork (SInterval.pi pWork (SInterval.defaultTerms pWork))) qI
  let lo := SInterval.sub (SInterval.ofInt pWork 1) (SInterval.div pWork expNegQ2 denom)
  ⟨lo.lo, .finite (BinaryGrid.scale pWork)⟩

private theorem mem_erfTailNonneg {pWork : Nat} {q : ℚ} (hq : 0 < q) :
    SInterval.mem pWork (erfReal (q : ℝ)) (erfTailNonneg pWork q) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq2 : SInterval.mem pWork (-(q : ℝ) ^ 2) (SInterval.ofRat pWork (-(q ^ 2))) := by
    have hm := SInterval.mem_ofRat pWork (-(q ^ 2))
    push_cast at hm
    exact hm
  have hexp : SInterval.mem pWork (Real.exp (-(q : ℝ) ^ 2))
      (SInterval.exp pWork (SInterval.defaultTerms pWork) (SInterval.ofRat pWork (-(q ^ 2)))) :=
    SInterval.mem_exp hq2
  have hden : SInterval.mem pWork (Real.sqrt Real.pi * (q : ℝ))
      (SInterval.mul pWork
        (SInterval.sqrt pWork (SInterval.pi pWork (SInterval.defaultTerms pWork)))
        (SInterval.ofRat pWork q)) :=
    SInterval.mem_mul (SInterval.mem_sqrt (SInterval.mem_pi pWork _)) (SInterval.mem_ofRat pWork q)
  have hlo : SInterval.mem pWork (1 - Real.exp (-(q : ℝ) ^ 2) / (Real.sqrt Real.pi * (q : ℝ)))
      (SInterval.sub (SInterval.ofInt pWork 1)
        (SInterval.div pWork
          (SInterval.exp pWork (SInterval.defaultTerms pWork) (SInterval.ofRat pWork (-(q ^ 2))))
          (SInterval.mul pWork
            (SInterval.sqrt pWork (SInterval.pi pWork (SInterval.defaultTerms pWork)))
            (SInterval.ofRat pWork q)))) :=
    SInterval.mem_sub (by simpa using SInterval.mem_ofInt pWork 1) (SInterval.mem_div hexp hden)
  have htail := erfReal_tail_lower hqr
  have hle1 : erfReal (q : ℝ) ≤ 1 := (abs_le.mp (abs_erfReal_le_one (q : ℝ))).2
  unfold erfTailNonneg
  dsimp only
  refine ⟨hlo.1.trans (by exact_mod_cast htail), ?_⟩
  simp only [EBound.toEReal_finite, BinaryGrid.value_scale]
  exact_mod_cast hle1

/-- Taylor-series enclosure for `erf(q)` on `q ≥ 0` at working precision `pWork`. -/
def erfTaylorEncl (pWork nTerms : Nat) (q : ℚ) : SInterval :=
  let (acc, uN) := erfTaylorRec pWork q nTerms
  let rem := SInterval.div pWork uN (SInterval.ofInt pWork ((2 * nTerms + 1 : Nat) : Int))
  let err := SInterval.union rem (SInterval.neg rem)
  SInterval.mul pWork (twoOverSqrtPiInterval pWork) (SInterval.add acc err)

theorem mem_erfTaylorEncl (pWork nTerms : Nat) {q : ℚ} (hq : 0 ≤ q) :
    SInterval.mem pWork (erfReal (q : ℝ)) (erfTaylorEncl pWork nTerms q) := by
  have hqr : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hrec := mem_erfTaylorRec pWork q nTerms
  set rem := SInterval.div pWork (erfTaylorRec pWork q nTerms).2
    (SInterval.ofInt pWork ((2 * nTerms + 1 : Nat) : Int))
  have hden : SInterval.mem pWork ((2 * nTerms + 1 : Nat) : ℝ)
      (SInterval.ofInt pWork ((2 * nTerms + 1 : Nat) : Int)) := by
    simpa using SInterval.mem_ofInt pWork ((2 * nTerms + 1 : Nat) : Int)
  have hrem : SInterval.mem pWork
      ((q : ℝ) ^ (2 * nTerms + 1) / ((nTerms.factorial : ℝ) * (2 * nTerms + 1 : ℕ))) rem := by
    have hd := SInterval.mem_div hrec.2 hden
    rwa [div_div] at hd
  have hdiff := erfReal_taylor_bound hqr nTerms
  have herr := mem_sym_of_abs_le hrem hdiff
  have hint := SInterval.mem_add hrec.1 herr
  have hint_eq : (∑ k ∈ Finset.range nTerms,
      (-1 : ℝ) ^ k * (q : ℝ) ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1 : ℕ))) +
      ((∫ t in (0 : ℝ)..(q : ℝ), Real.exp (-t ^ 2)) -
      ∑ k ∈ Finset.range nTerms,
      (-1 : ℝ) ^ k * (q : ℝ) ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1 : ℕ))) =
      ∫ t in (0 : ℝ)..(q : ℝ), Real.exp (-t ^ 2) := by ring
  rw [hint_eq] at hint
  have hmul := SInterval.mem_mul (mem_twoOverSqrtPiInterval pWork) hint
  change SInterval.mem pWork (erfReal (q : ℝ)) (erfTaylorEncl pWork nTerms q)
  unfold erfTaylorEncl
  exact hmul

/-- Point enclosure of `erf(q)` for `q ≥ 0` using Taylor series on `(0, 4]` and the
    exponential tail bound for `q > 4`, clamped to `[0, 1]`. -/
def erfPointNonneg (p terms : Nat) (q : ℚ) : SInterval :=
  if q ≤ 0 then SInterval.zero
  else
    let pWork := p + 48
    let raw :=
      if q ≤ 4 then
        let nTerms := terms + 5 * q.ceil.toNat ^ 2 + 12
        erfTaylorEncl pWork nTerms q
      else
        erfTailNonneg pWork q
    SInterval.coarsen 48 (SInterval.join raw (SInterval.unitInterval pWork))

theorem mem_erfPointNonneg (p terms : Nat) {q : ℚ} (hq : 0 ≤ q) :
    SInterval.mem p (erfReal (q : ℝ)) (erfPointNonneg p terms q) := by
  unfold erfPointNonneg
  dsimp only
  by_cases hq0 : q ≤ 0
  · have hqeq : q = 0 := le_antisymm hq0 hq
    subst hqeq
    simp [SInterval.mem_zero_iff]
  simp only [hq0, ↓reduceIte]
  have hqpos : 0 < q := lt_of_not_ge hq0
  have hqr : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  apply SInterval.mem_coarsen
  apply SInterval.mem_join _ (SInterval.mem_unitInterval (erfReal_nonneg hqr)
    ((abs_le.mp (abs_erfReal_le_one _)).2))
  by_cases hq4 : q ≤ 4
  · simp only [hq4, ↓reduceIte]
    exact mem_erfTaylorEncl (p + 48) (terms + 5 * q.ceil.toNat ^ 2 + 12) hq
  · simp only [hq4, ↓reduceIte]
    exact mem_erfTailNonneg (pWork := p + 48) hqpos

/-- Point enclosure of `erf(q)` for any rational `q : ℚ` using odd symmetry. -/
def erfPoint (p terms : Nat) (q : ℚ) : SInterval :=
  if q < 0 then SInterval.neg (erfPointNonneg p terms (-q))
  else erfPointNonneg p terms q

theorem mem_erfPoint (p terms : Nat) (q : ℚ) :
    SInterval.mem p (erfReal (q : ℝ)) (erfPoint p terms q) := by
  unfold erfPoint
  by_cases hq : q < 0
  · simp only [hq, ↓reduceIte]
    have hmem := SInterval.mem_neg (mem_erfPointNonneg p terms (q := -q) (by linarith))
    simpa [erfReal_neg] using hmem
  · simp only [hq, ↓reduceIte]
    exact mem_erfPointNonneg p terms (le_of_not_gt hq)

/-- Monotone `SInterval` enclosure of `erf`, clamped to `[-1, 1]` and preserving sharp
    half-infinite ray bounds. -/
def erfInterval (p terms : Nat) (I : SInterval) : SInterval :=
  if I.isEmpty then SInterval.empty
  else
    let res := match I with
      | ⟨.finite a, .finite b⟩ =>
          if a == b then erfPoint p terms (BinaryGrid.toRat p a)
          else
            ⟨(erfPoint p terms (BinaryGrid.toRat p a)).lo,
             (erfPoint p terms (BinaryGrid.toRat p b)).hi⟩
      | ⟨.finite a, .posInf⟩ =>
          ⟨(erfPoint p terms (BinaryGrid.toRat p a)).lo, .finite (BinaryGrid.scale p)⟩
      | ⟨.negInf, .finite b⟩ =>
          ⟨.finite (-BinaryGrid.scale p), (erfPoint p terms (BinaryGrid.toRat p b)).hi⟩
      | _ => SInterval.unitSym p
    SInterval.join res (SInterval.unitSym p)

theorem mem_erfInterval {p terms : Nat} {x : ℝ} {I : SInterval} (hx : SInterval.mem p x I) :
    SInterval.mem p (erfReal x) (erfInterval p terms I) := by
  unfold erfInterval
  by_cases hemp : I.isEmpty = true
  · exact False.elim (SInterval.not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  have hunit := SInterval.mem_unitSym (p := p) (abs_le.mp (abs_erfReal_le_one x)).1
    (abs_le.mp (abs_erfReal_le_one x)).2
  apply SInterval.mem_join _ hunit
  match I with
  | ⟨.finite a, .finite b⟩ =>
      dsimp only
      have ha : (BinaryGrid.toRat p a : ℝ) ≤ x := by
        have := hx.1; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
      have hb : x ≤ (BinaryGrid.toRat p b : ℝ) := by
        have := hx.2; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
      by_cases hab : (a == b) = true
      · simp only [hab, ↓reduceIte]
        have hEq : a = b := beq_iff_eq.mp hab
        subst hEq
        have hxEq : x = (BinaryGrid.toRat p a : ℝ) := le_antisymm hb ha
        rw [hxEq]
        exact mem_erfPoint p terms (BinaryGrid.toRat p a)
      · simp only [hab, Bool.false_eq_true, ↓reduceIte]
        have hpa := mem_erfPoint p terms (BinaryGrid.toRat p a)
        have hpb := mem_erfPoint p terms (BinaryGrid.toRat p b)
        have hlo : (erfReal (BinaryGrid.toRat p a : ℝ) : EReal) ≤ (erfReal x : EReal) := by
          exact_mod_cast erfReal_mono ha
        have hhi : (erfReal x : EReal) ≤ (erfReal (BinaryGrid.toRat p b : ℝ) : EReal) := by
          exact_mod_cast erfReal_mono hb
        exact ⟨hpa.1.trans hlo, hhi.trans hpb.2⟩
  | ⟨.finite a, .posInf⟩ =>
      dsimp only
      have ha : (BinaryGrid.toRat p a : ℝ) ≤ x := by
        have := hx.1; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
      have hpa := mem_erfPoint p terms (BinaryGrid.toRat p a)
      have hlo : (erfReal (BinaryGrid.toRat p a : ℝ) : EReal) ≤ (erfReal x : EReal) := by
        exact_mod_cast erfReal_mono ha
      exact ⟨hpa.1.trans hlo, hunit.2⟩
  | ⟨.negInf, .finite b⟩ =>
      dsimp only
      have hb : x ≤ (BinaryGrid.toRat p b : ℝ) := by
        have := hx.2; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
      have hpb := mem_erfPoint p terms (BinaryGrid.toRat p b)
      have hhi : (erfReal x : EReal) ≤ (erfReal (BinaryGrid.toRat p b : ℝ) : EReal) := by
        exact_mod_cast erfReal_mono hb
      exact ⟨hunit.1, hhi.trans hpb.2⟩
  | ⟨.negInf, .posInf⟩ | ⟨.negInf, .negInf⟩ | ⟨.posInf, _⟩ | ⟨.finite _, .negInf⟩ =>
      exact hunit

/-- Arbitrary-order error function `erf` on `Carrier s`, computed via ODE
    `erf'(x) = (2 / √π) * exp (-x^2)` using `Carrier.exp`, `Carrier.derivJet`, and
    `Carrier.integrateJet`. -/
def erf (p terms : Nat) : (s : Shape) → Carrier s → Carrier s
  | [], I => erfInterval p terms I
  | 0 :: ds, a =>
      let v0 := erf p terms ds (a.get ⟨0, Nat.zero_lt_succ 0⟩)
      Jet.ofFn a.smooth fun _ => v0
  | (m + 1) :: ds, a =>
      let v0 := erf p terms ds (a.get ⟨0, Nat.zero_lt_succ (m + 1)⟩)
      if !a.smooth then
        Jet.ofFn false fun k => if k.1 = 0 then v0 else Carrier.realLine ds
      else
        let aTrunc : Carrier (m :: ds) := Carrier.trunc a
        let negSq := Carrier.neg (m :: ds) (Carrier.pow p (m :: ds) aTrunc 2)
        let gauss := Carrier.exp p terms (m :: ds) negSq
        let c := Carrier.ofSInterval (m :: ds) (twoOverSqrtPiInterval p)
        let weight := Carrier.mul p (m :: ds) c gauss
        let rhs := Carrier.mul p (m :: ds) weight (Carrier.derivJet p a)
        Carrier.integrateJet p v0 rhs

theorem soundAt_erf {p terms : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (erf p terms s a) x₀ (fun x => erfReal (f x)) := by
  induction s with
  | nil =>
      cases x₀
      simpa [SoundAt, erf] using mem_erfInterval ha
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      cases d with
      | zero =>
          unfold erf
          dsimp only
          have hv0 := ih ha.1
          refine ⟨by simpa using hv0, fun hsm => ?_⟩
          have hsa : a.smooth = true := by simpa using hsm
          obtain ⟨hconta, hcda, _⟩ := ha.2 hsa
          refine ⟨(hasDerivAt_erfReal _).continuousAt.comp hconta, ?_, fun k => ?_⟩
          · filter_upwards [hcda] with y hya
            exact ((contDiff_erfReal 0).contDiffAt).comp t₀ hya
          · have hk0 : k.1 = 0 := Nat.lt_one_iff.mp k.2
            have heq : k = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext hk0
            subst heq
            simpa using hv0
      | succ m =>
          unfold erf
          dsimp only
          have hv0 := ih ha.1
          by_cases hsa : a.smooth = true
          · simp only [hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hconta, hcda, _⟩ := ha.2 hsa
            set aTrunc : Carrier (m :: ds) := Carrier.trunc a
            set negSq := Carrier.neg (m :: ds) (Carrier.pow p (m :: ds) aTrunc 2)
            set gauss := Carrier.exp p terms (m :: ds) negSq
            set c := Carrier.ofSInterval (m :: ds) (twoOverSqrtPiInterval p)
            set weight := Carrier.mul p (m :: ds) c gauss
            set rhs := Carrier.mul p (m :: ds) weight (Carrier.derivJet p a)
            have hweight : SoundAt p (m :: ds) weight (t₀, y₀)
                (fun q => (2 / Real.sqrt Real.pi) * Real.exp (-(f q) ^ 2)) :=
              Carrier.soundAt_mul
                (Carrier.soundAt_ofSInterval (s := m :: ds) (mem_twoOverSqrtPiInterval p) (t₀, y₀))
                (Carrier.soundAt_exp (Carrier.soundAt_neg
                  (Carrier.soundAt_pow (Carrier.soundAt_trunc ha) 2)))
            have hweight_sm : weight.smooth = true := by
              have hnsq_sm : negSq.smooth = true := by
                cases m <;> simp [negSq, Carrier.neg, Carrier.pow, Carrier.square, aTrunc,
                  Carrier.trunc, hsa]
              have hgauss_sm : gauss.smooth = true := by
                simp [gauss, Carrier.exp, hnsq_sm]
              simp [weight, Carrier.mul, c, Carrier.ofSInterval, hgauss_sm]
            obtain ⟨_, _, hcw⟩ := hweight.2 hweight_sm
            refine Carrier.soundAt_integrateJet_of_coeffs (h := fun q => erfReal (f q)) hv0
              (fun _ j => ?_)
              (fun _ => (hasDerivAt_erfReal _).continuousAt.comp hconta)
              (fun _ => by
                filter_upwards [hcda] with y hya
                exact ((contDiff_erfReal (m + 1)).contDiffAt).comp t₀ hya)
            have hrhs_j : SoundAt p ds (rhs.get j) y₀
                (fun y => ∑ i ∈ Finset.range (j.1 + 1),
                  taylorCoeff i (fun τ => (2 / Real.sqrt Real.pi) * Real.exp (-(f (τ, y)) ^ 2)) t₀ *
                    taylorCoeff (j.1 - i) (fun τ => deriv (fun σ => f (σ, y)) τ) t₀) := by
              have hda_sm : (Carrier.derivJet p a).smooth = true := hsa
              simp only [rhs, Carrier.mul, hweight_sm, hda_sm, Bool.and_self, ↓reduceIte, Jet.get_ofFn]
              apply Carrier.soundAt_sumRange
              intro i hi
              exact Carrier.soundAt_mul (hcw ⟨i, by omega⟩)
                (Carrier.soundAt_derivJet_get ha hsa ⟨j.1 - i, by omega⟩)
            refine soundAt_congr ?_ hrhs_j
            filter_upwards [hcda] with y hya
            have hj_le : ((j.1 + 1 : Nat) : WithTop ℕ∞) ≤ ((m + 1 : Nat) : WithTop ℕ∞) := by
              exact_mod_cast j.2
            have hfm : ContDiffAt ℝ ((j.1 : WithTop ℕ∞) + 1) (fun τ => f (τ, y)) t₀ := by
              simpa [Nat.cast_add, Nat.cast_one] using hya.of_le hj_le
            have h1 : ContDiffAt ℝ (1 : Nat) (fun τ => f (τ, y)) t₀ :=
              hfm.of_le (by exact_mod_cast Nat.succ_pos j.1)
            have hev : deriv (fun τ => erfReal (f (τ, y))) =ᶠ[nhds t₀]
                (fun τ => ((2 / Real.sqrt Real.pi) * Real.exp (-(f (τ, y)) ^ 2)) *
                  deriv (fun σ => f (σ, y)) τ) := by
              filter_upwards [h1.eventually (by simp)] with τ hτ
              have hτd := hτ.differentiableAt (by simp)
              have hd : HasDerivAt (fun σ => erfReal (f (σ, y)))
                  (((2 / Real.sqrt Real.pi) * Real.exp (-(f (τ, y)) ^ 2)) *
                    deriv (fun σ => f (σ, y)) τ) τ := by
                simpa [Function.comp_def] using
                  (hasDerivAt_erfReal (f (τ, y))).comp τ hτd.hasDerivAt
              exact hd.deriv
            have hfk : ContDiffAt ℝ j.1 (fun τ => f (τ, y)) t₀ :=
              hfm.of_le (by exact_mod_cast Nat.le_succ j.1)
            have hw : ContDiffAt ℝ j.1
                (fun τ => (2 / Real.sqrt Real.pi) * Real.exp (-(f (τ, y)) ^ 2)) t₀ :=
              contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp t₀ (hfk.pow 2).neg)
            rw [taylorCoeff_congr hev, taylorCoeff_mul hw (hfm.derivWithin le_rfl)]
          · simp only [hsa, Bool.not_false, ↓reduceIte]
            refine ⟨by simpa using hv0, fun h => by simp at h⟩


end Smooth.Probability
