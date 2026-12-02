module

public import Smooth.Core.JetElementary
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Verified Special Functions and Unbounded Expectations (`Smooth.Probability`)

Implements verified special functions and rigorous unbounded expectations with simultaneous
Mathlib `Integrable` / `Summable` proofs:

1. **Special Functions (`SInterval` + arbitrary-order `Carrier s`)**:
   - `positivePow`: `x ^ a = exp (a * log x)` for strictly positive `x`, with `soundAt_positivePow`.
   - `erf`: `erfReal x = (2 / √π) * ∫ t in 0..x, exp (-t^2)` with monotone, clamped `SInterval`
     enclosure (`erfInterval`) and arbitrary-order `Carrier s` ODE jet via `Carrier.integrateJet`.
   - `gammaFn` / `logGamma`: verified enclosures on `(0, ∞)` against `Real.Gamma`, using
     recurrence `Gamma (x + 1) = x * Gamma x`, convexity/monotonicity on `(0, 1]` and `[2, ∞)`,
     and verified Euler-integral Taylor quadrature + exponential tail on `[1, 2]`.

2. **Unbounded Expectations**:
   - `gaussianIntegral` / `gaussianIntegralOf`: global derivative-tower polynomial growth bound,
     exact Gaussian moment fast path (`E[X^(2m)] = (2m - 1)‼`, `E[X^(2m+1)] = 0`), explicit
     tail moment bounds on `(-∞, -R]` and `[R, +∞)`, and central Taylor quadrature on `[-R, R]`.
   - `poissonExpectation`: prefix sum `0 .. N` + geometric-ratio factorial tail bound, proving
     `Summable` and the rate-derivative identity `HasDerivAt ... = E_λ[f(K + 1) - f(K)]`.
   - `gammaExpectation` / `gammaExpectationOf`: analytic Taylor integration near `0`, regular Taylor
     quadrature on `[ε, R]`, and incomplete-gamma tail bound on `(R, ∞)`, proving `IntegrableOn`.
-/

namespace Smooth.Probability

open Smooth
open FloatLib.Numerics.Interval
open MeasureTheory
open scoped Nat Topology

/-! ### Partitions and Local Taylor Quadrature -/

/-- Check that `cells` is an adjacent, non-decreasing grid partition of `[lo, hi]`. -/
def isValidPartition (lo hi : Int) : List (Int × Int) → Bool
  | [] => decide (lo = hi)
  | (a, b) :: rest => decide (a = lo ∧ a ≤ b) && isValidPartition b hi rest

/-- Build a uniform partition of `[lo, hi]` into `2 ^ depth` grid subintervals. -/
def uniformPartition (depth : Nat) (lo hi : Int) : List (Int × Int) :=
  match depth with
  | 0 => [(lo, hi)]
  | d + 1 =>
      let m := (lo + hi) / 2
      uniformPartition d lo m ++ uniformPartition d m hi

private theorem isValidPartition_append {a b c : Int} {xs ys : List (Int × Int)}
    (hx : isValidPartition a b xs = true) (hy : isValidPartition b c ys = true) :
    isValidPartition a c (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
      simp only [isValidPartition, decide_eq_true_eq] at hx
      simpa [hx] using hy
  | cons cell rest ih =>
      rcases cell with ⟨u, v⟩
      simp only [List.cons_append, isValidPartition, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
      exact ⟨hx.1, ih hx.2⟩

theorem isValidPartition_uniformPartition (depth : Nat) {lo hi : Int} (h : lo ≤ hi) :
    isValidPartition lo hi (uniformPartition depth lo hi) = true := by
  induction depth generalizing lo hi with
  | zero => simp [uniformPartition, isValidPartition, h]
  | succ d ih =>
      simp only [uniformPartition]
      have h1 : lo ≤ (lo + hi) / 2 := by omega
      have h2 : (lo + hi) / 2 ≤ hi := by omega
      exact isValidPartition_append (ih h1) (ih h2)

theorem mem_uniformPartition_bounds (depth : Nat) {lo hi : Int} (h : lo ≤ hi) :
    ∀ c ∈ uniformPartition depth lo hi, lo ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ hi := by
  induction depth generalizing lo hi with
  | zero =>
      intro c hc
      simp only [uniformPartition, List.mem_singleton] at hc
      subst hc
      exact ⟨le_rfl, h, le_rfl⟩
  | succ d ih =>
      intro c hc
      simp only [uniformPartition, List.mem_append] at hc
      have h1 : lo ≤ (lo + hi) / 2 := by omega
      have h2 : (lo + hi) / 2 ≤ hi := by omega
      rcases hc with hl | hr
      · obtain ⟨a1, a2, a3⟩ := ih h1 c hl
        exact ⟨a1, a2, a3.trans h2⟩
      · obtain ⟨a1, a2, a3⟩ := ih h2 c hr
        exact ⟨h1.trans a1, a2, a3⟩

private theorem le_of_isValidPartition {lo hi : Int} {cells : List (Int × Int)}
    (hpart : isValidPartition lo hi cells = true) : ∀ c ∈ cells, c.1 ≤ c.2 := by
  induction cells generalizing lo with
  | nil => intro c hc; simp at hc
  | cons c rest ih =>
      rcases c with ⟨a, b⟩
      simp only [isValidPartition, Bool.and_eq_true, decide_eq_true_eq] at hpart
      intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hmem
      · exact hpart.1.2
      · exact ih hpart.2 c' hmem

private theorem intervalIntegrable_of_partition {p : Nat} {lo hi : Int}
    {cells : List (Int × Int)} (hpart : isValidPartition lo hi cells = true)
    {f : ℝ → ℝ}
    (hint : ∀ c ∈ cells,
      IntervalIntegrable f volume (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) :
    IntervalIntegrable f volume (BinaryGrid.value p lo) (BinaryGrid.value p hi) := by
  induction cells generalizing lo with
  | nil =>
      simp only [isValidPartition, decide_eq_true_eq] at hpart
      subst hpart
      exact IntervalIntegrable.refl
  | cons c rest ih =>
      rcases c with ⟨a, b⟩
      simp only [isValidPartition, Bool.and_eq_true, decide_eq_true_eq] at hpart
      rcases hpart with ⟨⟨rfl, _⟩, hrest⟩
      exact (hint (a, b) (by simp)).trans (ih hrest (fun c hc => hint c (by simp [hc])))

theorem integral_eq_sum_partition {p : Nat} {lo hi : Int} {cells : List (Int × Int)}
    (hpart : isValidPartition lo hi cells = true)
    {f : ℝ → ℝ}
    (hint : ∀ c ∈ cells,
      IntervalIntegrable f volume (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) :
    (∫ x in BinaryGrid.value p lo..BinaryGrid.value p hi, f x) =
      (cells.map fun c => ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f x).sum := by
  induction cells generalizing lo with
  | nil =>
      simp only [isValidPartition, decide_eq_true_eq] at hpart
      subst hpart
      simp
  | cons c rest ih =>
      rcases c with ⟨a, b⟩
      simp only [isValidPartition, Bool.and_eq_true, decide_eq_true_eq] at hpart
      rcases hpart with ⟨⟨rfl, _⟩, hrest⟩
      have h1 : IntervalIntegrable f volume (BinaryGrid.value p a) (BinaryGrid.value p b) :=
        hint (a, b) (by simp)
      have h2_all : ∀ c ∈ rest,
          IntervalIntegrable f volume (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) :=
        fun c hc => hint c (by simp [hc])
      have h2 : IntervalIntegrable f volume (BinaryGrid.value p b) (BinaryGrid.value p hi) :=
        intervalIntegrable_of_partition hrest h2_all
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ih hrest h2_all]
      simp

/-- Naive Riemann cell enclosure `(b - a) * f([a, b])` on grid `p`. -/
def riemannCell (p : Nat) (a b : Int) (valI : SInterval) : SInterval :=
  SInterval.mul p (SInterval.point (b - a)) valI

theorem mem_riemannCell {p : Nat} {a b : Int} (hab : a ≤ b) {f : ℝ → ℝ} {valI : SInterval}
    (hint : IntervalIntegrable f volume (BinaryGrid.value p a) (BinaryGrid.value p b))
    (hval : ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
      SInterval.mem p (f x) valI) :
    SInterval.mem p (∫ x in BinaryGrid.value p a..BinaryGrid.value p b, f x)
      (riemannCell p a b valI) := by
  have habR : BinaryGrid.value p a ≤ BinaryGrid.value p b :=
    (BinaryGrid.value_le_value_iff p a b).2 hab
  by_cases heq : a = b
  · subst heq
    simp only [intervalIntegral.integral_same, riemannCell, sub_self]
    have hfa := hval (BinaryGrid.value p a) ⟨le_rfl, le_rfl⟩
    have hmul := SInterval.mem_mul (by rw [SInterval.mem_point_iff, BinaryGrid.value_zero]) hfa
    simpa only [zero_mul] using hmul
  · have hltR : BinaryGrid.value p a < BinaryGrid.value p b :=
      (BinaryGrid.value_lt_value_iff p a b).2 (by omega)
    have hdiff_pos : 0 < BinaryGrid.value p b - BinaryGrid.value p a := sub_pos.mpr hltR
    have hmean : SInterval.mem p
        ((∫ x in BinaryGrid.value p a..BinaryGrid.value p b, f x) /
          (BinaryGrid.value p b - BinaryGrid.value p a)) valI := by
      refine ⟨?_, ?_⟩
      · cases hlo : valI.lo with
        | negInf => simp
        | posInf =>
            have hfa := (hval (BinaryGrid.value p a) ⟨le_rfl, habR⟩).1
            simp [hlo] at hfa
        | finite l =>
            simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
            rw [le_div_iff₀ hdiff_pos]
            have hmono := intervalIntegral.integral_mono_on habR intervalIntegrable_const hint
              (fun x hx => by
                have := (hval x hx).1
                simp [hlo] at this
                exact this)
            simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
      · cases hhi : valI.hi with
        | posInf => simp
        | negInf =>
            have hfa := (hval (BinaryGrid.value p a) ⟨le_rfl, habR⟩).2
            simp [hhi] at hfa
        | finite u =>
            simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
            rw [div_le_iff₀ hdiff_pos]
            have hmono := intervalIntegral.integral_mono_on habR hint intervalIntegrable_const
              (fun x hx => by
                have := (hval x hx).2
                simp [hhi] at this
                exact this)
            simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
    have hlen : SInterval.mem p (BinaryGrid.value p b - BinaryGrid.value p a)
        (SInterval.point (b - a)) := by
      rw [SInterval.mem_point_iff, BinaryGrid.value_sub]
    have hmul := SInterval.mem_mul hlen hmean
    rw [mul_div_cancel₀ _ (ne_of_gt hdiff_pos)] at hmul
    exact hmul

private theorem integral_sub_mid_pow (a b : ℝ) (k : Nat) :
    (∫ x in a..b, (x - (a + b) / 2) ^ k) =
      if k % 2 = 0 then (b - a) ^ (k + 1) / ((2 : ℝ) ^ k * ((k + 1 : Nat) : ℝ)) else 0 := by
  have h1 := intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ k)
    ((a + b) / 2) (a := a) (b := b)
  rw [h1, integral_pow]
  have hlo : a - (a + b) / 2 = -((b - a) / 2) := by ring
  have hhi : b - (a + b) / 2 = (b - a) / 2 := by ring
  rw [hlo, hhi]
  by_cases heven : k % 2 = 0
  · simp only [heven, ↓reduceIte]
    have hodd : Odd (k + 1) := (Nat.even_iff.mpr heven).add_one
    rw [hodd.neg_pow, sub_neg_eq_add, ← two_mul, div_pow]
    have hk1 : ((k + 1 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [pow_succ']
    field_simp [hk1, h2]
    push_cast
    ring
  · simp only [heven, ↓reduceIte]
    have hev1 : Even (k + 1) := (Nat.odd_iff.mpr (by omega)).add_one
    rw [hev1.neg_pow, sub_self, zero_div]

private theorem integral_abs_sub_mid_pow {a b : ℝ} (hab : a ≤ b) (j : Nat) :
    (∫ x in a..b, |x - (a + b) / 2| ^ j) =
      (b - a) ^ (j + 1) / ((2 : ℝ) ^ j * ((j + 1 : Nat) : ℝ)) := by
  set m := (a + b) / 2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have hsplit : (∫ x in a..b, |x - m| ^ j) =
      (∫ x in a..m, |x - m| ^ j) + (∫ x in m..b, |x - m| ^ j) := by
    rw [intervalIntegral.integral_add_adjacent_intervals]
    · exact ((continuous_id.sub continuous_const).abs.pow j).intervalIntegrable a m
    · exact ((continuous_id.sub continuous_const).abs.pow j).intervalIntegrable m b
  rw [hsplit]
  have hleft : (∫ x in a..m, |x - m| ^ j) = ∫ x in a..m, (m - x) ^ j := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [Set.uIcc_of_le ham] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
  have hright : (∫ x in m..b, |x - m| ^ j) = ∫ x in m..b, (x - m) ^ j := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [Set.uIcc_of_le hmb] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  rw [hleft, hright]
  have hr : (∫ x in m..b, (x - m) ^ j) = ((b - a) / 2) ^ (j + 1) / ((j + 1 : Nat) : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ j) m, integral_pow]
    have h1 : b - m = (b - a) / 2 := by simp [m]; ring
    have h2 : m - m = 0 := sub_self m
    rw [h1, h2, zero_pow (Nat.succ_ne_zero j), sub_zero]
    push_cast; rfl
  have hl : (∫ x in a..m, (m - x) ^ j) = ((b - a) / 2) ^ (j + 1) / ((j + 1 : Nat) : ℝ) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ j) m (a := a) (b := m)
    rw [hsub, integral_pow]
    have h1 : m - a = (b - a) / 2 := by simp [m]; ring
    have h2 : m - m = 0 := sub_self m
    rw [h1, h2, zero_pow (Nat.succ_ne_zero j), sub_zero]
    push_cast; rfl
  rw [hl, hr, ← two_mul, div_pow, pow_succ']
  have hj1 : ((j + 1 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [hj1, h2]
  ring

/-- Taylor quadrature term `c_k * h^(k+1) / (2^k * (k + 1))`. -/
def taylorTerm (p : Nat) (hI : SInterval) (k : Nat) (ck : SInterval) : SInterval :=
  let num := SInterval.mul p ck (SInterval.pow p hI (k + 1))
  let denom := SInterval.ofInt p ((k + 1 : Nat) : Int)
  SInterval.mulPow2 (-(k : Int)) (SInterval.div p num denom)

theorem mem_taylorTerm {p : Nat} {h c : ℝ} {hI ck : SInterval} (k : Nat)
    (hh : SInterval.mem p h hI) (hc : SInterval.mem p c ck) :
    SInterval.mem p (c * (h ^ (k + 1) / ((2 : ℝ) ^ k * ((k + 1 : Nat) : ℝ))))
      (taylorTerm p hI k ck) := by
  unfold taylorTerm
  have hnum := SInterval.mem_mul hc (SInterval.mem_pow hh (k + 1))
  have hden : SInterval.mem p ((k + 1 : Nat) : ℝ) (SInterval.ofInt p ((k + 1 : Nat) : Int)) := by
    have := SInterval.mem_ofInt p ((k + 1 : Nat) : Int)
    exact_mod_cast this
  have hdiv := SInterval.mem_div hnum hden
  have hpow := SInterval.mem_mulPow2 (-(k : Int)) hdiv
  have heq : c * h ^ (k + 1) / ((k + 1 : Nat) : ℝ) * (2 : ℝ) ^ (-(k : Int)) =
      c * (h ^ (k + 1) / ((2 : ℝ) ^ k * ((k + 1 : Nat) : ℝ))) := by
    rw [zpow_neg, zpow_natCast]
    ring
  rwa [heq] at hpow

/-- Order-`n` Taylor quadrature cell on `[a, b]` intersected with `riemannCell`. -/
def taylorQuadCell (p n : Nat) (a b : Int)
    (midJet : Carrier [n]) (cellJet : Carrier [n + 1]) : SInterval :=
  let naive := riemannCell p a b (cellJet.get ⟨0, Nat.zero_lt_succ (n + 1)⟩)
  if !midJet.smooth || !cellJet.smooth then
    naive
  else
    let hI := SInterval.point (b - a)
    let polySum := (List.range (n + 1)).foldl (fun acc k =>
      if hk : k < n + 1 then
        if k % 2 = 0 then
          SInterval.add acc (taylorTerm p hI k (midJet.get ⟨k, hk⟩))
        else acc
      else acc) SInterval.zero
    let j := n + 1
    let cj := cellJet.get ⟨j, Nat.lt_succ_self j⟩
    let remCoeff := if j % 2 = 0 then cj else SInterval.union cj (SInterval.neg cj)
    let rem := taylorTerm p hI j remCoeff
    SInterval.join naive (SInterval.add polySum rem)

theorem mem_taylorQuadCell {p n : Nat} {a b : Int} (hab : a ≤ b)
    {f : ℝ → ℝ} {midJet : Carrier [n]} {cellJet : Carrier [n + 1]}
    (hint : IntervalIntegrable f volume (BinaryGrid.value p a) (BinaryGrid.value p b))
    (hmid : SoundAt p [n] midJet ((BinaryGrid.value p a + BinaryGrid.value p b) / 2, ())
      (fun q => f q.1))
    (hcell : ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
      SoundAt p [n + 1] cellJet (x, ()) (fun q => f q.1)) :
    SInterval.mem p (∫ x in BinaryGrid.value p a..BinaryGrid.value p b, f x)
      (taylorQuadCell p n a b midJet cellJet) := by
  have hnaive : SInterval.mem p (∫ x in BinaryGrid.value p a..BinaryGrid.value p b, f x)
      (riemannCell p a b (cellJet.get ⟨0, Nat.zero_lt_succ (n + 1)⟩)) :=
    mem_riemannCell hab hint (fun x hx => (hcell x hx).1)
  unfold taylorQuadCell
  dsimp only
  by_cases hsm : (!midJet.smooth || !cellJet.smooth) = true
  · simp only [hsm, ↓reduceIte]
    exact hnaive
  simp only [hsm, Bool.false_eq_true, ↓reduceIte]
  apply SInterval.mem_join hnaive
  have ⟨hsm_mid, hsm_cell⟩ : midJet.smooth = true ∧ cellJet.smooth = true := by
    cases hm : midJet.smooth <;> cases hc : cellJet.smooth <;> simp [hm, hc] at hsm ⊢
  set va := BinaryGrid.value p a
  set vb := BinaryGrid.value p b
  set m := (va + vb) / 2
  have habR : va ≤ vb := (BinaryGrid.value_le_value_iff p a b).2 hab
  have hm_mem : m ∈ Set.Icc va vb := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hcd_on : ContDiffOn ℝ (n + 1) f (Set.Icc va vb) := fun x hx =>
    (((hcell x hx).2 hsm_cell).2.1).self_of_nhds.contDiffWithinAt
  let P : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (n + 1), taylorCoeff k f m * (x - m) ^ k
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  have hP_int : IntervalIntegrable P volume va vb := hP_cont.intervalIntegrable va vb
  have hsplit : (∫ x in va..vb, f x) = (∫ x in va..vb, P x) + (∫ x in va..vb, (f x - P x)) := by
    rw [← intervalIntegral.integral_add hP_int (hint.sub hP_int)]
    congr 1; funext x; ring
  rw [hsplit]
  apply SInterval.mem_add
  · have hP_eq : (∫ x in va..vb, P x) =
        ∑ k ∈ Finset.range (n + 1),
          if k % 2 = 0 then
            taylorCoeff k f m * ((vb - va) ^ (k + 1) / ((2 : ℝ) ^ k * ((k + 1 : Nat) : ℝ)))
          else 0 := by
      simp only [P]
      have hsum_int : ∀ r : Nat,
          (∫ x in va..vb, ∑ k ∈ Finset.range r, taylorCoeff k f m * (x - m) ^ k) =
          ∑ k ∈ Finset.range r, ∫ x in va..vb, taylorCoeff k f m * (x - m) ^ k := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
            simp only [Finset.sum_range_succ]
            have h1 : IntervalIntegrable (fun x => ∑ k ∈ Finset.range r,
                taylorCoeff k f m * (x - m) ^ k) volume va vb :=
              Continuous.intervalIntegrable (by fun_prop) va vb
            have h2 : IntervalIntegrable (fun x => taylorCoeff r f m * (x - m) ^ r)
                volume va vb :=
              Continuous.intervalIntegrable (by fun_prop) va vb
            rw [intervalIntegral.integral_add h1 h2, ih]
      rw [hsum_int (n + 1)]
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_sub_mid_pow va vb k]
      split_ifs <;> ring
    rw [hP_eq]
    have hlen : SInterval.mem p (vb - va) (SInterval.point (b - a)) := by
      rw [SInterval.mem_point_iff, BinaryGrid.value_sub]
    suffices ∀ (r : Nat) (_hr : r ≤ n + 1),
        SInterval.mem p
          (∑ k ∈ Finset.range r,
            if k % 2 = 0 then
              taylorCoeff k f m * ((vb - va) ^ (k + 1) / ((2 : ℝ) ^ k * ((k + 1 : Nat) : ℝ)))
            else 0)
          ((List.range r).foldl (fun acc k =>
            if hk : k < n + 1 then
              if k % 2 = 0 then
                SInterval.add acc (taylorTerm p (SInterval.point (b - a)) k (midJet.get ⟨k, hk⟩))
              else acc
            else acc) SInterval.zero) by
      exact this (n + 1) le_rfl
    intro r hr
    induction r with
    | zero => simp [SInterval.mem_zero_iff]
    | succ r ihr =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ]
        have hr_lt : r < n + 1 := hr
        simp only [hr_lt, ↓reduceDIte]
        by_cases hev : r % 2 = 0
        · simp only [hev, ↓reduceIte]
          have hck : SInterval.mem p (taylorCoeff r f m) (midJet.get ⟨r, hr_lt⟩) :=
            (hmid.2 hsm_mid).2.2 ⟨r, hr_lt⟩
          exact SInterval.mem_add (ihr (Nat.le_of_succ_le hr)) (mem_taylorTerm r hlen hck)
        · simp only [hev, ↓reduceIte, add_zero]
          exact ihr (Nat.le_of_succ_le hr)
  · let j := n + 1
    let cj := cellJet.get ⟨j, Nat.lt_succ_self j⟩
    let remCoeff := if j % 2 = 0 then cj else SInterval.union cj (SInterval.neg cj)
    have hrem_pt : ∀ x ∈ Set.Icc va vb, ∃ ξ ∈ Set.Icc va vb,
        f x - P x = taylorCoeff j f ξ * (x - m) ^ j := by
      intro x hx
      by_cases hxm : x = m
      · refine ⟨m, hm_mem, ?_⟩
        subst hxm
        simp only [P, j, sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero]
        rw [Finset.sum_range_succ']
        simp only [taylorCoeff_zero, pow_zero, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero,
          Finset.sum_const_zero, zero_add, sub_self]
      · have hsub_uicc : Set.uIcc m x ⊆ Set.Icc va vb := Set.uIcc_subset_Icc hm_mem hx
        have hcd_uicc : ContDiffOn ℝ (n + 1) f (Set.uIcc m x) := hcd_on.mono hsub_uicc
        have hP_eq_taylor : P x = taylorWithinEval f n (Set.uIcc m x) m x := by
          rw [taylor_within_apply]
          simp only [P, smul_eq_mul]
          apply Finset.sum_congr rfl
          intro k hk
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hiter : iteratedDerivWithin k f (Set.uIcc m x) m = iteratedDeriv k f m := by
            have hu : UniqueDiffOn ℝ (Set.uIcc m x) := uniqueDiffOn_uIcc (Ne.symm hxm)
            have hcd_m : ContDiffAt ℝ k f m :=
              (((hcell m hm_mem).2 hsm_cell).2.1).self_of_nhds.of_le
                (by exact_mod_cast Nat.le_succ_of_le hk_le)
            rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
              iteratedFDerivWithin_eq_iteratedFDeriv hu hcd_m Set.left_mem_uIcc]
          rw [hiter, taylorCoeff, div_eq_inv_mul]
          ring
        obtain ⟨ξ, hξ_mem, hlag⟩ :=
          taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm hxm) hcd_uicc
        refine ⟨ξ, hsub_uicc (Set.Ioo_subset_Icc_self hξ_mem), ?_⟩
        rw [hP_eq_taylor, hlag, taylorCoeff]
        ring
    have hcj_mem : ∀ ξ ∈ Set.Icc va vb, SInterval.mem p (taylorCoeff j f ξ) cj := fun ξ hξ =>
      ((hcell ξ hξ).2 hsm_cell).2.2 ⟨j, Nat.lt_succ_self j⟩
    have hm_rem : SInterval.mem p (taylorCoeff j f m) remCoeff := by
      have hc := hcj_mem m hm_mem
      by_cases h : j % 2 = 0
      · simpa only [remCoeff, h, ↓reduceIte] using hc
      · simpa only [remCoeff, h, ↓reduceIte] using SInterval.mem_union_left hc
    have hlen : SInterval.mem p (vb - va) (SInterval.point (b - a)) := by
      rw [SInterval.mem_point_iff, BinaryGrid.value_sub]
    have hrem_int : IntervalIntegrable (fun x => f x - P x) volume va vb := hint.sub hP_int
    have hI_nonneg : 0 ≤ (vb - va) ^ (j + 1) / ((2 : ℝ) ^ j * ((j + 1 : Nat) : ℝ)) := by
      have h1 : 0 ≤ vb - va := sub_nonneg.mpr habR
      positivity
    by_cases hI_zero : (vb - va) ^ (j + 1) / ((2 : ℝ) ^ j * ((j + 1 : Nat) : ℝ)) = 0
    · have hveq : va = vb := by
        have hden : ((2 : ℝ) ^ j * ((j + 1 : Nat) : ℝ)) ≠ 0 := by positivity
        have hpow0 : (vb - va) ^ (j + 1) = 0 := (div_eq_zero_iff.mp hI_zero).resolve_right hden
        have hsub0 : vb - va = 0 := by
          by_contra hne
          exact pow_ne_zero (j + 1) hne hpow0
        linarith
      have hInt0 : (∫ x in va..vb, (f x - P x)) = 0 := by rw [hveq, intervalIntegral.integral_same]
      rw [hInt0]
      have hterm := mem_taylorTerm j hlen hm_rem
      rw [hI_zero, mul_zero] at hterm
      exact hterm
    · have hI_pos : 0 < (vb - va) ^ (j + 1) / ((2 : ℝ) ^ j * ((j + 1 : Nat) : ℝ)) :=
        lt_of_le_of_ne hI_nonneg (Ne.symm hI_zero)
      set W := (vb - va) ^ (j + 1) / ((2 : ℝ) ^ j * ((j + 1 : Nat) : ℝ))
      have hquot_mem : SInterval.mem p ((∫ x in va..vb, (f x - P x)) / W) remCoeff := by
        have hpt_bound : ∀ x ∈ Set.Icc va vb,
            (∀ l : Int, remCoeff.lo = .finite l →
              BinaryGrid.value p l * |x - m| ^ j ≤ f x - P x) ∧
            (∀ u : Int, remCoeff.hi = .finite u →
              f x - P x ≤ BinaryGrid.value p u * |x - m| ^ j) := by
          intro x hx
          obtain ⟨ξ, hξ, hfx⟩ := hrem_pt x hx
          have hξ_cj : SInterval.mem p (taylorCoeff j f ξ) cj := hcj_mem ξ hξ
          have habs_nonneg : 0 ≤ |x - m| ^ j := pow_nonneg (abs_nonneg _) j
          by_cases hjev : j % 2 = 0
          · have hpow_abs : (x - m) ^ j = |x - m| ^ j :=
              ((Nat.even_iff.mpr hjev).pow_abs (x - m)).symm
            have hrem_eq : remCoeff = cj := by simp only [remCoeff, hjev, ↓reduceIte]
            constructor
            · intro l hl
              rw [hfx, hpow_abs]
              have hlo : BinaryGrid.value p l ≤ taylorCoeff j f ξ := by
                have := hξ_cj.1; rw [← hrem_eq, hl] at this
                simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using this
              exact mul_le_mul_of_nonneg_right hlo habs_nonneg
            · intro u hu
              rw [hfx, hpow_abs]
              have hhi : taylorCoeff j f ξ ≤ BinaryGrid.value p u := by
                have := hξ_cj.2; rw [← hrem_eq, hu] at this
                simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using this
              exact mul_le_mul_of_nonneg_right hhi habs_nonneg
          · have hrem_eq : remCoeff = SInterval.union cj (SInterval.neg cj) := by
              dsimp only [remCoeff]
              exact ite_eq_right_iff.mpr fun h => absurd h hjev
            have hmem_pos : SInterval.mem p (taylorCoeff j f ξ) remCoeff := by
              rw [hrem_eq]; exact SInterval.mem_union_left hξ_cj
            have hmem_neg : SInterval.mem p (-taylorCoeff j f ξ) remCoeff := by
              rw [hrem_eq]; exact SInterval.mem_union_right (SInterval.mem_neg hξ_cj)
            have hsign : (x - m) ^ j = |x - m| ^ j ∨ (x - m) ^ j = -(|x - m| ^ j) := by
              rcases le_total 0 (x - m) with h0 | h0
              · left; rw [abs_of_nonneg h0]
              · right
                have hodd : Odd j := Nat.odd_iff.mpr (by omega)
                rw [abs_of_nonpos h0, hodd.neg_pow, neg_neg]
            constructor
            · intro l hl
              rw [hfx]
              rcases hsign with hpos | hneg
              · rw [hpos]
                have hlo : BinaryGrid.value p l ≤ taylorCoeff j f ξ := by
                  have := hmem_pos.1; rw [hl] at this
                  simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using this
                exact mul_le_mul_of_nonneg_right hlo habs_nonneg
              · rw [hneg, mul_neg, ← neg_mul]
                have hlo : BinaryGrid.value p l ≤ -taylorCoeff j f ξ := by
                  have := hmem_neg.1; rw [hl] at this
                  simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using this
                exact mul_le_mul_of_nonneg_right hlo habs_nonneg
            · intro u hu
              rw [hfx]
              rcases hsign with hpos | hneg
              · rw [hpos]
                have hhi : taylorCoeff j f ξ ≤ BinaryGrid.value p u := by
                  have := hmem_pos.2; rw [hu] at this
                  simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using this
                exact mul_le_mul_of_nonneg_right hhi habs_nonneg
              · rw [hneg, mul_neg, ← neg_mul]
                have hhi : -taylorCoeff j f ξ ≤ BinaryGrid.value p u := by
                  have := hmem_neg.2; rw [hu] at this
                  simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using this
                exact mul_le_mul_of_nonneg_right hhi habs_nonneg
        have habs_int : IntervalIntegrable (fun x => |x - m| ^ j) volume va vb :=
          ((continuous_id.sub continuous_const).abs.pow j).intervalIntegrable va vb
        have hW_eq : (∫ x in va..vb, |x - m| ^ j) = W := integral_abs_sub_mid_pow habR j
        refine ⟨?_, ?_⟩
        · cases hlo : remCoeff.lo with
          | negInf => simp
          | posInf => have := hm_rem.1; simp [hlo] at this
          | finite l =>
              simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
              rw [le_div_iff₀ hI_pos]
              have hmono := intervalIntegral.integral_mono_on habR
                (habs_int.const_mul (BinaryGrid.value p l)) hrem_int
                (fun x hx => (hpt_bound x hx).1 l hlo)
              rw [intervalIntegral.integral_const_mul, hW_eq] at hmono
              exact hmono
        · cases hhi : remCoeff.hi with
          | posInf => simp
          | negInf => have := hm_rem.2; simp [hhi] at this
          | finite u =>
              simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
              rw [div_le_iff₀ hI_pos]
              have hmono := intervalIntegral.integral_mono_on habR hrem_int
                (habs_int.const_mul (BinaryGrid.value p u))
                (fun x hx => (hpt_bound x hx).2 u hhi)
              rw [intervalIntegral.integral_const_mul, hW_eq] at hmono
              exact hmono
      have hterm := mem_taylorTerm j hlen hquot_mem
      rw [div_mul_cancel₀ _ (ne_of_gt hI_pos)] at hterm
      exact hterm

/-- Sum Taylor quadrature cell enclosures over a list of grid subintervals. -/
def sumTaylorCells (p n : Nat) (fMid : Int → Int → Carrier [n])
    (fCell : Int → Int → Carrier [n + 1]) (cells : List (Int × Int)) : SInterval :=
  cells.foldl (fun acc c =>
    SInterval.add acc (taylorQuadCell p n c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2)))
    SInterval.zero

theorem mem_sumTaylorCells {p n : Nat} {lo hi : Int} {cells : List (Int × Int)}
    (hpart : isValidPartition lo hi cells = true)
    {f : ℝ → ℝ}
    {fMid : Int → Int → Carrier [n]} {fCell : Int → Int → Carrier [n + 1]}
    (hmid : ∀ c ∈ cells, SoundAt p [n] (fMid c.1 c.2)
      ((BinaryGrid.value p c.1 + BinaryGrid.value p c.2) / 2, ()) (fun q => f q.1))
    (hcell : ∀ c ∈ cells, ∀ x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2),
      SoundAt p [n + 1] (fCell c.1 c.2) (x, ()) (fun q => f q.1))
    (hint : ∀ c ∈ cells,
      IntervalIntegrable f volume (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) :
    SInterval.mem p (∫ x in BinaryGrid.value p lo..BinaryGrid.value p hi, f x)
      (sumTaylorCells p n fMid fCell cells) := by
  rw [integral_eq_sum_partition hpart hint]
  have hle : ∀ c ∈ cells, c.1 ≤ c.2 := le_of_isValidPartition hpart
  suffices ∀ (accR : ℝ) (accI : SInterval), SInterval.mem p accR accI →
      (∀ c ∈ cells, c.1 ≤ c.2) →
      (∀ c ∈ cells, SoundAt p [n] (fMid c.1 c.2)
        ((BinaryGrid.value p c.1 + BinaryGrid.value p c.2) / 2, ()) (fun q => f q.1)) →
      (∀ c ∈ cells, ∀ x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2),
        SoundAt p [n + 1] (fCell c.1 c.2) (x, ()) (fun q => f q.1)) →
      (∀ c ∈ cells,
        IntervalIntegrable f volume (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) →
      SInterval.mem p
        (accR + (cells.map fun c => ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f x).sum)
        (cells.foldl (fun acc c =>
          SInterval.add acc (taylorQuadCell p n c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2))) accI) by
    simpa [sumTaylorCells] using this 0 SInterval.zero (by simp [SInterval.mem_zero_iff])
      hle hmid hcell hint
  clear hpart hle hmid hcell hint
  induction cells with
  | nil => intro accR accI hacc _ _ _ _; simpa using hacc
  | cons c rest ih =>
      intro accR accI hacc hle hmid hcell hint
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      have hc_mem := mem_taylorQuadCell (hle c (by simp)) (hint c (by simp))
        (hmid c (by simp)) (hcell c (by simp))
      have hnext := ih
        (accR + ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f x)
        (SInterval.add accI (taylorQuadCell p n c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2)))
        (SInterval.mem_add hacc hc_mem)
        (fun c' hc' => hle c' (by simp [hc']))
        (fun c' hc' => hmid c' (by simp [hc']))
        (fun c' hc' => hcell c' (by simp [hc']))
        (fun c' hc' => hint c' (by simp [hc']))
      simpa [add_assoc] using hnext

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

private theorem taylorCoeff_erf_succ {k : Nat} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f t) :
    taylorCoeff (k + 1) (fun τ => erfReal (f τ)) t =
      (1 / ((k + 1 : Nat) : ℝ)) *
        ∑ i ∈ Finset.range (k + 1),
          taylorCoeff i (fun τ => (2 / Real.sqrt Real.pi) * Real.exp (-(f τ) ^ 2)) t *
            (((k - i + 1 : Nat) : ℝ) * taylorCoeff (k - i + 1) f t) := by
  rw [taylorCoeff_succ]
  have h1 : ContDiffAt ℝ (1 : Nat) f t := hf.of_le (by exact_mod_cast Nat.succ_pos k)
  have hdiff : ∀ᶠ τ in nhds t, DifferentiableAt ℝ f τ := by
    filter_upwards [h1.eventually (by simp)] with τ hτ
    exact hτ.differentiableAt (by simp)
  have hev : deriv (fun τ => erfReal (f τ)) =ᶠ[nhds t]
      (fun τ => ((2 / Real.sqrt Real.pi) * Real.exp (-(f τ) ^ 2)) * deriv f τ) := by
    filter_upwards [hdiff] with τ hτ
    rw [show (fun σ => erfReal (f σ)) = erfReal ∘ f from rfl,
      ((hasDerivAt_erfReal (f τ)).comp τ hτ.hasDerivAt).deriv]
  rw [taylorCoeff_congr hev]
  have hfk : ContDiffAt ℝ k f t := hf.of_le (by exact_mod_cast Nat.le_succ k)
  have hw : ContDiffAt ℝ k (fun τ => (2 / Real.sqrt Real.pi) * Real.exp (-(f τ) ^ 2)) t :=
    contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp t (hfk.pow 2).neg)
  have hdf : ContDiffAt ℝ k (deriv f) t := hf.derivWithin le_rfl
  rw [taylorCoeff_mul hw hdf, div_eq_inv_mul, one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hdi : taylorCoeff (k - i) (deriv f) t =
      ((k - i + 1 : Nat) : ℝ) * taylorCoeff (k - i + 1) f t := by
    rw [taylorCoeff_succ]
    have hne : ((k - i + 1 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact (mul_div_cancel₀ _ hne).symm
  rw [hdi]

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
            obtain ⟨hconta, hcda, hca⟩ := ha.2 hsa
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
            refine ⟨by simpa [Carrier.integrateJet] using hv0, fun _ => ?_⟩
            refine ⟨(hasDerivAt_erfReal _).continuousAt.comp hconta, ?_, fun k => ?_⟩
            · filter_upwards [hcda] with y hya
              exact ((contDiff_erfReal (m + 1)).contDiffAt).comp t₀ hya
            · rcases k with ⟨k, hk⟩
              cases k with
              | zero =>
                  simpa [Carrier.integrateJet] using hv0
              | succ j =>
                  simp only [Carrier.integrateJet, Jet.get_ofFn, Nat.succ_ne_zero, ↓reduceDIte,
                    Nat.add_sub_cancel]
                  have hj_le : j < m + 1 := Nat.lt_of_succ_lt_succ hk
                  have hrhs_j : SoundAt p ds (rhs.get ⟨j, hj_le⟩) y₀
                      (fun y => ∑ i ∈ Finset.range (j + 1),
                        taylorCoeff i (fun τ => (2 / Real.sqrt Real.pi) * Real.exp (-(f (τ, y)) ^ 2)) t₀ *
                          (((j - i + 1 : Nat) : ℝ) * taylorCoeff (j - i + 1) (fun τ => f (τ, y)) t₀)) := by
                    simp only [rhs, Carrier.mul, hweight_sm, Carrier.derivJet, Jet.smooth_ofFn, hsa,
                      Bool.and_self, ↓reduceIte, Jet.get_ofFn]
                    apply Carrier.soundAt_sumRange
                    intro i hi
                    have hi_le : i < m + 1 := by omega
                    have hji_le : j - i < m + 1 := by omega
                    have hmem : SInterval.mem p (((j - i + 1 : Nat) : ℝ))
                        (SInterval.ofInt p ((j - i + 1 : Nat) : Int)) := by
                      simpa using SInterval.mem_ofInt p ((j - i + 1 : Nat) : Int)
                    exact Carrier.soundAt_mul (hcw ⟨i, hi_le⟩)
                      (Carrier.soundAt_scaleInterval hmem (hca ⟨j - i + 1, by omega⟩))
                  have hsc := Carrier.soundAt_scaleRat (p := p) (1 / ((j + 1 : Nat) : ℚ)) hrhs_j
                  refine soundAt_congr ?_ hsc
                  filter_upwards [hcda] with y hya
                  have hle : ((j + 1 : Nat) : WithTop ℕ∞) ≤ ((m + 1 : Nat) : WithTop ℕ∞) := by
                    exact_mod_cast Nat.lt_succ_iff.mp hk
                  have hrec := taylorCoeff_erf_succ (hya.of_le hle)
                  simpa [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using hrec.symm
          · simp only [hsa, Bool.not_false, ↓reduceIte]
            refine ⟨by simpa using hv0, fun h => by simp at h⟩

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

/-- Recursive point enclosure of `Real.Gamma q` for `1 ≤ q` via downward recurrence to `[1, 2]`. -/
def gammaPointAboveOne (p terms : Nat) (q : ℚ) : Nat → SInterval
  | 0 => gammaOn12 p terms (SInterval.ofRat p q)
  | fuel + 1 =>
      if q ≤ 2 then gammaOn12 p terms (SInterval.ofRat p q)
      else SInterval.mul p (SInterval.ofRat p (q - 1))
        (gammaPointAboveOne p terms (q - 1) fuel)

private theorem mem_gammaPointAboveOne {p terms : Nat} :
    ∀ (fuel : Nat) {q : ℚ}, 1 ≤ q → q ≤ (fuel : ℚ) + 2 →
      SInterval.mem p (Real.Gamma (q : ℝ)) (gammaPointAboveOne p terms q fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro q h1 h2
      simp only [Nat.cast_zero, zero_add] at h2
      have h12 : (q : ℝ) ∈ Set.Icc 1 2 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      simpa [gammaPointAboveOne] using mem_gammaOn12 h12 (SInterval.mem_ofRat p q)
  | succ fuel ih =>
      intro q h1 h2
      unfold gammaPointAboveOne
      by_cases hq2 : q ≤ 2
      · simp only [hq2, ↓reduceIte]
        have h12 : (q : ℝ) ∈ Set.Icc 1 2 := ⟨by exact_mod_cast h1, by exact_mod_cast hq2⟩
        exact mem_gammaOn12 h12 (SInterval.mem_ofRat p q)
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

/-- Point enclosure of `Real.Gamma q` for any positive rational `q > 0`. -/
def gammaPoint (p terms : Nat) (q : ℚ) : SInterval :=
  if q ≤ 0 then SInterval.realLine
  else if q < 1 then
    SInterval.div p (gammaOn12 p terms (SInterval.ofRat p (q + 1))) (SInterval.ofRat p q)
  else
    gammaPointAboveOne p terms q ⌈q⌉.toNat

theorem mem_gammaPoint (p terms : Nat) (q : ℚ) :
    SInterval.mem p (Real.Gamma (q : ℝ)) (gammaPoint p terms q) := by
  unfold gammaPoint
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
    have hg : SInterval.mem p (Real.Gamma ((q : ℝ) + 1))
        (gammaOn12 p terms (SInterval.ofRat p (q + 1))) :=
      mem_gammaOn12 h12 hof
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
    exact mem_gammaPointAboveOne ⌈q⌉.toNat hge1 hle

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

/-- Verified `SInterval` enclosure of `Real.Gamma` on `(0, ∞)` with explicit `terms` depth.
    Returns `realLine` if `I` is not strictly positive (`!I.isPos`). -/
def gammaFnWithTerms (p terms : Nat) (I : SInterval) : SInterval :=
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
          else if a == b then gammaPoint p terms (BinaryGrid.toRat p a)
          else ⟨(gammaPoint p terms (BinaryGrid.toRat p b)).lo,
                (gammaPoint p terms (BinaryGrid.toRat p a)).hi⟩
      | _ => SInterval.empty
    let e2 := if p2.isEmpty then SInterval.empty else gammaOn12 p terms p2
    let e3 := match p3 with
      | ⟨.finite a, .finite b⟩ =>
          if b < a then SInterval.empty
          else if a == b then gammaPoint p terms (BinaryGrid.toRat p a)
          else ⟨(gammaPoint p terms (BinaryGrid.toRat p a)).lo,
                (gammaPoint p terms (BinaryGrid.toRat p b)).hi⟩
      | ⟨.finite a, .posInf⟩ =>
          ⟨(gammaPoint p terms (BinaryGrid.toRat p a)).lo, .posInf⟩
      | _ => SInterval.empty
    SInterval.union e1 (SInterval.union e2 e3)

/-- Verified `SInterval` enclosure of `Real.Gamma` on `(0, ∞)` using `defaultTerms`. -/
def gammaFn (p : Nat) (I : SInterval) : SInterval :=
  gammaFnWithTerms p (SInterval.defaultTerms p) I

theorem mem_gammaFnWithTerms {p terms : Nat} {x : ℝ} {I : SInterval} (hx : SInterval.mem p x I) :
    SInterval.mem p (Real.Gamma x) (gammaFnWithTerms p terms I) := by
  unfold gammaFnWithTerms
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
        | negInf =>
            exact False.elim (join_lo_ne_negInf I 0 (.finite s) (by rw [hp1_eq]))
        | posInf => rw [hp1_eq] at hp1; have := hp1.1; simp at this
        | finite a =>
            cases hi with
            | negInf => rw [hp1_eq] at hp1; have := hp1.2; simp at this
            | posInf =>
                exact False.elim (join_hi_ne_posInf I (.finite 0) s (by rw [hp1_eq]))
            | finite b =>
                dsimp only
                rw [hp1_eq] at hp1
                have ha_x : BinaryGrid.value p a ≤ x := by
                  have := hp1.1; simp at this; exact this
                have hx_b : x ≤ BinaryGrid.value p b := by
                  have := hp1.2; simp at this; exact this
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
                have ha_mem : BinaryGrid.value p a ∈ Set.Ioc 0 1 :=
                  ⟨ha_pos, ha_x.trans hx1⟩
                have hx_mem : x ∈ Set.Ioc 0 1 := ⟨hxpos, hx1⟩
                have hb_mem : BinaryGrid.value p b ∈ Set.Ioc 0 1 :=
                  ⟨lt_of_lt_of_le ha_pos (ha_x.trans hx_b), hb_le1⟩
                have hga := mem_gammaPoint p terms (BinaryGrid.toRat p a)
                simp only [BinaryGrid.cast_toRat] at hga
                by_cases haeq : (a == b) = true
                · simp only [haeq, ↓reduceIte]
                  have habEq : a = b := beq_iff_eq.mp haeq
                  subst habEq
                  have hxEq : x = BinaryGrid.value p a := le_antisymm hx_b ha_x
                  rw [hxEq]; exact hga
                · simp only [haeq, Bool.false_eq_true, ↓reduceIte]
                  have hgb := mem_gammaPoint p terms (BinaryGrid.toRat p b)
                  simp only [BinaryGrid.cast_toRat] at hgb
                  have hmono1 : (Real.Gamma (BinaryGrid.value p b) : EReal) ≤ (Real.Gamma x : EReal) := by
                    exact_mod_cast Gamma_antitoneOn_Ioc_zero_one hx_mem hb_mem hx_b
                  have hmono2 : (Real.Gamma x : EReal) ≤ (Real.Gamma (BinaryGrid.value p a) : EReal) := by
                    exact_mod_cast Gamma_antitoneOn_Ioc_zero_one ha_mem hx_mem ha_x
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
        exact mem_gammaOn12 ⟨hx1.le, hx2⟩ hp2
      · apply SInterval.mem_union_right
        apply SInterval.mem_union_right
        have hp3 : SInterval.mem p x (I.join ⟨.finite (2 * s), .posInf⟩) :=
          SInterval.mem_join hx ⟨by simp [hs2]; exact_mod_cast hx2.le, by simp⟩
        cases hp3_eq : I.join ⟨.finite (2 * s), .posInf⟩ with
        | mk lo hi =>
          cases lo with
          | negInf =>
              exact False.elim (join_lo_ne_negInf I (2 * s) .posInf (by rw [hp3_eq]))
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
              have ha_x : BinaryGrid.value p a ≤ x := by
                have := hp3.1; simp at this; exact this
              have hga := mem_gammaPoint p terms (BinaryGrid.toRat p a)
              simp only [BinaryGrid.cast_toRat] at hga
              have hmono1 : (Real.Gamma (BinaryGrid.value p a) : EReal) ≤ (Real.Gamma x : EReal) := by
                exact_mod_cast Gamma_monotoneOn_Ici_two ha_ge2 hx2.le ha_x
              cases hi with
              | negInf => have := hp3.2; simp at this
              | posInf =>
                  dsimp only
                  exact ⟨hga.1.trans hmono1, by simp⟩
              | finite b =>
                  dsimp only
                  have hx_b : x ≤ BinaryGrid.value p b := by
                    have := hp3.2; simp at this; exact this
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
                    have hgb := mem_gammaPoint p terms (BinaryGrid.toRat p b)
                    simp only [BinaryGrid.cast_toRat] at hgb
                    have hmono2 : (Real.Gamma x : EReal) ≤ (Real.Gamma (BinaryGrid.value p b) : EReal) := by
                      exact_mod_cast Gamma_monotoneOn_Ici_two hx2.le (ha_ge2.trans (ha_x.trans hx_b)) hx_b
                    exact ⟨hga.1.trans hmono1, hmono2.trans hgb.2⟩
  · simp only [hpos, Bool.not_false, ↓reduceIte]
    exact SInterval.mem_realLine p _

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
          else if a == b then logGammaPoint p terms (BinaryGrid.toRat p a)
          else ⟨(logGammaPoint p terms (BinaryGrid.toRat p b)).lo,
                (logGammaPoint p terms (BinaryGrid.toRat p a)).hi⟩
      | _ => SInterval.empty
    let e2 := if p2.isEmpty then SInterval.empty
      else SInterval.join (SInterval.log p terms (gammaOn12 p terms p2)) ⟨.negInf, .finite 0⟩
    let e3 := match p3 with
      | ⟨.finite a, .finite b⟩ =>
          if b < a then SInterval.empty
          else if a == b then logGammaPoint p terms (BinaryGrid.toRat p a)
          else ⟨(logGammaPoint p terms (BinaryGrid.toRat p a)).lo,
                (logGammaPoint p terms (BinaryGrid.toRat p b)).hi⟩
      | ⟨.finite a, .posInf⟩ =>
          ⟨(logGammaPoint p terms (BinaryGrid.toRat p a)).lo, .posInf⟩
      | _ => SInterval.empty
    SInterval.union e1 (SInterval.union e2 e3)

/-- Verified `SInterval` enclosure of `Real.log ∘ Real.Gamma` on `(0, ∞)`. -/
def logGamma (p : Nat) (I : SInterval) : SInterval :=
  logGammaWithTerms p (SInterval.defaultTerms p) I

theorem mem_logGammaWithTerms {p terms : Nat} {x : ℝ} {I : SInterval} (hx : SInterval.mem p x I) :
    SInterval.mem p (Real.log (Real.Gamma x)) (logGammaWithTerms p terms I) := by
  unfold logGammaWithTerms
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
        | negInf =>
            exact False.elim (join_lo_ne_negInf I 0 (.finite s) (by rw [hp1_eq]))
        | posInf => rw [hp1_eq] at hp1; have := hp1.1; simp at this
        | finite a =>
            cases hi with
            | negInf => rw [hp1_eq] at hp1; have := hp1.2; simp at this
            | posInf =>
                exact False.elim (join_hi_ne_posInf I (.finite 0) s (by rw [hp1_eq]))
            | finite b =>
                dsimp only
                rw [hp1_eq] at hp1
                have ha_x : BinaryGrid.value p a ≤ x := by
                  have := hp1.1; simp at this; exact this
                have hx_b : x ≤ BinaryGrid.value p b := by
                  have := hp1.2; simp at this; exact this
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
                have hga := mem_logGammaPoint p terms (BinaryGrid.toRat p a)
                simp only [BinaryGrid.cast_toRat] at hga
                by_cases haeq : (a == b) = true
                · simp only [haeq, ↓reduceIte]
                  have habEq : a = b := beq_iff_eq.mp haeq
                  subst habEq
                  have hxEq : x = BinaryGrid.value p a := le_antisymm hx_b ha_x
                  rw [hxEq]; exact hga
                · simp only [haeq, Bool.false_eq_true, ↓reduceIte]
                  have hgb := mem_logGammaPoint p terms (BinaryGrid.toRat p b)
                  simp only [BinaryGrid.cast_toRat] at hgb
                  have hmono1 : (Real.log (Real.Gamma (BinaryGrid.value p b)) : EReal) ≤
                      (Real.log (Real.Gamma x) : EReal) := by
                    exact_mod_cast Real.log_le_log (Real.Gamma_pos_of_pos hb_mem.1)
                      (Gamma_antitoneOn_Ioc_zero_one hx_mem hb_mem hx_b)
                  have hmono2 : (Real.log (Real.Gamma x) : EReal) ≤
                      (Real.log (Real.Gamma (BinaryGrid.value p a)) : EReal) := by
                    exact_mod_cast Real.log_le_log (Real.Gamma_pos_of_pos hxpos)
                      (Gamma_antitoneOn_Ioc_zero_one ha_mem hx_mem ha_x)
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
        refine SInterval.mem_join (SInterval.mem_log (mem_gammaOn12 ⟨hx1.le, hx2⟩ hp2)) ?_
        refine ⟨by simp, ?_⟩
        simp only [EBound.toEReal_finite, BinaryGrid.value_zero]
        exact_mod_cast Real.log_nonpos (Real.Gamma_pos_of_pos hxpos).le
          (Gamma_le_one_on_Icc_one_two ⟨hx1.le, hx2⟩)
      · apply SInterval.mem_union_right
        apply SInterval.mem_union_right
        have hp3 : SInterval.mem p x (I.join ⟨.finite (2 * s), .posInf⟩) :=
          SInterval.mem_join hx ⟨by simp [hs2]; exact_mod_cast hx2.le, by simp⟩
        cases hp3_eq : I.join ⟨.finite (2 * s), .posInf⟩ with
        | mk lo hi =>
          cases lo with
          | negInf =>
              exact False.elim (join_lo_ne_negInf I (2 * s) .posInf (by rw [hp3_eq]))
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
              have ha_x : BinaryGrid.value p a ≤ x := by
                have := hp3.1; simp at this; exact this
              have ha_pos : 0 < BinaryGrid.value p a := by linarith
              have hga := mem_logGammaPoint p terms (BinaryGrid.toRat p a)
              simp only [BinaryGrid.cast_toRat] at hga
              have hmono1 : (Real.log (Real.Gamma (BinaryGrid.value p a)) : EReal) ≤
                  (Real.log (Real.Gamma x) : EReal) := by
                exact_mod_cast Real.log_le_log (Real.Gamma_pos_of_pos ha_pos)
                  (Gamma_monotoneOn_Ici_two ha_ge2 hx2.le ha_x)
              cases hi with
              | negInf => have := hp3.2; simp at this
              | posInf =>
                  dsimp only
                  exact ⟨hga.1.trans hmono1, by simp⟩
              | finite b =>
                  dsimp only
                  have hx_b : x ≤ BinaryGrid.value p b := by
                    have := hp3.2; simp at this; exact this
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
                    have hgb := mem_logGammaPoint p terms (BinaryGrid.toRat p b)
                    simp only [BinaryGrid.cast_toRat] at hgb
                    have hmono2 : (Real.Gamma x ≤ Real.Gamma (BinaryGrid.value p b)) :=
                      Gamma_monotoneOn_Ici_two hx2.le (ha_ge2.trans (ha_x.trans hx_b)) hx_b
                    have hlog2 : (Real.log (Real.Gamma x) : EReal) ≤
                        (Real.log (Real.Gamma (BinaryGrid.value p b)) : EReal) := by
                      exact_mod_cast Real.log_le_log (Real.Gamma_pos_of_pos hxpos) hmono2
                    exact ⟨hga.1.trans hmono1, hlog2.trans hgb.2⟩
  · simp only [hpos, Bool.not_false, ↓reduceIte]
    exact SInterval.mem_realLine p _

theorem mem_logGamma {p : Nat} {x : ℝ} {I : SInterval} (hx : SInterval.mem p x I) :
    SInterval.mem p (Real.log (Real.Gamma x)) (logGamma p I) :=
  mem_logGammaWithTerms hx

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
  have heq_abs : ∀ m : ℕ,
      (∫ t in Set.Iic (-R), |t| ^ m * Real.exp (-t ^ 2 / 2)) =
        ∫ t in Set.Iic (-R), (-t) ^ m * Real.exp (-t ^ 2 / 2) := by
    intro m
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    have ht_neg : t < 0 := lt_of_le_of_lt (Set.mem_Iic.mp ht) (neg_lt_zero.mpr hR)
    rw [abs_of_neg ht_neg]
  have hint_neg : ∀ m : ℕ, IntegrableOn (fun t : ℝ => (-t) ^ m * Real.exp (-t ^ 2 / 2))
      (Set.Iic (-R)) := by
    intro m
    have h := ((integrable_pow_mul_exp_neg_half_sq m).const_mul ((-1 : ℝ) ^ m)).integrableOn
      (s := Set.Iic (-R))
    refine h.congr_fun (fun t _ => ?_) measurableSet_Iic
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have hint_neg0 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Set.Iic (-R)) := by
    simpa only [pow_zero, one_mul] using hint_neg 0
  have hint_neg1 : IntegrableOn (fun t : ℝ => (-t) * Real.exp (-t ^ 2 / 2)) (Set.Iic (-R)) := by
    simpa only [pow_one] using hint_neg 1
  rw [heq_abs k]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · simp only [pow_zero, one_mul, gaussTailMomentBound]
        have h1 : (∫ t in Set.Iic (-R), Real.exp (-t ^ 2 / 2)) ≤
            ∫ t in Set.Iic (-R), (-t / R) * Real.exp (-t ^ 2 / 2) := by
          have hint_div : IntegrableOn (fun t : ℝ => (-t / R) * Real.exp (-t ^ 2 / 2))
              (Set.Iic (-R)) := by
            have h0 : IntegrableOn (fun t : ℝ => (-t) * Real.exp (-t ^ 2 / 2) / R) (Set.Iic (-R)) :=
              hint_neg1.div_const R
            exact h0.congr_fun (fun t _ => by dsimp only; ring) measurableSet_Iic
          apply setIntegral_mono_on hint_neg0 hint_div measurableSet_Iic
          intro t ht
          have htR : R ≤ -t := by linarith [Set.mem_Iic.mp ht]
          have htr : 1 ≤ -t / R := (one_le_div hR).mpr htR
          simpa using mul_le_mul_of_nonneg_right htr (Real.exp_pos _).le
        have hderiv : ∀ t ∈ Set.Iic (-R), HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2))
            ((-t) * Real.exp (-t ^ 2 / 2)) t := by
          intro t _
          have hu : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
            have hp := (hasDerivAt_pow 2 t).neg.div_const (2 : ℝ)
            convert hp using 1
            ring
          convert hu.exp using 1
          ring
        have hbot : Filter.Tendsto (fun u : ℝ => Real.exp (-u ^ 2 / 2)) Filter.atBot (𝓝 0) :=
          tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := -R)
            (fun t ht => hderiv t ht) hint_neg1 hint_neg0
        have hint1 : (∫ t in Set.Iic (-R), (-t) * Real.exp (-t ^ 2 / 2)) =
            Real.exp (-R ^ 2 / 2) := by
          have h := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint_neg1 hbot
          simpa [neg_sq] using h
        have hdiv : (∫ t in Set.Iic (-R), (-t / R) * Real.exp (-t ^ 2 / 2)) =
            Real.exp (-R ^ 2 / 2) / R := by
          have heq : (fun t : ℝ => (-t / R) * Real.exp (-t ^ 2 / 2)) =
              (fun t : ℝ => R⁻¹ * ((-t) * Real.exp (-t ^ 2 / 2))) := by
            ext t; ring
          rw [heq, integral_const_mul, hint1, div_eq_inv_mul]
          ring
        exact h1.trans_eq hdiv
      · simp only [zero_add, pow_one, gaussTailMomentBound]
        have hderiv : ∀ t ∈ Set.Iic (-R), HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2))
            ((-t) * Real.exp (-t ^ 2 / 2)) t := by
          intro t _
          have hu : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
            have hp := (hasDerivAt_pow 2 t).neg.div_const (2 : ℝ)
            convert hp using 1
            ring
          convert hu.exp using 1
          ring
        have hbot : Filter.Tendsto (fun u : ℝ => Real.exp (-u ^ 2 / 2)) Filter.atBot (𝓝 0) :=
          tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := -R)
            (fun t ht => hderiv t ht) hint_neg1 hint_neg0
        have hint1 : (∫ t in Set.Iic (-R), (-t) * Real.exp (-t ^ 2 / 2)) =
            Real.exp (-R ^ 2 / 2) := by
          have h := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint_neg1 hbot
          simpa [neg_sq] using h
        exact hint1.le
      · simp only [gaussTailMomentBound]
        have hderiv : ∀ t ∈ Set.Iic (-R),
            HasDerivAt (fun u : ℝ => (-u) ^ (k + 1) * Real.exp (-u ^ 2 / 2))
              ((-t) ^ (k + 2) * Real.exp (-t ^ 2 / 2) -
                ((k + 1 : ℕ) : ℝ) * ((-t) ^ k * Real.exp (-t ^ 2 / 2))) t := by
          intro t _
          have h1 : HasDerivAt (fun u : ℝ => (-u) ^ (k + 1))
              (-(((k + 1 : ℕ) : ℝ) * (-t) ^ k)) t := by
            have hp := (hasDerivAt_neg t).pow (k + 1)
            convert hp using 1
            push_cast; ring
          have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
            have hu : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
              have hp := (hasDerivAt_pow 2 t).neg.div_const (2 : ℝ)
              convert hp using 1
              ring
            convert hu.exp using 1
            ring
          convert h1.mul h2 using 1
          push_cast; ring
        have hbot : Filter.Tendsto (fun u : ℝ => (-u) ^ (k + 1) * Real.exp (-u ^ 2 / 2))
            Filter.atBot (𝓝 0) :=
          tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := -R)
            (fun t ht => hderiv t ht)
            ((hint_neg (k + 2)).sub ((hint_neg k).const_mul _))
            (hint_neg (k + 1))
        have hint : (∫ t in Set.Iic (-R), ((-t) ^ (k + 2) * Real.exp (-t ^ 2 / 2) -
            ((k + 1 : ℕ) : ℝ) * ((-t) ^ k * Real.exp (-t ^ 2 / 2)))) =
            R ^ (k + 1) * Real.exp (-R ^ 2 / 2) := by
          have h := integral_Iic_of_hasDerivAt_of_tendsto' hderiv
            ((hint_neg (k + 2)).sub ((hint_neg k).const_mul _)) hbot
          simpa [neg_neg, neg_sq] using h
        rw [integral_sub (hint_neg (k + 2)) ((hint_neg k).const_mul _),
          integral_const_mul] at hint
        have hstep : (∫ t in Set.Iic (-R), (-t) ^ (k + 2) * Real.exp (-t ^ 2 / 2)) =
            R ^ (k + 1) * Real.exp (-R ^ 2 / 2) +
              ((k + 1 : ℕ) : ℝ) * ∫ t in Set.Iic (-R), (-t) ^ k * Real.exp (-t ^ 2 / 2) := by
          linarith
        rw [show k + 1 + 1 = k + 2 by ring, hstep]
        have hk := ih k (by omega)
        gcongr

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

private theorem mem_hi_of_nonempty {p : Nat} {y : ℝ} {I : SInterval} {u : Int}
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

/-! ### 2B. Poisson Expectation (`poissonExpectation`), Factorial Tail Bounds, and Rate Derivative -/

/-- Poisson probability mass `exp (-λ) * λ^k / k!`. -/
noncomputable def poissonPMF (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

theorem poissonPMF_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : 0 ≤ poissonPMF lam k := by
  unfold poissonPMF
  positivity

theorem poissonPMF_succ (lam : ℝ) (k : ℕ) :
    poissonPMF lam (k + 1) = (lam / ((k + 1 : ℕ) : ℝ)) * poissonPMF lam k := by
  unfold poissonPMF
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk, hf]

theorem poissonMajorant_succ_le {lam C : ℝ} (hlam : 0 ≤ lam) (hC : 0 ≤ C) (m N k : ℕ)
    (hkN : N ≤ k) :
    poissonPMF lam (k + 1) * (C * (1 + ((k + 1 : ℕ) : ℝ)) ^ m) ≤
      ((lam / ((N : ℝ) + 1)) * (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m) *
        (poissonPMF lam k * (C * (1 + (k : ℝ)) ^ m)) := by
  have hkN_R : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
  have h1 : lam / ((k + 1 : ℕ) : ℝ) ≤ lam / ((N : ℝ) + 1) := by
    push_cast
    exact div_le_div_of_nonneg_left hlam (by positivity) (by linarith)
  have h2_base : (1 + ((k + 1 : ℕ) : ℝ)) / (1 + (k : ℝ)) ≤ ((N : ℝ) + 2) / ((N : ℝ) + 1) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (1 + ((k + 1 : ℕ) : ℝ)) ^ m ≤
      (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m * (1 + (k : ℝ)) ^ m := by
    have hmul : 1 + ((k + 1 : ℕ) : ℝ) ≤ (((N : ℝ) + 2) / ((N : ℝ) + 1)) * (1 + (k : ℝ)) := by
      rw [← div_le_iff₀ (by positivity : (0 : ℝ) < 1 + (k : ℝ))]
      exact h2_base
    calc (1 + ((k + 1 : ℕ) : ℝ)) ^ m
        ≤ ((((N : ℝ) + 2) / ((N : ℝ) + 1)) * (1 + (k : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) hmul m
      _ = (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m * (1 + (k : ℝ)) ^ m := mul_pow _ _ m
  rw [poissonPMF_succ]
  have hw_nn : 0 ≤ poissonPMF lam k := poissonPMF_nonneg hlam k
  have hlam_k_nn : 0 ≤ lam / ((k + 1 : ℕ) : ℝ) := by positivity
  calc (lam / ((k + 1 : ℕ) : ℝ) * poissonPMF lam k) * (C * (1 + ((k + 1 : ℕ) : ℝ)) ^ m)
      ≤ (lam / ((k + 1 : ℕ) : ℝ) * poissonPMF lam k) *
          (C * ((((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m * (1 + (k : ℝ)) ^ m)) := by
        gcongr
    _ ≤ (lam / ((N : ℝ) + 1) * poissonPMF lam k) *
          (C * ((((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m * (1 + (k : ℝ)) ^ m)) := by
        gcongr
    _ = ((lam / ((N : ℝ) + 1)) * (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m) *
          (poissonPMF lam k * (C * (1 + (k : ℝ)) ^ m)) := by ring

theorem poissonMajorant_shift_le {lam C : ℝ} (hlam : 0 ≤ lam) (hC : 0 ≤ C) (m N j : ℕ) :
    poissonPMF lam (j + N) * (C * (1 + ((j + N : ℕ) : ℝ)) ^ m) ≤
      (poissonPMF lam N * (C * (1 + (N : ℝ)) ^ m)) *
        ((lam / ((N : ℝ) + 1)) * (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hstep := poissonMajorant_succ_le hlam hC m N (j + N) (by omega)
      have hr_nn : 0 ≤ (lam / ((N : ℝ) + 1)) * (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m := by
        positivity
      rw [show j + 1 + N = (j + N) + 1 by omega]
      refine hstep.trans ?_
      rw [pow_succ']
      calc ((lam / ((N : ℝ) + 1)) * (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m) *
              (poissonPMF lam (j + N) * (C * (1 + ((j + N : ℕ) : ℝ)) ^ m))
          ≤ ((lam / ((N : ℝ) + 1)) * (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m) *
              ((poissonPMF lam N * (C * (1 + (N : ℝ)) ^ m)) *
                ((lam / ((N : ℝ) + 1)) * (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m) ^ j) := by
            gcongr
        _ = (poissonPMF lam N * (C * (1 + (N : ℝ)) ^ m)) *
              (((lam / ((N : ℝ) + 1)) * (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m) *
                ((lam / ((N : ℝ) + 1)) * (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ m) ^ j) := by
            ring

theorem summable_poisson_of_polyGrowth {lam C : ℝ} {m : ℕ} {f : ℕ → ℝ}
    (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hf : ∀ k : ℕ, |f k| ≤ C * (1 + (k : ℝ)) ^ m) :
    Summable (fun k : ℕ => poissonPMF lam k * f k) := by
  let N₀ : ℕ := Nat.ceil (2 * lam * (2 : ℝ) ^ m) + 1
  let r : ℝ := (lam / ((N₀ : ℝ) + 1)) * (((N₀ : ℝ) + 2) / ((N₀ : ℝ) + 1)) ^ m
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) := by
      have : 1 ≤ N₀ := by omega
      exact_mod_cast this
    have hbase : ((N₀ : ℝ) + 2) / ((N₀ : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpow : (((N₀ : ℝ) + 2) / ((N₀ : ℝ) + 1)) ^ m ≤ (2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) hbase m
    have hceil : 2 * lam * (2 : ℝ) ^ m ≤ ((Nat.ceil (2 * lam * (2 : ℝ) ^ m) : ℕ) : ℝ) :=
      Nat.le_ceil _
    have hN0_ge : 2 * lam * (2 : ℝ) ^ m + 1 ≤ (N₀ : ℝ) := by
      dsimp [N₀]
      push_cast
      linarith
    have hmul_le : lam * (2 : ℝ) ^ m < ((N₀ : ℝ) + 1) := by
      have hp : 0 ≤ lam * (2 : ℝ) ^ m := by positivity
      linarith
    have hlam_div : lam / ((N₀ : ℝ) + 1) * (2 : ℝ) ^ m < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
      exact hmul_le
    calc r = (lam / ((N₀ : ℝ) + 1)) * (((N₀ : ℝ) + 2) / ((N₀ : ℝ) + 1)) ^ m := rfl
      _ ≤ (lam / ((N₀ : ℝ) + 1)) * (2 : ℝ) ^ m := by gcongr
      _ < 1 := hlam_div
  have hsum_maj : Summable (fun k : ℕ => poissonPMF lam k * (C * (1 + (k : ℝ)) ^ m)) := by
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => poissonMajorant_shift_le hlam hC m N₀ j)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
    exact mul_nonneg (poissonPMF_nonneg hlam _) (by positivity)
  refine Summable.of_norm_bounded hsum_maj fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPMF_nonneg hlam k)]
  exact mul_le_mul_of_nonneg_left (hf k) (poissonPMF_nonneg hlam k)

theorem poissonTail_le_of_ratio_lt_one {lam C : ℝ} {m : ℕ} {f : ℕ → ℝ}
    (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hf : ∀ k : ℕ, |f k| ≤ C * (1 + (k : ℝ)) ^ m)
    (N : ℕ)
    (hr : (lam / ((N : ℝ) + 2)) * (((N : ℝ) + 3) / ((N : ℝ) + 2)) ^ m < 1) :
    |∑' j : ℕ, poissonPMF lam (j + (N + 1)) * f (j + (N + 1))| ≤
      (poissonPMF lam (N + 1) * (C * (1 + ((N + 1 : ℕ) : ℝ)) ^ m)) /
        (1 - (lam / ((N : ℝ) + 2)) * (((N : ℝ) + 3) / ((N : ℝ) + 2)) ^ m) := by
  let r₁ : ℝ := (lam / ((N : ℝ) + 2)) * (((N : ℝ) + 3) / ((N : ℝ) + 2)) ^ m
  have hr0 : 0 ≤ r₁ := by positivity
  have hgeom : HasSum (fun j : ℕ => (poissonPMF lam (N + 1) * (C * (1 + ((N + 1 : ℕ) : ℝ)) ^ m)) * r₁ ^ j)
      ((poissonPMF lam (N + 1) * (C * (1 + ((N + 1 : ℕ) : ℝ)) ^ m)) * (1 - r₁)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr).mul_left _
  rw [← div_eq_mul_inv] at hgeom
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hgeom fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPMF_nonneg hlam _)]
  have h1 : poissonPMF lam (j + (N + 1)) * |f (j + (N + 1))| ≤
      poissonPMF lam (j + (N + 1)) * (C * (1 + ((j + (N + 1) : ℕ) : ℝ)) ^ m) :=
    mul_le_mul_of_nonneg_left (hf _) (poissonPMF_nonneg hlam _)
  have h2 := poissonMajorant_shift_le hlam hC m (N + 1) j
  have h3 : ((lam / (((N + 1 : ℕ) : ℝ) + 1)) * ((((N + 1 : ℕ) : ℝ) + 2) / (((N + 1 : ℕ) : ℝ) + 1)) ^ m) = r₁ := by
    dsimp [r₁]; push_cast; ring_nf
  rw [h3] at h2
  exact h1.trans h2

/-- Iterative `O(N)` prefix accumulator returning `(∑_{k ≤ N} pmf(k)*f(k), pmf(N+1))`. -/
def poissonStepPrefix (pWork N : Nat) (lamI : SInterval) (fI : Nat → SInterval) :
    SInterval × SInterval :=
  let w0 := SInterval.exp pWork (SInterval.defaultTerms pWork) (SInterval.neg lamI)
  (List.range (N + 1)).foldl
    (fun (acc : SInterval × SInterval) (k : Nat) =>
      let s := SInterval.add acc.1 (SInterval.mul pWork acc.2 (fI k))
      let wNext := SInterval.div pWork (SInterval.mul pWork acc.2 lamI)
        (SInterval.ofInt pWork ((k + 1 : Nat) : Int))
      (s, wNext))
    (SInterval.zero, w0)

private theorem mem_poissonStepPrefix {pWork N : Nat} {lam : ℝ} {lamI : SInterval}
    {f : ℕ → ℝ} {fI : Nat → SInterval}
    (hlam : SInterval.mem pWork lam lamI)
    (hf : ∀ k : ℕ, SInterval.mem pWork (f k) (fI k)) :
    SInterval.mem pWork (∑ k ∈ Finset.range (N + 1), poissonPMF lam k * f k)
      (poissonStepPrefix pWork N lamI fI).1 ∧
    SInterval.mem pWork (poissonPMF lam (N + 1))
      (poissonStepPrefix pWork N lamI fI).2 := by
  unfold poissonStepPrefix
  suffices ∀ (r : Nat),
      SInterval.mem pWork (∑ k ∈ Finset.range r, poissonPMF lam k * f k)
        ((List.range r).foldl
          (fun (acc : SInterval × SInterval) (k : Nat) =>
            (SInterval.add acc.1 (SInterval.mul pWork acc.2 (fI k)),
             SInterval.div pWork (SInterval.mul pWork acc.2 lamI)
               (SInterval.ofInt pWork ((k + 1 : Nat) : Int))))
          (SInterval.zero,
            SInterval.exp pWork (SInterval.defaultTerms pWork) (SInterval.neg lamI))).1 ∧
      SInterval.mem pWork (poissonPMF lam r)
        ((List.range r).foldl
          (fun (acc : SInterval × SInterval) (k : Nat) =>
            (SInterval.add acc.1 (SInterval.mul pWork acc.2 (fI k)),
             SInterval.div pWork (SInterval.mul pWork acc.2 lamI)
               (SInterval.ofInt pWork ((k + 1 : Nat) : Int))))
          (SInterval.zero,
            SInterval.exp pWork (SInterval.defaultTerms pWork) (SInterval.neg lamI))).2 by
    exact this (N + 1)
  intro r
  induction r with
  | zero =>
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
      refine ⟨by simp [SInterval.mem_zero_iff], ?_⟩
      simpa [poissonPMF] using
        SInterval.mem_exp (terms := SInterval.defaultTerms pWork) (SInterval.mem_neg hlam)
  | succ r ihr =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ]
      constructor
      · exact SInterval.mem_add ihr.1 (SInterval.mem_mul ihr.2 (hf r))
      · rw [poissonPMF_succ, mul_comm, ← mul_div_assoc]
        exact SInterval.mem_div (SInterval.mem_mul ihr.2 hlam)
          (by simpa using SInterval.mem_ofInt pWork ((r + 1 : Nat) : Int))

/-- Verified Poisson expectation enclosure with explicit cutoff `N`. -/
def poissonExpectationWith (p N : Nat) (lamI cI : SInterval) (m : Nat)
    (fI : Nat → SInterval) : SInterval :=
  let pWork := p + 32
  if lamI.isEmpty || cI.isEmpty || !lamI.lo.isNonneg || !lamI.isBounded ||
      !cI.lo.isNonneg || !cI.isBounded then
    SInterval.realLine
  else
    let rI := SInterval.mul pWork
      (SInterval.div pWork lamI (SInterval.ofInt pWork ((N : Int) + 2)))
      (SInterval.pow pWork
        (SInterval.div pWork (SInterval.ofInt pWork ((N : Int) + 3))
          (SInterval.ofInt pWork ((N : Int) + 2))) m)
    let oneMinusR := SInterval.sub (SInterval.ofInt pWork 1) rI
    if !oneMinusR.isPos then SInterval.realLine
    else
      let pref := poissonStepPrefix pWork N lamI fI
      let tailNum := SInterval.mul pWork pref.2
        (SInterval.mul pWork cI
          (SInterval.pow pWork (SInterval.ofInt pWork ((N : Int) + 2)) m))
      let tailRad := SInterval.div pWork tailNum oneMinusR
      SInterval.coarsen 32 (SInterval.add pref.1 (SInterval.union tailRad tailRad.neg))

private theorem nonneg_of_isNonneg {p : Nat} {x : ℝ} {I : SInterval}
    (hnn : I.lo.isNonneg = true) (hx : SInterval.mem p x I) : 0 ≤ x :=
  SInterval.nonneg_of_isNonneg hnn hx

theorem mem_poissonExpectationWith {p N : Nat} {lam C : ℝ} {lamI cI : SInterval}
    {m : Nat} {f : ℕ → ℝ} {fI : Nat → SInterval}
    (hlam : SInterval.mem (p + 32) lam lamI)
    (hC : SInterval.mem (p + 32) C cI)
    (hfI : ∀ k : ℕ, SInterval.mem (p + 32) (f k) (fI k))
    (hbound : ∀ k : ℕ, |f k| ≤ C * (1 + (k : ℝ)) ^ m) :
    SInterval.mem p (∑' k : ℕ, poissonPMF lam k * f k)
      (poissonExpectationWith p N lamI cI m fI) := by
  set pWork := p + 32
  unfold poissonExpectationWith
  dsimp only
  by_cases hbad : (lamI.isEmpty || cI.isEmpty || !lamI.lo.isNonneg || !lamI.isBounded ||
      !cI.lo.isNonneg || !cI.isBounded) = true
  · simp only [hbad, ↓reduceIte]
    exact SInterval.mem_realLine p _
  simp only [hbad, Bool.false_eq_true, ↓reduceIte]
  have hlam_nn_b : lamI.lo.isNonneg = true := by
    cases h : lamI.lo.isNonneg <;> simp_all
  have hc_nn_b : cI.lo.isNonneg = true := by
    cases h : cI.lo.isNonneg <;> simp_all
  have hlam_nn : 0 ≤ lam := nonneg_of_isNonneg hlam_nn_b hlam
  have hC_nn : 0 ≤ C := nonneg_of_isNonneg hc_nn_b hC
  let r₁ : ℝ := (lam / ((N : ℝ) + 2)) * (((N : ℝ) + 3) / ((N : ℝ) + 2)) ^ m
  let rI := SInterval.mul pWork
    (SInterval.div pWork lamI (SInterval.ofInt pWork ((N : Int) + 2)))
    (SInterval.pow pWork
      (SInterval.div pWork (SInterval.ofInt pWork ((N : Int) + 3))
        (SInterval.ofInt pWork ((N : Int) + 2))) m)
  let oneMinusR := SInterval.sub (SInterval.ofInt pWork 1) rI
  split_ifs with hneg
  · exact SInterval.mem_realLine p _
  · have hpos : oneMinusR.isPos = true := by
      cases h' : oneMinusR.isPos
      · simp only [oneMinusR, rI, pWork] at h'
        exact False.elim (hneg (by simp [h']))
      · rfl
    have hrI_mem : SInterval.mem pWork r₁ rI := by
      refine SInterval.mem_mul
        (SInterval.mem_div hlam (by
          have h := SInterval.mem_ofInt pWork ((N : Int) + 2)
          push_cast at h; exact h))
        (SInterval.mem_pow (SInterval.mem_div
          (by have h := SInterval.mem_ofInt pWork ((N : Int) + 3); push_cast at h; exact h)
          (by have h := SInterval.mem_ofInt pWork ((N : Int) + 2); push_cast at h; exact h)) m)
    have h1r_mem : SInterval.mem pWork (1 - r₁) oneMinusR :=
      SInterval.mem_sub (by simpa using SInterval.mem_ofInt pWork 1) hrI_mem
    have hr1_lt : r₁ < 1 := by
      have h0 := SInterval.pos_of_isPos hpos h1r_mem
      linarith
    have hsum : Summable (fun k : ℕ => poissonPMF lam k * f k) :=
      summable_poisson_of_polyGrowth hlam_nn hC_nn hbound
    rw [← hsum.sum_add_tsum_nat_add (N + 1)]
    apply SInterval.mem_coarsen
    refine SInterval.mem_add (mem_poissonStepPrefix hlam hfI).1 ?_
    have htail_rad : SInterval.mem pWork
        ((poissonPMF lam (N + 1) * (C * (1 + ((N + 1 : ℕ) : ℝ)) ^ m)) / (1 - r₁))
        (SInterval.div pWork
          (SInterval.mul pWork (poissonStepPrefix pWork N lamI fI).2
            (SInterval.mul pWork cI
              (SInterval.pow pWork (SInterval.ofInt pWork ((N : Int) + 2)) m)))
          oneMinusR) := by
      refine SInterval.mem_div ?_ h1r_mem
      refine SInterval.mem_mul (mem_poissonStepPrefix hlam hfI).2 ?_
      refine SInterval.mem_mul hC ?_
      have heq_n2 : (1 + ((N + 1 : ℕ) : ℝ)) = ((N : ℝ) + 2) := by
        push_cast; ring
      rw [heq_n2]
      exact SInterval.mem_pow (by
        have h := SInterval.mem_ofInt pWork ((N : Int) + 2)
        push_cast at h; exact h) m
    exact mem_sym_of_abs_le htail_rad (poissonTail_le_of_ratio_lt_one hlam_nn hC_nn hbound N hr1_lt)

/-- Verified Poisson expectation enclosure automatically choosing a convergent cutoff `N`. -/
def poissonExpectation (p : Nat) (lamI cI : SInterval) (m : Nat)
    (fI : Nat → SInterval) : SInterval :=
  let pWork := p + 32
  match lamI.hi with
  | .finite u =>
      let lamUp := ⌈BinaryGrid.toRat pWork u⌉.toNat
      let nCut := max (4 * lamUp + 2 * m + 16) (p + 24)
      poissonExpectationWith p nCut lamI cI m fI
  | _ => SInterval.realLine

theorem mem_poissonExpectation {p : Nat} {lam C : ℝ} {lamI cI : SInterval}
    {m : Nat} {f : ℕ → ℝ} {fI : Nat → SInterval}
    (hlam : SInterval.mem (p + 32) lam lamI)
    (hC : SInterval.mem (p + 32) C cI)
    (hfI : ∀ k : ℕ, SInterval.mem (p + 32) (f k) (fI k))
    (hbound : ∀ k : ℕ, |f k| ≤ C * (1 + (k : ℝ)) ^ m) :
    SInterval.mem p (∑' k : ℕ, poissonPMF lam k * f k)
      (poissonExpectation p lamI cI m fI) := by
  unfold poissonExpectation
  cases lamI.hi with
  | finite u => exact mem_poissonExpectationWith hlam hC hfI hbound
  | negInf => exact SInterval.mem_realLine p _
  | posInf => exact SInterval.mem_realLine p _

/-- Rate-derivative identity for Poisson expectations under polynomial growth:
    `d/dλ E_λ[f(K)] = E_λ[f(K + 1) - f(K)]`. -/
theorem hasDerivAt_poissonExpectation {lam₀ C : ℝ} {m : ℕ} {f : ℕ → ℝ}
    (hlam : 0 < lam₀) (hC : 0 ≤ C) (hf : ∀ k : ℕ, |f k| ≤ C * (1 + (k : ℝ)) ^ m) :
    HasDerivAt (fun lam : ℝ => ∑' k : ℕ, poissonPMF lam k * f k)
      (∑' k : ℕ, poissonPMF lam₀ k * (f (k + 1) - f k)) lam₀ := by
  let B : ℝ := lam₀ + 1
  have hB : 0 ≤ B := by linarith
  let g : ℕ → ℝ → ℝ := fun k lam => poissonPMF lam k * f k
  let g' : ℕ → ℝ → ℝ := fun k lam =>
    (if k = 0 then 0 else poissonPMF lam (k - 1) * f k) - poissonPMF lam k * f k
  let u : ℕ → ℝ := fun k => Real.exp B *
    ((if k = 0 then 0 else poissonPMF B (k - 1) * (C * (1 + (k : ℝ)) ^ m)) +
      poissonPMF B k * (C * (1 + (k : ℝ)) ^ m))
  have hsum_main : Summable (fun k : ℕ => poissonPMF B k * (C * (1 + (k : ℝ)) ^ m)) :=
    summable_poisson_of_polyGrowth hB hC fun k => by
      rw [abs_of_nonneg (by positivity)]
  have hsum_shift : Summable (fun k : ℕ =>
      if k = 0 then (0 : ℝ) else poissonPMF B (k - 1) * (C * (1 + (k : ℝ)) ^ m)) := by
    rw [← summable_nat_add_iff 1]
    have hpow2 : ∀ k : ℕ, (1 + ((k + 1 : ℕ) : ℝ)) ^ m ≤ (2 : ℝ) ^ m * (1 + (k : ℝ)) ^ m := by
      intro k
      have h1 : 1 + ((k + 1 : ℕ) : ℝ) ≤ 2 * (1 + (k : ℝ)) := by
        push_cast; linarith
      calc (1 + ((k + 1 : ℕ) : ℝ)) ^ m
          ≤ (2 * (1 + (k : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
        _ = (2 : ℝ) ^ m * (1 + (k : ℝ)) ^ m := mul_pow _ _ m
    have hbase := summable_poisson_of_polyGrowth (lam := B) (C := C * (2 : ℝ) ^ m) (m := m)
      (f := fun k => (C * (2 : ℝ) ^ m) * (1 + (k : ℝ)) ^ m)
      hB (by positivity) fun k => by
        rw [abs_of_nonneg (by positivity)]
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (poissonPMF_nonneg hB k) (by positivity))
      (fun k => ?_) hbase
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow2 k) hC)
      (poissonPMF_nonneg hB k)
    linarith
  have hu : Summable u := (hsum_shift.add hsum_main).mul_left (Real.exp B)
  have hg : ∀ k : ℕ, ∀ y ∈ Set.Ioo (0 : ℝ) B, HasDerivAt (g k) (g' k y) y := by
    intro k y hy
    cases k with
    | zero =>
        simp only [g, g', poissonPMF, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
          div_one, ↓reduceIte, zero_sub]
        convert ((hasDerivAt_neg y).exp.mul_const (f 0)) using 1
        ring
    | succ j =>
        simp only [g, g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-y)) y := by
          simpa using (hasDerivAt_neg y).exp
        have hpow : HasDerivAt (fun t : ℝ => t ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * y ^ j) y := by
          simpa using hasDerivAt_pow (j + 1) y
        have hpmf : HasDerivAt (fun t : ℝ => poissonPMF t (j + 1))
            (poissonPMF y j - poissonPMF y (j + 1)) y := by
          unfold poissonPMF
          have hmul := (hexp.mul hpow).div_const (((j + 1).factorial : ℕ) : ℝ)
          convert hmul using 1
          rw [Nat.factorial_succ]
          push_cast
          have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
          have hf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          field_simp [hj, hf_ne]
          ring
        convert hpmf.mul_const (f (j + 1)) using 1
        ring
  have hg' : ∀ k : ℕ, ∀ y ∈ Set.Ioo (0 : ℝ) B, ‖g' k y‖ ≤ u k := by
    intro k y hy
    have hy0 : 0 ≤ y := hy.1.le
    have hyB : y ≤ B := hy.2.le
    have hexp_le : Real.exp (-y) ≤ Real.exp B * Real.exp (-B) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, Real.exp_le_one_iff]
      linarith
    have hpmf_le : ∀ m₀ : ℕ, poissonPMF y m₀ ≤ Real.exp B * poissonPMF B m₀ := by
      intro m₀
      unfold poissonPMF
      have hp : y ^ m₀ ≤ B ^ m₀ := pow_le_pow_left₀ hy0 hyB m₀
      have hdiv : (Real.exp (-y) * y ^ m₀) / (m₀.factorial : ℝ) ≤
          ((Real.exp B * Real.exp (-B)) * B ^ m₀) / (m₀.factorial : ℝ) := by
        gcongr
      calc Real.exp (-y) * y ^ m₀ / (m₀.factorial : ℝ)
          ≤ (Real.exp B * Real.exp (-B)) * B ^ m₀ / (m₀.factorial : ℝ) := hdiv
        _ = Real.exp B * (Real.exp (-B) * B ^ m₀ / (m₀.factorial : ℝ)) := by ring
    rw [Real.norm_eq_abs]
    dsimp only [g', u]
    refine (abs_sub _ _).trans ?_
    have h2 : |poissonPMF y k * f k| ≤
        Real.exp B * (poissonPMF B k * (C * (1 + (k : ℝ)) ^ m)) := by
      rw [abs_mul, abs_of_nonneg (poissonPMF_nonneg hy0 k)]
      calc poissonPMF y k * |f k|
          ≤ (Real.exp B * poissonPMF B k) * (C * (1 + (k : ℝ)) ^ m) :=
            mul_le_mul (hpmf_le k) (hf k) (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (poissonPMF_nonneg hB k))
        _ = Real.exp B * (poissonPMF B k * (C * (1 + (k : ℝ)) ^ m)) := by ring
    have h1 : |if k = 0 then (0 : ℝ) else poissonPMF y (k - 1) * f k| ≤
        Real.exp B * (if k = 0 then (0 : ℝ) else poissonPMF B (k - 1) * (C * (1 + (k : ℝ)) ^ m)) := by
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        rw [abs_mul, abs_of_nonneg (poissonPMF_nonneg hy0 (k - 1))]
        calc poissonPMF y (k - 1) * |f k|
            ≤ (Real.exp B * poissonPMF B (k - 1)) * (C * (1 + (k : ℝ)) ^ m) :=
              mul_le_mul (hpmf_le (k - 1)) (hf k) (abs_nonneg _)
                (mul_nonneg (Real.exp_pos _).le (poissonPMF_nonneg hB (k - 1)))
          _ = Real.exp B * (poissonPMF B (k - 1) * (C * (1 + (k : ℝ)) ^ m)) := by ring
    linarith
  have hlam_mem : lam₀ ∈ Set.Ioo (0 : ℝ) B := ⟨hlam, by dsimp [B]; linarith⟩
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    hlam_mem (summable_poisson_of_polyGrowth hlam.le hC hf) hlam_mem
  have hsum1 : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else poissonPMF lam₀ (k - 1) * f k) := by
    rw [← summable_nat_add_iff 1]
    have hbase := summable_poisson_of_polyGrowth (f := fun k => f (k + 1)) hlam.le
      (by positivity : 0 ≤ C * (2 : ℝ) ^ m) fun k => by
        have h1 : 1 + ((k + 1 : ℕ) : ℝ) ≤ 2 * (1 + (k : ℝ)) := by push_cast; linarith
        refine (hf (k + 1)).trans ?_
        calc C * (1 + ((k + 1 : ℕ) : ℝ)) ^ m
            ≤ C * (2 * (1 + (k : ℝ))) ^ m := by
              gcongr
          _ = (C * (2 : ℝ) ^ m) * (1 + (k : ℝ)) ^ m := by rw [mul_pow]; ring
    refine hbase.congr fun k => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hsum2 : Summable (fun k : ℕ => poissonPMF lam₀ k * f k) :=
    summable_poisson_of_polyGrowth hlam.le hC hf
  have hsum_succ : Summable (fun k : ℕ => poissonPMF lam₀ k * f (k + 1)) := by
    have := (summable_nat_add_iff 1).2 hsum1
    refine this.congr fun k => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have heq_tsum : (∑' k : ℕ, g' k lam₀) =
      ∑' k : ℕ, poissonPMF lam₀ k * (f (k + 1) - f k) := by
    have hsub : (∑' k : ℕ, g' k lam₀) =
        (∑' k : ℕ, if k = 0 then (0 : ℝ) else poissonPMF lam₀ (k - 1) * f k) -
          (∑' k : ℕ, poissonPMF lam₀ k * f k) :=
      hsum1.tsum_sub hsum2
    have hshift : (∑' k : ℕ, if k = 0 then (0 : ℝ) else poissonPMF lam₀ (k - 1) * f k) =
        ∑' k : ℕ, poissonPMF lam₀ k * f (k + 1) := by
      rw [hsum1.tsum_eq_zero_add]
      simp
    rw [hsub, hshift, ← hsum_succ.tsum_sub hsum2]
    congr 1; ext k; ring
  rwa [heq_tsum] at hderiv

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

private theorem integrableOn_gamma_mono_helper {α : ℝ} (hα : 0 < α) :
    AEStronglyMeasurable (fun x : ℝ => x ^ (α - 1) * Real.exp (-x))
      (volume.restrict (Set.Ioi 0)) := by
  have h := Real.GammaIntegral_convergent hα
  exact h.aestronglyMeasurable.congr (ae_of_all _ fun x => by dsimp only; ring)

theorem integrableOn_gamma_of_continuousOn {α C : ℝ} {m : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Set.Ioi 0))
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
      (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * f x) (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_gamma_mono_helper hα).mul (hf.aestronglyMeasurable measurableSet_Ioi)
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
  have hC_nn : 0 ≤ C := nonneg_of_isNonneg hcNonnegB hC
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
    (SInterval.pos_of_isPos hαPos hα) (nonneg_of_isNonneg hCNn hC) hf_cont hbound

end Smooth.Probability
