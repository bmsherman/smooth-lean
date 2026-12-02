module

public import Smooth.Primitives.Grid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-!
# Verified Scalar Quadrature on `[0, 1]` (`Smooth.Primitives.Integral.Scalar`)

Naive Riemann cell enclosures, higher-order even-order Taylor quadrature (`taylorQuadCell`),
partition integration, and adaptive subdivision integrators.
-/

namespace Smooth.Integral

open Smooth
open FloatLib.Numerics.Interval
open MeasureTheory

theorem intervalIntegrable_of_partition {p : Nat} {lo hi : Int} {cells : List (Int × Int)}
    (hpart : isValidPartition lo hi cells = true)
    {f : ℝ → ℝ}
    (hint : ∀ c ∈ cells, IntervalIntegrable f volume (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) :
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

/-- Interval additivity over any valid grid partition. -/
theorem integral_eq_sum_partition {p : Nat} {lo hi : Int} {cells : List (Int × Int)}
    (hpart : isValidPartition lo hi cells = true)
    {f : ℝ → ℝ}
    (hint : ∀ c ∈ cells, IntervalIntegrable f volume (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) :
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

/-! ### Naive Riemann Cell Enclosure -/

/-- Naive Riemann enclosure `(b - a) * f([a, b])` on grid `p`. -/
def riemannCell (p : Nat) (a b : Int) (valI : SInterval) : SInterval :=
  SInterval.mul p (SInterval.point (b - a)) valI

theorem mem_riemannCell {p : Nat} {a b : Int} (hab : a ≤ b) {f : ℝ → ℝ} {valI : SInterval}
    (hint : IntervalIntegrable f volume (BinaryGrid.value p a) (BinaryGrid.value p b))
    (hval : ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b), SInterval.mem p (f x) valI) :
    SInterval.mem p (∫ x in BinaryGrid.value p a..BinaryGrid.value p b, f x)
      (riemannCell p a b valI) := by
  have habR : BinaryGrid.value p a ≤ BinaryGrid.value p b :=
    (BinaryGrid.value_le_value_iff p a b).2 hab
  -- If `a = b`, integral is `0` and `b - a = 0` so `point 0 * valI = [0, 0]`.
  by_cases heq : a = b
  · subst heq
    simp only [intervalIntegral.integral_same, riemannCell, sub_self]
    have hfa := hval (BinaryGrid.value p a) ⟨le_rfl, le_rfl⟩
    have hmul := SInterval.mem_mul (by rw [SInterval.mem_point_iff, BinaryGrid.value_zero]) hfa
    simpa only [zero_mul] using hmul
  · have hltR : BinaryGrid.value p a < BinaryGrid.value p b :=
      (BinaryGrid.value_lt_value_iff p a b).2 (by omega)
    have hdiff_pos : 0 < BinaryGrid.value p b - BinaryGrid.value p a := sub_pos.mpr hltR
    -- The mean value `m := (∫ f) / (b - a)` lies in `valI`!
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
    have hlen : SInterval.mem p (BinaryGrid.value p b - BinaryGrid.value p a) (SInterval.point (b - a)) := by
      rw [SInterval.mem_point_iff, BinaryGrid.value_sub]
    have hmul := SInterval.mem_mul hlen hmean
    rw [mul_div_cancel₀ _ (ne_of_gt hdiff_pos)] at hmul
    exact hmul

/-! ### Higher-Order Taylor Quadrature Cell Enclosure -/

/-- Exact integral of `(x - m)^k` over `[a, b]` where `m = (a + b) / 2` and `h = b - a`:
    - `0` when `k` is odd
    - `h^(k+1) / (2^k * (k + 1))` when `k` is even. -/
theorem integral_sub_mid_pow (a b : ℝ) (k : Nat) :
    (∫ x in a..b, (x - (a + b) / 2) ^ k) =
      if k % 2 = 0 then (b - a) ^ (k + 1) / ((2 : ℝ) ^ k * ((k + 1 : Nat) : ℝ)) else 0 := by
  have h1 := intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ k) ((a + b) / 2) (a := a) (b := b)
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
    have hev1 : Even (k + 1) := by
      have : Odd k := Nat.odd_iff.mpr (by omega)
      exact this.add_one
    rw [hev1.neg_pow, sub_self, zero_div]

/-- Taylor quadrature term given a precomputed enclosure `hPow` of `h^(k+1)`:
    `c_k * h^(k+1) / (2^k * (k + 1))`. -/
def taylorTermWithPow (p : Nat) (hPow : SInterval) (k : Nat) (ck : SInterval) : SInterval :=
  let num := SInterval.mul p ck hPow
  let denom := SInterval.ofInt p ((k + 1 : Nat) : Int)
  SInterval.mulPow2 (-(k : Int)) (SInterval.div p num denom)

theorem mem_taylorTermWithPow {p : Nat} {hPowVal c : ℝ} {hPow ck : SInterval} (k : Nat)
    (hhPow : SInterval.mem p hPowVal hPow) (hc : SInterval.mem p c ck) :
    SInterval.mem p (c * (hPowVal / ((2 : ℝ) ^ k * ((k + 1 : Nat) : ℝ))))
      (taylorTermWithPow p hPow k ck) := by
  unfold taylorTermWithPow
  have hnum := SInterval.mem_mul hc hhPow
  have hden : SInterval.mem p ((k + 1 : Nat) : ℝ) (SInterval.ofInt p ((k + 1 : Nat) : Int)) := by
    have := SInterval.mem_ofInt p ((k + 1 : Nat) : Int)
    exact_mod_cast this
  have hdiv := SInterval.mem_div hnum hden
  have hpow := SInterval.mem_mulPow2 (-(k : Int)) hdiv
  have heq : c * hPowVal / ((k + 1 : Nat) : ℝ) * (2 : ℝ) ^ (-(k : Int)) =
      c * (hPowVal / ((2 : ℝ) ^ k * ((k + 1 : Nat) : ℝ))) := by
    rw [zpow_neg, zpow_natCast]
    ring
  rwa [heq] at hpow

/-- Taylor quadrature term for normalized Taylor coefficient `c_k = f^(k)(m) / k!` on `[a, b]`:
    `c_k * h^(k+1) / (2^k * (k + 1))`. -/
def taylorTerm (p : Nat) (hI : SInterval) (k : Nat) (ck : SInterval) : SInterval :=
  taylorTermWithPow p (SInterval.pow p hI (k + 1)) k ck

theorem mem_taylorTerm {p : Nat} {h c : ℝ} {hI ck : SInterval} (k : Nat)
    (hh : SInterval.mem p h hI) (hc : SInterval.mem p c ck) :
    SInterval.mem p (c * (h ^ (k + 1) / ((2 : ℝ) ^ k * ((k + 1 : Nat) : ℝ))))
      (taylorTerm p hI k ck) :=
  mem_taylorTermWithPow k (SInterval.mem_pow hh (k + 1)) hc

/-- Order-`n` Taylor quadrature cell with `O(h^(n+3))` even-order remainder cancellation,
    intersected with `riemannCell` for automatic fallback at kinks and singularities.

    - `midJet : Carrier [n]` encloses `f` and its first `n` Taylor coefficients at midpoint `m`.
    - `cellJet : Carrier [n + 1]` encloses `f` and its `(n + 1)`-th Taylor coefficient on `[a, b]`.
    - Returns `(riemannCell p a b cellJet[0]).join taylorEst`. -/
def taylorQuadCell (p : Nat) (n : Nat) (a b : Int)
    (midJet : Carrier [n]) (cellJet : Carrier [n + 1]) : SInterval :=
  let naive := riemannCell p a b (cellJet.get ⟨0, Nat.zero_lt_succ (n + 1)⟩)
  if !midJet.smooth || !cellJet.smooth then
    naive
  else
    let hI := SInterval.point (b - a)
    -- Sum of even terms `k = 0, 2, ..., ≤ n` while maintaining running `hPow ⊇ h^(k+1)`
    let (polySum, hPowRem) := (List.range (n + 1)).foldl (fun (acc, hPow) k =>
      let acc' :=
        if hk : k < n + 1 then
          if k % 2 = 0 then
            SInterval.add acc (taylorTermWithPow p hPow k (midJet.get ⟨k, hk⟩))
          else acc
        else acc
      (acc', SInterval.mul p hPow hI)) (SInterval.zero, hI)
    -- Remainder term:
    -- For even `j = n + 1`, `(x - m)^j ≥ 0` so `∫ (f - P) = c_j * W` with `c_j ∈ cj`.
    -- For odd `j = n + 1`, splitting at `m` cancels the leading constant:
    -- `∫_a^b (f - P) / W = (r_+ - r_-) / 2 ∈ mulPow2 (-1) (sub cj cj)` (width `O(h)` → `O(h^(n+3))`!).
    let j := n + 1
    let cj := cellJet.get ⟨j, Nat.lt_succ_self j⟩
    let remCoeff := if j % 2 = 0 then cj else SInterval.mulPow2 (-1) (SInterval.sub cj cj)
    let rem := taylorTermWithPow p hPowRem j remCoeff
    SInterval.join naive (SInterval.add polySum rem)

/-- Helper: exact integral of `|x - (a+b)/2|^j` over `[a, b]` when `a ≤ b`. -/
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

/-- Soundness of `taylorQuadCell` (uses Lagrange remainder when both jets are smooth,
    and unconditionally inherits `riemannCell` soundness via `SInterval.join`). -/
theorem mem_taylorQuadCell {p n : Nat} {a b : Int} (hab : a ≤ b)
    {f : ℝ → ℝ} {midJet : Carrier [n]} {cellJet : Carrier [n + 1]}
    (hint : IntervalIntegrable f volume (BinaryGrid.value p a) (BinaryGrid.value p b))
    (hmid : SoundAt p [n] midJet ((BinaryGrid.value p a + BinaryGrid.value p b) / 2, ()) (fun q => f q.1))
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
  -- Smoothness on `[va, vb]` from `hcell`
  have hcd_on : ContDiffOn ℝ (n + 1) f (Set.Icc va vb) := fun x hx =>
    (((hcell x hx).2 hsm_cell).2.1).self_of_nhds.contDiffWithinAt
  -- Integrability of Taylor polynomial `P(x) = ∑_{k=0}^n taylorCoeff k f m * (x - m)^k`
  let P : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (n + 1), taylorCoeff k f m * (x - m) ^ k
  have hP_cont : Continuous P := by
    dsimp [P]; fun_prop
  have hP_int : IntervalIntegrable P volume va vb := hP_cont.intervalIntegrable va vb
  -- Split `∫ f = ∫ P + ∫ (f - P)`
  have hsplit : (∫ x in va..vb, f x) = (∫ x in va..vb, P x) + (∫ x in va..vb, (f x - P x)) := by
    rw [← intervalIntegral.integral_add hP_int (hint.sub hP_int)]
    congr 1; funext x; ring
  -- Combined invariant for `foldl`: encloses both `∫ P` and running `(vb - va)^(r + 1)`
  have hlen : SInterval.mem p (vb - va) (SInterval.point (b - a)) := by
    rw [SInterval.mem_point_iff, BinaryGrid.value_sub]
  have hfold : ∀ (r : Nat) (hr : r ≤ n + 1),
      let res := (List.range r).foldl (fun (acc, hPow) k =>
        let acc' :=
          if hk : k < n + 1 then
            if k % 2 = 0 then
              SInterval.add acc (taylorTermWithPow p hPow k (midJet.get ⟨k, hk⟩))
            else acc
          else acc
        (acc', SInterval.mul p hPow (SInterval.point (b - a)))) (SInterval.zero, SInterval.point (b - a))
      SInterval.mem p
        (∑ k ∈ Finset.range r,
          if k % 2 = 0 then
            taylorCoeff k f m * ((vb - va) ^ (k + 1) / ((2 : ℝ) ^ k * ((k + 1 : Nat) : ℝ)))
          else 0) res.1 ∧
      SInterval.mem p ((vb - va) ^ (r + 1)) res.2 := by
    intro r hr
    induction r with
    | zero =>
        simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty,
          zero_add, pow_one]
        exact ⟨by simp [SInterval.mem_zero_iff], hlen⟩
    | succ r ihr =>
        obtain ⟨ih_sum, ih_pow⟩ := ihr (Nat.le_of_succ_le hr)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
        have hr_lt : r < n + 1 := hr
        dsimp only
        refine ⟨?_, ?_⟩
        · simp only [hr_lt, ↓reduceDIte]
          by_cases hev : r % 2 = 0
          · simp only [hev, ↓reduceIte]
            have hck : SInterval.mem p (taylorCoeff r f m) (midJet.get ⟨r, hr_lt⟩) :=
              (hmid.2 hsm_mid).2.2 ⟨r, hr_lt⟩
            exact SInterval.mem_add ih_sum (mem_taylorTermWithPow r ih_pow hck)
          · simp only [hev, ↓reduceIte, add_zero]
            exact ih_sum
        · rw [pow_succ]
          exact SInterval.mem_mul ih_pow hlen
  obtain ⟨hpoly_mem, hPowRem_mem⟩ := hfold (n + 1) le_rfl
  rw [hsplit]
  apply SInterval.mem_add
  · -- Part 1: `∫ P` is enclosed by `polySum`
    have hP_eq : (∫ x in va..vb, P x) =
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
            have h1 : IntervalIntegrable (fun x => ∑ k ∈ Finset.range r, taylorCoeff k f m * (x - m) ^ k) volume va vb :=
              Continuous.intervalIntegrable (by fun_prop) va vb
            have h2 : IntervalIntegrable (fun x => taylorCoeff r f m * (x - m) ^ r) volume va vb :=
              Continuous.intervalIntegrable (by fun_prop) va vb
            rw [intervalIntegral.integral_add h1 h2, ih]
      rw [hsum_int (n + 1)]
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_sub_mid_pow va vb k]
      split_ifs <;> ring
    rw [hP_eq]
    exact hpoly_mem
  · -- Part 2: Remainder `∫ (f - P)` enclosed by `taylorTermWithPow p hPowRem (n + 1) remCoeff`
    let j := n + 1
    let cj := cellJet.get ⟨j, Nat.lt_succ_self j⟩
    let remCoeff := if j % 2 = 0 then cj else SInterval.mulPow2 (-1) (SInterval.sub cj cj)
    -- Pointwise Lagrange remainder: for every `x ∈ [va, vb]`, `∃ ξ ∈ [va, vb], f x - P x = taylorCoeff j f ξ * (x - m)^j`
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
      · -- Apply `taylor_mean_remainder_lagrange_iteratedDeriv` on `uIcc m x ⊆ Icc va vb`
        have hsub_uicc : Set.uIcc m x ⊆ Set.Icc va vb :=
          Set.uIcc_subset_Icc hm_mem hx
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
              (((hcell m hm_mem).2 hsm_cell).2.1).self_of_nhds.of_le (by exact_mod_cast Nat.le_succ_of_le hk_le)
            rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
              iteratedFDerivWithin_eq_iteratedFDeriv hu hcd_m Set.left_mem_uIcc]
          rw [hiter, taylorCoeff, div_eq_inv_mul]
          ring
        obtain ⟨ξ, hξ_mem, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm hxm) hcd_uicc
        have hξ_icc : ξ ∈ Set.Icc va vb := hsub_uicc (Set.Ioo_subset_Icc_self hξ_mem)
        refine ⟨ξ, hξ_icc, ?_⟩
        rw [hP_eq_taylor, hlag, taylorCoeff]
        ring
    -- Helper: `taylorCoeff j f ξ ∈ cj` for every `ξ ∈ [va, vb]`
    have hcj_mem : ∀ ξ ∈ Set.Icc va vb, SInterval.mem p (taylorCoeff j f ξ) cj := fun ξ hξ =>
      ((hcell ξ hξ).2 hsm_cell).2.2 ⟨j, Nat.lt_succ_self j⟩
    have hrem_ne : ∃ c : ℝ, SInterval.mem p c remCoeff := by
      have hc := hcj_mem m hm_mem
      by_cases h : j % 2 = 0
      · exact ⟨taylorCoeff j f m, by simpa only [remCoeff, h, ↓reduceIte] using hc⟩
      · refine ⟨0, ?_⟩
        simp only [remCoeff, h, ↓reduceIte]
        have hsub := SInterval.mem_sub hc hc
        rw [sub_self] at hsub
        simpa using SInterval.mem_mulPow2 (-1) hsub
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
      obtain ⟨c0, hc0⟩ := hrem_ne
      have hterm := mem_taylorTermWithPow j hPowRem_mem hc0
      rw [hI_zero, mul_zero] at hterm
      exact hterm
    · have hI_pos : 0 < (vb - va) ^ (j + 1) / ((2 : ℝ) ^ j * ((j + 1 : Nat) : ℝ)) :=
        lt_of_le_of_ne hI_nonneg (Ne.symm hI_zero)
      set W := (vb - va) ^ (j + 1) / ((2 : ℝ) ^ j * ((j + 1 : Nat) : ℝ))
      have hquot_mem : SInterval.mem p ((∫ x in va..vb, (f x - P x)) / W) remCoeff := by
        by_cases hjev : j % 2 = 0
        · have hrem_eq : remCoeff = cj := ite_eq_left hjev
          rw [hrem_eq]
          have hpt_bound : ∀ x ∈ Set.Icc va vb,
              (∀ l : Int, cj.lo = .finite l →
                BinaryGrid.value p l * |x - m| ^ j ≤ f x - P x) ∧
              (∀ u : Int, cj.hi = .finite u →
                f x - P x ≤ BinaryGrid.value p u * |x - m| ^ j) := by
            intro x hx
            obtain ⟨ξ, hξ, hfx⟩ := hrem_pt x hx
            have hξ_cj : SInterval.mem p (taylorCoeff j f ξ) cj := hcj_mem ξ hξ
            have habs_nonneg : 0 ≤ |x - m| ^ j := pow_nonneg (abs_nonneg _) j
            have hpow_abs : (x - m) ^ j = |x - m| ^ j := ((Nat.even_iff.mpr hjev).pow_abs (x - m)).symm
            constructor
            · intro l hl
              rw [hfx, hpow_abs]
              have hlo : BinaryGrid.value p l ≤ taylorCoeff j f ξ := by
                have := hξ_cj.1; rw [hl] at this
                simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using this
              exact mul_le_mul_of_nonneg_right hlo habs_nonneg
            · intro u hu
              rw [hfx, hpow_abs]
              have hhi : taylorCoeff j f ξ ≤ BinaryGrid.value p u := by
                have := hξ_cj.2; rw [hu] at this
                simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using this
              exact mul_le_mul_of_nonneg_right hhi habs_nonneg
          have habs_int : IntervalIntegrable (fun x => |x - m| ^ j) volume va vb :=
            ((continuous_id.sub continuous_const).abs.pow j).intervalIntegrable va vb
          have hW_eq : (∫ x in va..vb, |x - m| ^ j) = W := integral_abs_sub_mid_pow habR j
          have hm_cj := hcj_mem m hm_mem
          refine ⟨?_, ?_⟩
          · cases hlo : cj.lo with
            | negInf => simp
            | posInf => have := hm_cj.1; simp [hlo] at this
            | finite l =>
                simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
                rw [le_div_iff₀ hI_pos]
                have hmono := intervalIntegral.integral_mono_on habR
                  (habs_int.const_mul (BinaryGrid.value p l)) hrem_int
                  (fun x hx => (hpt_bound x hx).1 l hlo)
                rw [intervalIntegral.integral_const_mul, hW_eq] at hmono
                exact hmono
          · cases hhi : cj.hi with
            | posInf => simp
            | negInf => have := hm_cj.2; simp [hhi] at this
            | finite u =>
                simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
                rw [div_le_iff₀ hI_pos]
                have hmono := intervalIntegral.integral_mono_on habR hrem_int
                  (habs_int.const_mul (BinaryGrid.value p u))
                  (fun x hx => (hpt_bound x hx).2 u hhi)
                rw [intervalIntegral.integral_const_mul, hW_eq] at hmono
                exact hmono
        · -- Odd `j`: split at midpoint `m` so leading constant cancels (`O(h^(n+3))`!)
          have hrem_eq : remCoeff = SInterval.mulPow2 (-1) (SInterval.sub cj cj) := ite_eq_right hjev
          rw [hrem_eq]
          have hodd : Odd j := Nat.odd_iff.mpr (by omega)
          have ham : va ≤ m := by dsimp [m]; linarith
          have hmb : m ≤ vb := by dsimp [m]; linarith
          have hW2_pos : 0 < W / 2 := half_pos hI_pos
          have hr_W : (∫ x in m..vb, (x - m) ^ j) = W / 2 := by
            rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ j) m, integral_pow]
            have h1 : vb - m = (vb - va) / 2 := by simp [m]; ring
            have h2 : m - m = 0 := sub_self m
            rw [h1, h2, zero_pow (Nat.succ_ne_zero j), sub_zero]
            dsimp [W]
            rw [div_pow, pow_succ']
            have hj1 : ((j + 1 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
            have h2p : (2 : ℝ) ^ j ≠ 0 := by positivity
            push_cast
            field_simp [hj1, h2p]
            ring
          have hl_W : (∫ x in va..m, (m - x) ^ j) = W / 2 := by
            rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ j) m (a := va) (b := m),
              integral_pow]
            have h1 : m - va = (vb - va) / 2 := by simp [m]; ring
            have h2 : m - m = 0 := sub_self m
            rw [h1, h2, zero_pow (Nat.succ_ne_zero j), sub_zero]
            dsimp [W]
            rw [div_pow, pow_succ']
            have hj1 : ((j + 1 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
            have h2p : (2 : ℝ) ^ j ≠ 0 := by positivity
            push_cast
            field_simp [hj1, h2p]
            ring
          have hrem_left : IntervalIntegrable (fun x => f x - P x) volume va m :=
            hrem_int.mono_set (by rw [Set.uIcc_of_le ham, Set.uIcc_of_le habR]; exact Set.Icc_subset_Icc_right hmb)
          have hrem_right : IntervalIntegrable (fun x => f x - P x) volume m vb :=
            hrem_int.mono_set (by rw [Set.uIcc_of_le hmb, Set.uIcc_of_le habR]; exact Set.Icc_subset_Icc_left ham)
          have hsplit_rem : (∫ x in va..vb, (f x - P x)) =
              (∫ x in va..m, (f x - P x)) + (∫ x in m..vb, (f x - P x)) :=
            (intervalIntegral.integral_add_adjacent_intervals hrem_left hrem_right).symm
          set rPos := (∫ x in m..vb, (f x - P x)) / (W / 2)
          set rNeg := (∫ x in va..m, -(f x - P x)) / (W / 2)
          have hm_cj := hcj_mem m hm_mem
          have hrPos_mem : SInterval.mem p rPos cj := by
            have hpow_int : IntervalIntegrable (fun x => (x - m) ^ j) volume m vb :=
              ((continuous_id.sub continuous_const).pow j).intervalIntegrable m vb
            refine ⟨?_, ?_⟩
            · cases hlo : cj.lo with
              | negInf => simp
              | posInf => have := hm_cj.1; simp [hlo] at this
              | finite l =>
                  simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
                  rw [le_div_iff₀ hW2_pos]
                  have hmono := intervalIntegral.integral_mono_on hmb
                    (hpow_int.const_mul (BinaryGrid.value p l)) hrem_right fun x hx => by
                      obtain ⟨ξ, hξ, hfx⟩ := hrem_pt x ⟨ham.trans hx.1, hx.2⟩
                      have hlo' : BinaryGrid.value p l ≤ taylorCoeff j f ξ := by
                        have := (hcj_mem ξ hξ).1; rw [hlo] at this
                        simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using this
                      rw [hfx]
                      exact mul_le_mul_of_nonneg_right hlo' (pow_nonneg (sub_nonneg.mpr hx.1) j)
                  rw [intervalIntegral.integral_const_mul, hr_W] at hmono
                  exact hmono
            · cases hhi : cj.hi with
              | posInf => simp
              | negInf => have := hm_cj.2; simp [hhi] at this
              | finite u =>
                  simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
                  rw [div_le_iff₀ hW2_pos]
                  have hmono := intervalIntegral.integral_mono_on hmb
                    hrem_right (hpow_int.const_mul (BinaryGrid.value p u)) fun x hx => by
                      obtain ⟨ξ, hξ, hfx⟩ := hrem_pt x ⟨ham.trans hx.1, hx.2⟩
                      have hhi' : taylorCoeff j f ξ ≤ BinaryGrid.value p u := by
                        have := (hcj_mem ξ hξ).2; rw [hhi] at this
                        simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using this
                      rw [hfx]
                      exact mul_le_mul_of_nonneg_right hhi' (pow_nonneg (sub_nonneg.mpr hx.1) j)
                  rw [intervalIntegral.integral_const_mul, hr_W] at hmono
                  exact hmono
          have hrNeg_mem : SInterval.mem p rNeg cj := by
            have hpow_int : IntervalIntegrable (fun x => (m - x) ^ j) volume va m :=
              ((continuous_const.sub continuous_id).pow j).intervalIntegrable va m
            refine ⟨?_, ?_⟩
            · cases hlo : cj.lo with
              | negInf => simp
              | posInf => have := hm_cj.1; simp [hlo] at this
              | finite l =>
                  simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
                  rw [le_div_iff₀ hW2_pos]
                  have hmono := intervalIntegral.integral_mono_on ham
                    (hpow_int.const_mul (BinaryGrid.value p l)) hrem_left.neg fun x hx => by
                      obtain ⟨ξ, hξ, hfx⟩ := hrem_pt x ⟨hx.1, hx.2.trans hmb⟩
                      have hlo' : BinaryGrid.value p l ≤ taylorCoeff j f ξ := by
                        have := (hcj_mem ξ hξ).1; rw [hlo] at this
                        simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using this
                      have hneg_pow : -(x - m) ^ j = (m - x) ^ j := by
                        have hsub : x - m = -(m - x) := by ring
                        rw [hsub, hodd.neg_pow, neg_neg]
                      have hneg_fx : -(f x - P x) = taylorCoeff j f ξ * (m - x) ^ j := by
                        rw [hfx, ← mul_neg, hneg_pow]
                      dsimp only [Pi.neg_apply]
                      rw [hneg_fx]
                      exact mul_le_mul_of_nonneg_right hlo' (pow_nonneg (sub_nonneg.mpr hx.2) j)
                  rw [intervalIntegral.integral_const_mul, hl_W] at hmono
                  exact hmono
            · cases hhi : cj.hi with
              | posInf => simp
              | negInf => have := hm_cj.2; simp [hhi] at this
              | finite u =>
                  simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
                  rw [div_le_iff₀ hW2_pos]
                  have hmono := intervalIntegral.integral_mono_on ham
                    hrem_left.neg (hpow_int.const_mul (BinaryGrid.value p u)) fun x hx => by
                      obtain ⟨ξ, hξ, hfx⟩ := hrem_pt x ⟨hx.1, hx.2.trans hmb⟩
                      have hhi' : taylorCoeff j f ξ ≤ BinaryGrid.value p u := by
                        have := (hcj_mem ξ hξ).2; rw [hhi] at this
                        simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using this
                      have hneg_pow : -(x - m) ^ j = (m - x) ^ j := by
                        have hsub : x - m = -(m - x) := by ring
                        rw [hsub, hodd.neg_pow, neg_neg]
                      have hneg_fx : -(f x - P x) = taylorCoeff j f ξ * (m - x) ^ j := by
                        rw [hfx, ← mul_neg, hneg_pow]
                      dsimp only [Pi.neg_apply]
                      rw [hneg_fx]
                      exact mul_le_mul_of_nonneg_right hhi' (pow_nonneg (sub_nonneg.mpr hx.2) j)
                  rw [intervalIntegral.integral_const_mul, hl_W] at hmono
                  exact hmono
          have hcomb := SInterval.mem_mulPow2 (-1) (SInterval.mem_sub hrPos_mem hrNeg_mem)
          have heq_quot : (rPos - rNeg) * (2 : ℝ) ^ (-1 : Int) =
              (∫ x in va..vb, (f x - P x)) / W := by
            dsimp [rPos, rNeg]
            rw [intervalIntegral.integral_neg, hsplit_rem]
            have hW_ne : W ≠ 0 := ne_of_gt hI_pos
            norm_num
            field_simp [hW_ne]
            ring
          rwa [heq_quot] at hcomb
      have hterm := mem_taylorTermWithPow j hPowRem_mem hquot_mem
      rw [div_mul_cancel₀ _ (ne_of_gt hI_pos)] at hterm
      exact hterm

/-! ### Partition Integration & Executable Integrators -/

/-- Sum Riemann cell enclosures over a list of grid subintervals. -/
def sumRiemannCells (p : Nat) (f : SInterval → SInterval) (cells : List (Int × Int)) : SInterval :=
  cells.foldl (fun acc c =>
    SInterval.add acc (riemannCell p c.1 c.2 (f ⟨.finite c.1, .finite c.2⟩))) SInterval.zero

theorem le_of_isValidPartition {lo hi : Int} {cells : List (Int × Int)}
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

/-- Riemann enclosure for any valid partition, using soundness only on the partition's cells. -/
theorem mem_sumRiemannCells_of_cells {p : Nat} {lo hi : Int} {cells : List (Int × Int)}
    (hpart : isValidPartition lo hi cells = true)
    {f : ℝ → ℝ} {fI : SInterval → SInterval}
    (hfI : ∀ c ∈ cells, ∀ x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2),
      SInterval.mem p (f x) (fI ⟨.finite c.1, .finite c.2⟩))
    (hint : ∀ c ∈ cells, IntervalIntegrable f volume (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) :
    SInterval.mem p (∫ x in BinaryGrid.value p lo..BinaryGrid.value p hi, f x)
      (sumRiemannCells p fI cells) := by
  rw [integral_eq_sum_partition hpart hint]
  have hle : ∀ c ∈ cells, c.1 ≤ c.2 := le_of_isValidPartition hpart
  suffices ∀ (accR : ℝ) (accI : SInterval), SInterval.mem p accR accI →
      (∀ c ∈ cells, c.1 ≤ c.2) →
      SInterval.mem p (accR + (cells.map fun c => ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f x).sum)
        (cells.foldl (fun acc c => SInterval.add acc (riemannCell p c.1 c.2 (fI ⟨.finite c.1, .finite c.2⟩))) accI) by
    simpa [sumRiemannCells] using this 0 SInterval.zero (by simp [SInterval.mem_zero_iff]) hle
  clear hpart hle
  induction cells with
  | nil => intro accR accI hacc _; simpa using hacc
  | cons c rest ih =>
      intro accR accI hacc hle
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      have hc_le : c.1 ≤ c.2 := hle c (by simp)
      have hc_int := hint c (by simp)
      have hc_mem := mem_riemannCell hc_le hc_int (hfI c (by simp))
      have hnext := ih (fun c' hc' => hfI c' (by simp [hc']))
        (fun c' hc' => hint c' (by simp [hc']))
        (accR + ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f x)
        (SInterval.add accI (riemannCell p c.1 c.2 (fI ⟨.finite c.1, .finite c.2⟩)))
        (SInterval.mem_add hacc hc_mem)
        (fun c' hc' => hle c' (by simp [hc']))
      simpa [add_assoc] using hnext

/-- General partition soundness theorem: for ANY valid partition of `[lo, hi]`,
    `sumRiemannCells` encloses `∫ x in lo..hi, f x`. -/
theorem mem_sumRiemannCells {p : Nat} {lo hi : Int} {cells : List (Int × Int)}
    (hpart : isValidPartition lo hi cells = true)
    {f : ℝ → ℝ} {fI : SInterval → SInterval}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hint : ∀ c ∈ cells, IntervalIntegrable f volume (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) :
    SInterval.mem p (∫ x in BinaryGrid.value p lo..BinaryGrid.value p hi, f x)
      (sumRiemannCells p fI cells) :=
  mem_sumRiemannCells_of_cells hpart (fun c _ x hx => hfI _ x
    ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.1,
     by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.2⟩) hint

/-- Executable uniform Riemann integrator over `[0, 1]` at precision `p` and subdivision `depth`. -/
def integral01Uniform (p depth : Nat) (f : SInterval → SInterval) : SInterval :=
  sumRiemannCells p f (uniformPartition depth 0 (BinaryGrid.scale p))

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

theorem mem_integral01Uniform {p depth : Nat} {f : ℝ → ℝ} {fI : SInterval → SInterval}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → x ∈ Set.Icc (0 : ℝ) 1 →
      SInterval.mem p (f x) (fI I))
    (hcont : ContinuousOn f (Set.Icc 0 1)) :
    SInterval.mem p (∫ x in (0 : ℝ)..1, f x) (integral01Uniform p depth fI) := by
  have hpart := isValidPartition_uniformPartition depth (BinaryGrid.scale_pos p).le
  have h01 : BinaryGrid.value p 0 = 0 ∧ BinaryGrid.value p (BinaryGrid.scale p) = 1 :=
    ⟨BinaryGrid.value_zero p, BinaryGrid.value_scale p⟩
  have hcell : ∀ c ∈ uniformPartition depth 0 (BinaryGrid.scale p),
      Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) ⊆ Set.Icc 0 1 := by
    intro c hc
    obtain ⟨hc0, _, hc1⟩ := mem_uniformPartition_bounds depth (BinaryGrid.scale_pos p).le c hc
    apply Set.Icc_subset_Icc
    · simpa [h01.1] using (BinaryGrid.value_le_value_iff p 0 c.1).2 hc0
    · simpa [h01.2] using (BinaryGrid.value_le_value_iff p c.2 (BinaryGrid.scale p)).2 hc1
  have hmem := mem_sumRiemannCells_of_cells hpart (fun c hc x hx => hfI _ x
      ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.1,
       by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.2⟩ (hcell c hc hx))
    (fun c hc => by
      obtain ⟨_, hc12, _⟩ := mem_uniformPartition_bounds depth (BinaryGrid.scale_pos p).le c hc
      have hsub : Set.uIcc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) ⊆ Set.Icc 0 1 := by
        rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff p _ _).2 hc12)]
        exact hcell c hc
      exact (hcont.mono hsub).intervalIntegrable)
  simpa [integral01Uniform, h01.1, h01.2] using hmem

/-! ### Taylor Partition Quadrature & Adaptive Subdivision -/

/-- Exact grid enclosure of the midpoint `(value p a + value p b) / 2` on grid `p`. -/
def midInterval (a b : Int) : SInterval :=
  SInterval.mulPow2 (-1) (SInterval.point (a + b))

theorem mem_midInterval (p : Nat) (a b : Int) :
    SInterval.mem p ((BinaryGrid.value p a + BinaryGrid.value p b) / 2) (midInterval a b) := by
  have h0 : SInterval.mem p (BinaryGrid.value p (a + b)) (SInterval.point (a + b)) := by
    rw [SInterval.mem_point_iff]
  have h1 := SInterval.mem_mulPow2 (-1) h0
  have heq : BinaryGrid.value p (a + b) * (2 : ℝ) ^ (-1 : Int) =
      (BinaryGrid.value p a + BinaryGrid.value p b) / 2 := by
    rw [BinaryGrid.value_add, zpow_neg_one, div_eq_mul_inv]
  rwa [heq] at h1

/-- Sum order-`n` Taylor quadrature cell enclosures over a list of grid subintervals. -/
def sumTaylorCells (p n : Nat) (fMid : Int → Int → Carrier [n])
    (fCell : Int → Int → Carrier [n + 1]) (cells : List (Int × Int)) : SInterval :=
  cells.foldl (fun acc c =>
    SInterval.add acc (taylorQuadCell p n c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2))) SInterval.zero

/-- General Taylor partition soundness theorem: for ANY valid partition of `[lo, hi]`,
    `sumTaylorCells` encloses `∫ x in lo..hi, f x`. -/
theorem mem_sumTaylorCells {p n : Nat} {lo hi : Int} {cells : List (Int × Int)}
    (hpart : isValidPartition lo hi cells = true)
    {f : ℝ → ℝ}
    {fMid : Int → Int → Carrier [n]} {fCell : Int → Int → Carrier [n + 1]}
    (hfMid : ∀ c ∈ cells,
      SoundAt p [n] (fMid c.1 c.2) ((BinaryGrid.value p c.1 + BinaryGrid.value p c.2) / 2, ())
        (fun q => f q.1))
    (hfCell : ∀ c ∈ cells, ∀ x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2),
      SoundAt p [n + 1] (fCell c.1 c.2) (x, ()) (fun q => f q.1))
    (hint : ∀ c ∈ cells,
      IntervalIntegrable f volume (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) :
    SInterval.mem p (∫ x in BinaryGrid.value p lo..BinaryGrid.value p hi, f x)
      (sumTaylorCells p n fMid fCell cells) := by
  rw [integral_eq_sum_partition hpart hint]
  have hle : ∀ c ∈ cells, c.1 ≤ c.2 := le_of_isValidPartition hpart
  suffices ∀ (accR : ℝ) (accI : SInterval), SInterval.mem p accR accI →
      (∀ c ∈ cells, c.1 ≤ c.2) →
      SInterval.mem p
        (accR + (cells.map fun c => ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f x).sum)
        (cells.foldl (fun acc c =>
          SInterval.add acc (taylorQuadCell p n c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2))) accI) by
    simpa [sumTaylorCells] using this 0 SInterval.zero (by simp [SInterval.mem_zero_iff]) hle
  clear hpart hle
  induction cells with
  | nil => intro accR accI hacc _; simpa using hacc
  | cons c rest ih =>
      intro accR accI hacc hle
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      have hc_le : c.1 ≤ c.2 := hle c (by simp)
      have hc_int := hint c (by simp)
      have hc_mem := mem_taylorQuadCell hc_le hc_int (hfMid c (by simp)) (hfCell c (by simp))
      have hnext := ih
        (fun c' hc' => hfMid c' (by simp [hc']))
        (fun c' hc' => hfCell c' (by simp [hc']))
        (fun c' hc' => hint c' (by simp [hc']))
        (accR + ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f x)
        (SInterval.add accI (taylorQuadCell p n c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2)))
        (SInterval.mem_add hacc hc_mem)
        (fun c' hc' => hle c' (by simp [hc']))
      simpa [add_assoc] using hnext

/-- Bisect the `idx`-th cell `(a, b)` of a partition at its integer midpoint `(a + b) / 2`. -/
def bisectAt : Nat → List (Int × Int) → List (Int × Int)
  | _, [] => []
  | 0, (a, b) :: rest =>
      let m := (a + b) / 2
      (a, m) :: (m, b) :: rest
  | i + 1, c :: rest => c :: bisectAt i rest

theorem isValidPartition_bisectAt {lo hi : Int} {cells : List (Int × Int)} (idx : Nat)
    (hpart : isValidPartition lo hi cells = true) :
    isValidPartition lo hi (bisectAt idx cells) = true := by
  induction cells generalizing lo idx with
  | nil => simpa [bisectAt] using hpart
  | cons c rest ih =>
      rcases c with ⟨a, b⟩
      simp only [isValidPartition, Bool.and_eq_true, decide_eq_true_eq] at hpart
      cases idx with
      | zero =>
          simp only [bisectAt, isValidPartition, Bool.and_eq_true, decide_eq_true_eq, true_and]
          have h1 : a ≤ (a + b) / 2 := by omega
          have h2 : (a + b) / 2 ≤ b := by omega
          exact ⟨⟨hpart.1.1, h1⟩, h2, hpart.2⟩
      | succ i =>
          simp only [bisectAt, isValidPartition, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hpart.1, ih i hpart.2⟩

theorem mem_bisectAt_bounds {lo hi : Int} {cells : List (Int × Int)} (idx : Nat)
    (hb : ∀ c ∈ cells, lo ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ hi) :
    ∀ c ∈ bisectAt idx cells, lo ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ hi := by
  induction cells generalizing idx with
  | nil => intro c hc; simp [bisectAt] at hc
  | cons c0 rest ih =>
      rcases c0 with ⟨a, b⟩
      have hc0 := hb (a, b) (by simp)
      have hrest : ∀ c ∈ rest, lo ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ hi := fun c hc => hb c (by simp [hc])
      cases idx with
      | zero =>
          intro c hc
          simp only [bisectAt, List.mem_cons] at hc
          have h1 : a ≤ (a + b) / 2 := by omega
          have h2 : (a + b) / 2 ≤ b := by omega
          rcases hc with rfl | rfl | hm
          · exact ⟨hc0.1, h1, h2.trans hc0.2.2⟩
          · exact ⟨hc0.1.trans h1, h2, hc0.2.2⟩
          · exact hrest c hm
      | succ i =>
          intro c hc
          simp only [bisectAt, List.mem_cons] at hc
          rcases hc with rfl | hm
          · exact hc0
          · exact ih i hrest c hm

/-- Uncertainty score `(isUnbounded, estWidth, gridSpan)` for adaptive Taylor cell selection.
    Non-bisectable cells (`b - a ≤ 1`) receive score `(false, 0, 0)`. -/
def taylorCellScore (p n : Nat)
    (fMid : Int → Int → Carrier [n]) (fCell : Int → Int → Carrier [n + 1])
    (c : Int × Int) : Bool × Nat × Nat :=
  if c.1 + 1 < c.2 then
    let est := taylorQuadCell p n c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2)
    let span := (c.2 - c.1).toNat
    if est.isEmpty then (false, 0, span)
    else
      match est with
      | ⟨.finite l, .finite u⟩ => (false, (u - l).toNat, span)
      | _ => (true, span, span)
  else
    (false, 0, 0)

def scoreGt (a b : Bool × Nat × Nat) : Bool :=
  if a.1 != b.1 then a.1
  else if a.2.1 != b.2.1 then decide (b.2.1 < a.2.1)
  else decide (b.2.2 < a.2.2)

def bestCellIdxAux (curIdx curBestIdx : Nat) (curBestScore : Bool × Nat × Nat) :
    List ((Int × Int) × (Bool × Nat × Nat)) → Nat × (Bool × Nat × Nat)
  | [] => (curBestIdx, curBestScore)
  | (_, sc) :: rest =>
      if scoreGt sc curBestScore then
        bestCellIdxAux (curIdx + 1) curIdx sc rest
      else
        bestCellIdxAux (curIdx + 1) curBestIdx curBestScore rest

def bisectScoredAt (scoreFn : Int × Int → Bool × Nat × Nat) :
    Nat → List ((Int × Int) × (Bool × Nat × Nat)) → List ((Int × Int) × (Bool × Nat × Nat))
  | _, [] => []
  | 0, ((a, b), _) :: rest =>
      let m := (a + b) / 2
      ((a, m), scoreFn (a, m)) :: ((m, b), scoreFn (m, b)) :: rest
  | i + 1, item :: rest => item :: bisectScoredAt scoreFn i rest

private theorem map_fst_bisectScoredAt (scoreFn : Int × Int → Bool × Nat × Nat)
    (idx : Nat) (items : List ((Int × Int) × (Bool × Nat × Nat))) :
    (bisectScoredAt scoreFn idx items).map Prod.fst = bisectAt idx (items.map Prod.fst) := by
  induction items generalizing idx with
  | nil => simp [bisectScoredAt, bisectAt]
  | cons item rest ih =>
      rcases item with ⟨⟨a, b⟩, _⟩
      cases idx with
      | zero => simp [bisectScoredAt, bisectAt]
      | succ i => simp [bisectScoredAt, bisectAt, ih i]

private theorem length_bisectScoredAt_le (scoreFn : Int × Int → Bool × Nat × Nat)
    (idx : Nat) (items : List ((Int × Int) × (Bool × Nat × Nat))) :
    (bisectScoredAt scoreFn idx items).length ≤ items.length + 1 := by
  induction items generalizing idx with
  | nil => simp [bisectScoredAt]
  | cons item rest ih =>
      rcases item with ⟨⟨a, b⟩, _⟩
      cases idx with
      | zero => simp [bisectScoredAt]
      | succ i =>
          simp only [bisectScoredAt, List.length_cons]
          have := ih i
          omega

def adaptiveLoop (scoreFn : Int × Int → Bool × Nat × Nat) (tol : Nat) :
    Nat → List ((Int × Int) × (Bool × Nat × Nat)) → List (Int × Int)
  | 0, items => items.map Prod.fst
  | steps + 1, items =>
      match items with
      | [] => []
      | (_, sc0) :: rest =>
          let (idx, bestSc) := bestCellIdxAux 1 0 sc0 rest
          if bestSc.2.2 = 0 || (!bestSc.1 && bestSc.2.1 ≤ tol) then
            items.map Prod.fst
          else
            adaptiveLoop scoreFn tol steps (bisectScoredAt scoreFn idx items)

theorem isValidPartition_adaptiveLoop (scoreFn : Int × Int → Bool × Nat × Nat) (tol : Nat)
    (steps : Nat) {lo hi : Int} (items : List ((Int × Int) × (Bool × Nat × Nat)))
    (hpart : isValidPartition lo hi (items.map Prod.fst) = true) :
    isValidPartition lo hi (adaptiveLoop scoreFn tol steps items) = true := by
  induction steps generalizing items with
  | zero => exact hpart
  | succ s ih =>
      cases items with
      | nil => exact hpart
      | cons hd rest =>
          rcases hd with ⟨c0, sc0⟩
          simp only [adaptiveLoop]
          split
          · exact hpart
          · apply ih
            rw [map_fst_bisectScoredAt]
            exact isValidPartition_bisectAt _ hpart

private theorem mem_adaptiveLoop_bounds (scoreFn : Int × Int → Bool × Nat × Nat) (tol : Nat)
    (steps : Nat) {lo hi : Int} (items : List ((Int × Int) × (Bool × Nat × Nat)))
    (hb : ∀ c ∈ items.map Prod.fst, lo ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ hi) :
    ∀ c ∈ adaptiveLoop scoreFn tol steps items, lo ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ hi := by
  induction steps generalizing items with
  | zero => exact hb
  | succ s ih =>
      cases items with
      | nil => exact hb
      | cons hd rest =>
          rcases hd with ⟨c0, sc0⟩
          simp only [adaptiveLoop]
          split
          · exact hb
          · apply ih
            rw [map_fst_bisectScoredAt]
            exact mem_bisectAt_bounds _ hb

private theorem length_adaptiveLoop_le (scoreFn : Int × Int → Bool × Nat × Nat) (tol : Nat)
    (steps : Nat) (items : List ((Int × Int) × (Bool × Nat × Nat))) :
    (adaptiveLoop scoreFn tol steps items).length ≤ items.length + steps := by
  induction steps generalizing items with
  | zero => simp [adaptiveLoop]
  | succ s ih =>
      cases items with
      | nil => simp [adaptiveLoop]
      | cons hd rest =>
          rcases hd with ⟨c0, sc0⟩
          simp only [adaptiveLoop]
          split
          · simp
          · have h1 := ih (bisectScoredAt scoreFn
              (bestCellIdxAux 1 0 sc0 rest).1 ((c0, sc0) :: rest))
            have h2 := length_bisectScoredAt_le scoreFn
              (bestCellIdxAux 1 0 sc0 rest).1 ((c0, sc0) :: rest)
            omega

/-- Adaptive Taylor quadrature partition on `[lo, hi]`: repeatedly bisects the highest-uncertainty
    (widest / unbounded) bisectable cell up to `maxCells` total cells, stopping early if every
    bisectable cell has enclosure width `≤ tol`. -/
def adaptiveTaylorPartition (p n : Nat)
    (fMid : Int → Int → Carrier [n]) (fCell : Int → Int → Carrier [n + 1])
    (lo hi : Int) (maxCells : Nat) (tol : Nat := 0) : List (Int × Int) :=
  let scoreFn := taylorCellScore p n fMid fCell
  adaptiveLoop scoreFn tol (maxCells - 1) [((lo, hi), scoreFn (lo, hi))]

theorem isValidPartition_adaptiveTaylorPartition (p n : Nat)
    (fMid : Int → Int → Carrier [n]) (fCell : Int → Int → Carrier [n + 1])
    {lo hi : Int} (h : lo ≤ hi) (maxCells : Nat) (tol : Nat := 0) :
    isValidPartition lo hi (adaptiveTaylorPartition p n fMid fCell lo hi maxCells tol) = true := by
  apply isValidPartition_adaptiveLoop
  simp [isValidPartition, h]

theorem mem_adaptiveTaylorPartition_bounds (p n : Nat)
    (fMid : Int → Int → Carrier [n]) (fCell : Int → Int → Carrier [n + 1])
    {lo hi : Int} (h : lo ≤ hi) (maxCells : Nat) (tol : Nat := 0) :
    ∀ c ∈ adaptiveTaylorPartition p n fMid fCell lo hi maxCells tol,
      lo ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ hi := by
  apply mem_adaptiveLoop_bounds
  intro c hc
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
  subst hc
  exact ⟨le_rfl, h, le_rfl⟩

theorem length_adaptiveTaylorPartition_le (p n : Nat)
    (fMid : Int → Int → Carrier [n]) (fCell : Int → Int → Carrier [n + 1])
    (lo hi : Int) (maxCells : Nat) (tol : Nat := 0) :
    (adaptiveTaylorPartition p n fMid fCell lo hi maxCells tol).length ≤ max maxCells 1 := by
  dsimp only [adaptiveTaylorPartition]
  have h := length_adaptiveLoop_le (taylorCellScore p n fMid fCell) tol (maxCells - 1)
    [((lo, hi), taylorCellScore p n fMid fCell (lo, hi))]
  simp only [List.length_singleton] at h
  omega

/-- Executable adaptive Taylor integrator over `[0, 1]` given grid-indexed midpoint and cell jets. -/
def integral01TaylorAdaptiveCells (p n : Nat)
    (fMid : Int → Int → Carrier [n]) (fCell : Int → Int → Carrier [n + 1])
    (maxCells : Nat) (tol : Nat := 0) : SInterval :=
  let cells := adaptiveTaylorPartition p n fMid fCell 0 (BinaryGrid.scale p) maxCells tol
  sumTaylorCells p n fMid fCell cells

theorem mem_integral01TaylorAdaptiveCells {p n : Nat} {f : ℝ → ℝ}
    {fMid : Int → Int → Carrier [n]} {fCell : Int → Int → Carrier [n + 1]}
    (hfMid : ∀ (a b : Int), 0 ≤ a → a ≤ b → b ≤ BinaryGrid.scale p →
      SoundAt p [n] (fMid a b) ((BinaryGrid.value p a + BinaryGrid.value p b) / 2, ())
        (fun q => f q.1))
    (hfCell : ∀ (a b : Int), 0 ≤ a → a ≤ b → b ≤ BinaryGrid.scale p →
      ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
        SoundAt p [n + 1] (fCell a b) (x, ()) (fun q => f q.1))
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (maxCells : Nat) (tol : Nat := 0) :
    SInterval.mem p (∫ x in (0 : ℝ)..1, f x)
      (integral01TaylorAdaptiveCells p n fMid fCell maxCells tol) := by
  have hpart := isValidPartition_adaptiveTaylorPartition p n fMid fCell
    (BinaryGrid.scale_pos p).le maxCells tol
  have hb := mem_adaptiveTaylorPartition_bounds p n fMid fCell
    (BinaryGrid.scale_pos p).le maxCells tol
  have h01 : BinaryGrid.value p 0 = 0 ∧ BinaryGrid.value p (BinaryGrid.scale p) = 1 :=
    ⟨BinaryGrid.value_zero p, BinaryGrid.value_scale p⟩
  have hmem := mem_sumTaylorCells hpart
    (fun c hc => by
      obtain ⟨hc0, hc12, hc1⟩ := hb c hc
      exact hfMid c.1 c.2 hc0 hc12 hc1)
    (fun c hc => by
      obtain ⟨hc0, hc12, hc1⟩ := hb c hc
      exact hfCell c.1 c.2 hc0 hc12 hc1)
    (fun c hc => by
      obtain ⟨hc0, hc12, hc1⟩ := hb c hc
      have hsub : Set.uIcc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) ⊆ Set.Icc 0 1 := by
        rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff p _ _).2 hc12)]
        apply Set.Icc_subset_Icc
        · simpa [h01.1] using (BinaryGrid.value_le_value_iff p 0 c.1).2 hc0
        · simpa [h01.2] using (BinaryGrid.value_le_value_iff p c.2 (BinaryGrid.scale p)).2 hc1
      exact (hcont.mono hsub).intervalIntegrable)
  simpa [integral01TaylorAdaptiveCells, h01.1, h01.2] using hmem

/-- Executable adaptive order-`n` Taylor integrator over `[0, 1]` from interval jet evaluators. -/
def integral01TaylorAdaptive (p n maxCells : Nat)
    (fMid : SInterval → Carrier [n]) (fCell : SInterval → Carrier [n + 1])
    (tol : Nat := 0) : SInterval :=
  integral01TaylorAdaptiveCells p n
    (fun a b => fMid (midInterval a b))
    (fun a b => fCell ⟨.finite a, .finite b⟩)
    maxCells tol

theorem mem_integral01TaylorAdaptive {p n maxCells : Nat} {f : ℝ → ℝ}
    {fMid : SInterval → Carrier [n]} {fCell : SInterval → Carrier [n + 1]}
    (hfMid : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p [n] (fMid I) (x, ()) (fun q => f q.1))
    (hfCell : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p [n + 1] (fCell I) (x, ()) (fun q => f q.1))
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (tol : Nat := 0) :
    SInterval.mem p (∫ x in (0 : ℝ)..1, f x)
      (integral01TaylorAdaptive p n maxCells fMid fCell tol) := by
  apply mem_integral01TaylorAdaptiveCells
  · intro a b _ _ _
    exact hfMid (midInterval a b) ((BinaryGrid.value p a + BinaryGrid.value p b) / 2)
      (mem_midInterval p a b)
  · intro a b _ _ _ x hx
    exact hfCell ⟨.finite a, .finite b⟩ x
      ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.1,
       by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.2⟩
  · exact hcont


end Smooth.Integral
