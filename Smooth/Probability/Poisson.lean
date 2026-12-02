module

public import Smooth.Probability.Erf
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# Verified Poisson Expectations (`Smooth.Probability.Poisson`)

Verified `poissonExpectation` with factorial tail truncation bounds and rate-parameter
differentiation.
-/

namespace Smooth.Probability

open Smooth
open Smooth.Integral
open FloatLib.Numerics.Interval
open MeasureTheory
open scoped Nat Topology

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


end Smooth.Probability
