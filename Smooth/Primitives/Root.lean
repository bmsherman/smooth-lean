module

public import Smooth.Core.JetElementary
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Monotone

@[expose] public section

/-!
# Verified Root Finding and Implicit Function Differentiation (`Smooth.Root`)

Implements verified 1D root finding and order-1 implicit differentiation over extended
binary-grid intervals `SInterval` and nested Taylor jets `Carrier`:

- **Interval Newton (`newtonStep`, `newtonContract`)**:
  Mean-value Newton contraction `(m - fm / dfI).join [a, b]` with `mem_newtonStep` via
  Mathlib's `exists_deriv_eq_slope`, plus `exists_unique_root_of_sign_change_and_deriv`.
- **Bracketed Bisection + Interval Newton (`cutRootOn`, `cutRoot`)**:
  Soundness against every root in a monotone bracket and root existence via the
  Intermediate Value Theorem (`intermediate_value_Icc` / `intermediate_value_Icc'`).
- **Leftmost Root for Raytracing (`firstRoot`)**:
  Left-to-right certified subdivision on `[0, 1]` producing a certified positive prefix
  `[0, posEnd]` and a root bracket enclosing `r* = sInf { x ∈ Set.Icc 0 1 | f x ≤ 0 }`,
  certifying `f r* = 0` and `∀ x ∈ Set.Ico 0 r*, 0 < f x`.
- **Implicit Function Theorem Lifting (`iftDeriv1`, `contDiffAt_implicit_root`, `iftJet1`, `rootCarrier`)**:
  Order-1 implicit differentiation `deriv r t₀ = -∂_t F / ∂_r F`, smoothness lifting via
  Mathlib's `ContDiffAt.implicitFunction`, `Carrier [1]` construction, and arbitrary-shape
  `Carrier s` lifting with `smooth := false` fallback when `0 ∈ ∂_r F` or higher order / nested
  derivatives are not certified.
-/

namespace Smooth.Root

open Smooth
open FloatLib.Numerics.Interval
open scoped ContDiff Topology

/-! ### Internal `SInterval` Sign & Grid Helpers -/

/-- Check whether `I` is nonempty and strictly positive (`0 < lo`). -/
def isStrictPos (I : SInterval) : Bool :=
  !I.isEmpty && I.isPos

/-- Check whether `I` is nonempty and strictly negative (`hi < 0`). -/
def isStrictNeg (I : SInterval) : Bool :=
  !I.isEmpty && I.isNeg

/-- Check whether `I` is nonempty and bounded above by `0` (`hi ≤ 0`). -/
def isNonposInterval (I : SInterval) : Bool :=
  !I.isEmpty && I.hi.isNonpos

theorem pos_of_isStrictPos {p : Nat} {x : ℝ} {I : SInterval}
    (h : isStrictPos I = true) (hx : SInterval.mem p x I) : 0 < x := by
  simp only [isStrictPos, Bool.and_eq_true] at h
  exact SInterval.pos_of_isPos h.2 hx

theorem neg_of_isStrictNeg {p : Nat} {x : ℝ} {I : SInterval}
    (h : isStrictNeg I = true) (hx : SInterval.mem p x I) : x < 0 := by
  simp only [isStrictNeg, Bool.and_eq_true] at h
  exact SInterval.neg_of_isNeg h.2 hx

theorem nonpos_of_isNonposInterval {p : Nat} {x : ℝ} {I : SInterval}
    (h : isNonposInterval I = true) (hx : SInterval.mem p x I) : x ≤ 0 := by
  simp only [isNonposInterval, Bool.and_eq_true] at h
  rcases hx with ⟨_, hhi⟩
  cases hhi' : I.hi with
  | posInf => simp [hhi', EBound.isNonpos] at h
  | negInf => simp [hhi'] at hhi
  | finite b =>
      simp only [hhi', EBound.isNonpos, decide_eq_true_eq] at h
      simp only [hhi', EBound.toEReal_finite, EReal.coe_le_coe_iff] at hhi
      have hb : BinaryGrid.value p b ≤ 0 := by
        simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p b 0).2 h.2
      exact hhi.trans hb

/-- Check whether `I` is nonempty and bounded below by `0` (`0 ≤ lo`). -/
def isNonnegInterval (I : SInterval) : Bool :=
  !I.isEmpty && match I.lo with
    | .finite a => decide (0 ≤ a)
    | _ => false

theorem nonneg_of_isNonnegInterval {p : Nat} {x : ℝ} {I : SInterval}
    (h : isNonnegInterval I = true) (hx : SInterval.mem p x I) : 0 ≤ x := by
  simp only [isNonnegInterval, Bool.and_eq_true] at h
  rcases hx with ⟨hlo, _⟩
  cases hlo' : I.lo with
  | posInf => simp [hlo'] at h
  | negInf => simp [hlo'] at h
  | finite a =>
      simp only [hlo', decide_eq_true_eq] at h
      simp only [hlo', EBound.toEReal_finite, EReal.coe_le_coe_iff] at hlo
      have ha : 0 ≤ BinaryGrid.value p a := by
        simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 a).2 h.2
      exact ha.trans hlo

private theorem mem_finite_iff {p : Nat} {x : ℝ} {a b : Int} :
    SInterval.mem p x ⟨.finite a, .finite b⟩ ↔
      x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) := by
  simp [SInterval.mem, Set.mem_Icc]

private theorem midpoint_between {a b : Int} (hab : a ≤ b) :
    a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
  omega

private theorem mem_of_not_isEmpty_finite {p : Nat} {x : ℝ} {I : SInterval}
    (hx : SInterval.mem p x I) : I.isEmpty = false := by
  by_cases h : I.isEmpty = true
  · exact False.elim (SInterval.not_mem_of_isEmpty h hx)
  · simp_all

/-! ### 1. Verified Interval Newton (`newtonStep`, `newtonContract`) -/

/-- Single Interval Newton step on `[a, b]` at grid precision `p`:
    computes `(m - fm / dfI).join [a, b]` where `m = (a + b) / 2` when `0 ∉ dfI`
    (i.e. `dfI.isPos || dfI.isNeg`), and safely returns `[a, b]` when `0 ∈ dfI`
    (or `empty` if `[a, b]`, `fm`, or `dfI` is empty). -/
def newtonStep (p : Nat) (a b : Int) (fm dfI : SInterval) : SInterval :=
  let box : SInterval := ⟨.finite a, .finite b⟩
  if box.isEmpty || fm.isEmpty || dfI.isEmpty then SInterval.empty
  else if dfI.isPos || dfI.isNeg then
    let m := (a + b) / 2
    let step := SInterval.sub (SInterval.point m) (SInterval.div p fm dfI)
    step.join box
  else
    box

theorem newtonStep_subset {p : Nat} {a b : Int} {fm dfI : SInterval} {x : ℝ}
    (hx : SInterval.mem p x (newtonStep p a b fm dfI)) :
    a ≤ b ∧ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) := by
  unfold newtonStep at hx
  dsimp only at hx
  split at hx
  · exact False.elim (SInterval.not_mem_empty p x hx)
  · split at hx
    · have hbox : SInterval.mem p x ⟨.finite a, .finite b⟩ := by
        have hlo : (EBound.finite a).toEReal p ≤ (x : EReal) :=
          le_trans (by simp [SInterval.join, EBound.toEReal_max]) hx.1
        have hhi : (x : EReal) ≤ (EBound.finite b).toEReal p :=
          le_trans hx.2 (by simp [SInterval.join, EBound.toEReal_min])
        exact ⟨hlo, hhi⟩
      have hmem := mem_finite_iff.1 hbox
      have hab : a ≤ b := (BinaryGrid.value_le_value_iff p a b).1 (hmem.1.trans hmem.2)
      exact ⟨hab, hmem⟩
    · have hmem := mem_finite_iff.1 hx
      have hab : a ≤ b := (BinaryGrid.value_le_value_iff p a b).1 (hmem.1.trans hmem.2)
      exact ⟨hab, hmem⟩

private theorem newtonStep_finite_bounds_of_mem {p : Nat} {a b : Int} {fm dfI : SInterval} {x : ℝ}
    (hx : SInterval.mem p x (newtonStep p a b fm dfI)) :
    ∃ a' b' : Int, newtonStep p a b fm dfI = ⟨.finite a', .finite b'⟩ ∧
      a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b := by
  unfold newtonStep at hx ⊢
  dsimp only at hx ⊢
  split
  · rename_i h
    simp only [h, ↓reduceIte] at hx
    exact False.elim (SInterval.not_mem_empty p x hx)
  · split
    · rename_i hnot hsign
      simp only [hnot, Bool.false_eq_true, ↓reduceIte, hsign] at hx
      set m := (a + b) / 2
      set step := SInterval.sub (SInterval.point m) (SInterval.div p fm dfI)
      cases hlo : step.lo with
      | posInf =>
          have := hx.1
          simp [SInterval.join, hlo, EBound.max] at this
      | negInf =>
          cases hhi : step.hi with
          | negInf =>
              have := hx.2
              simp [SInterval.join, hhi, EBound.min] at this
          | posInf =>
              refine ⟨a, b, ?_, le_rfl, ?_, le_rfl⟩
              · simp [SInterval.join, hlo, hhi, EBound.max, EBound.min]
              · have hmem := mem_finite_iff.1 (⟨by simpa [SInterval.join, hlo, EBound.max] using hx.1,
                  by simpa [SInterval.join, hhi, EBound.min] using hx.2⟩ :
                  SInterval.mem p x ⟨.finite a, .finite b⟩)
                exact (BinaryGrid.value_le_value_iff p a b).1 (hmem.1.trans hmem.2)
          | finite d =>
              have hmem := mem_finite_iff.1 (⟨by simpa [SInterval.join, hlo, EBound.max] using hx.1,
                by simpa [SInterval.join, hhi, EBound.min] using hx.2⟩ :
                SInterval.mem p x ⟨.finite a, .finite (Min.min d b)⟩)
              have hle := (BinaryGrid.value_le_value_iff p a (Min.min d b)).1 (hmem.1.trans hmem.2)
              refine ⟨a, Min.min d b, ?_, le_rfl, hle, min_le_right d b⟩
              simp [SInterval.join, hlo, hhi, EBound.max, EBound.min]
      | finite c =>
          cases hhi : step.hi with
          | negInf =>
              have := hx.2
              simp [SInterval.join, hhi, EBound.min] at this
          | posInf =>
              have hmem := mem_finite_iff.1 (⟨by simpa [SInterval.join, hlo, EBound.max] using hx.1,
                by simpa [SInterval.join, hhi, EBound.min] using hx.2⟩ :
                SInterval.mem p x ⟨.finite (Max.max c a), .finite b⟩)
              have hle := (BinaryGrid.value_le_value_iff p (Max.max c a) b).1 (hmem.1.trans hmem.2)
              refine ⟨Max.max c a, b, ?_, le_max_right c a, hle, le_rfl⟩
              simp [SInterval.join, hlo, hhi, EBound.max, EBound.min]
          | finite d =>
              have hmem := mem_finite_iff.1 (⟨by simpa [SInterval.join, hlo, EBound.max] using hx.1,
                by simpa [SInterval.join, hhi, EBound.min] using hx.2⟩ :
                SInterval.mem p x ⟨.finite (Max.max c a), .finite (Min.min d b)⟩)
              have hle := (BinaryGrid.value_le_value_iff p (Max.max c a) (Min.min d b)).1
                (hmem.1.trans hmem.2)
              refine ⟨Max.max c a, Min.min d b, ?_, le_max_right c a, hle, min_le_right d b⟩
              simp [SInterval.join, hlo, hhi, EBound.max, EBound.min]
    · rename_i hnot hsign
      simp only [hnot, Bool.false_eq_true, ↓reduceIte, hsign] at hx
      have hmem := mem_finite_iff.1 hx
      have hab : a ≤ b := (BinaryGrid.value_le_value_iff p a b).1 (hmem.1.trans hmem.2)
      exact ⟨a, b, rfl, le_rfl, hab, le_rfl⟩

/-- Soundness of `newtonStep` using Mathlib's Mean Value Theorem (`exists_deriv_eq_slope`)
    with derivative enclosed on the open interval `(va, vb)`. -/
theorem mem_newtonStep_Ioo {p : Nat} {a b : Int} {r : ℝ} {f : ℝ → ℝ} {fm dfI : SInterval}
    (hab : a ≤ b)
    (hr_mem : r ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b))
    (hr : f r = 0)
    (hcont : ContinuousOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hfm : SInterval.mem p (f (BinaryGrid.value p ((a + b) / 2))) fm)
    (hdf : ∀ x ∈ Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b), SInterval.mem p (deriv f x) dfI)
    (hdf_ne : dfI.isEmpty = false) :
    SInterval.mem p r (newtonStep p a b fm dfI) := by
  have hfm_ne : fm.isEmpty = false := mem_of_not_isEmpty_finite hfm
  have hbox_ne : ({ lo := EBound.finite a, hi := EBound.finite b } : SInterval).isEmpty = false := by
    simp [SInterval.isEmpty, EBound.blt, hab]
  have hne_cond : (({ lo := EBound.finite a, hi := EBound.finite b } : SInterval).isEmpty ||
      fm.isEmpty || dfI.isEmpty) = false := by
    rw [hbox_ne, hfm_ne, hdf_ne]; rfl
  unfold newtonStep
  simp only [hne_cond, Bool.false_eq_true, ↓reduceIte]
  by_cases hsign : (dfI.isPos || dfI.isNeg) = true
  · simp only [hsign, ↓reduceIte]
    have hbox_mem : SInterval.mem p r ⟨.finite a, .finite b⟩ := mem_finite_iff.2 hr_mem
    refine SInterval.mem_join ?_ hbox_mem
    set m := (a + b) / 2
    set vm := BinaryGrid.value p m
    have hm_int : a ≤ m ∧ m ≤ b := midpoint_between hab
    have hm_mem : vm ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) :=
      ⟨(BinaryGrid.value_le_value_iff p a m).2 hm_int.1,
       (BinaryGrid.value_le_value_iff p m b).2 hm_int.2⟩
    have hvm_pt : SInterval.mem p vm (SInterval.point m) := (SInterval.mem_point_iff p vm m).2 rfl
    by_cases hrm : r = vm
    · -- When `r = vm`, `f vm = 0` so `r = vm - f vm / d` (and `0 ∈ SInterval.div p fm dfI`
      -- unconditionally whenever `0 ∈ fm` and `!dfI.isEmpty`).
      have hfm0 : SInterval.mem p (0 : ℝ) fm := by
        simpa [← hrm, hr] using hfm
      have hdiv0 : SInterval.mem p (0 : ℝ) (SInterval.div p fm dfI) := by
        rcases dfI with ⟨lo, hi⟩
        cases lo with
        | negInf =>
            cases hi with
            | negInf =>
                have h1 : ({ lo := EBound.negInf, hi := EBound.negInf } : SInterval).isEmpty = false := rfl
                unfold SInterval.div SInterval.recip
                simp only [hfm_ne, h1, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                have hmul := SInterval.mem_mul hfm0 (SInterval.mem_realLine p 0)
                rwa [mul_zero] at hmul
            | finite d =>
                have hd : SInterval.mem p (BinaryGrid.value p d) ⟨.negInf, .finite d⟩ :=
                  ⟨by simp, by simp⟩
                have hdiv := SInterval.mem_div hfm0 hd
                rwa [zero_div] at hdiv
            | posInf =>
                have hdiv := SInterval.mem_div hfm0 (SInterval.mem_realLine p 0)
                rw [zero_div] at hdiv
                exact hdiv
        | finite c =>
            cases hi with
            | negInf => simp [SInterval.isEmpty, EBound.blt] at hdf_ne
            | finite d =>
                have hcd : c ≤ d := by
                  simpa [SInterval.isEmpty, EBound.blt] using hdf_ne
                have hc : SInterval.mem p (BinaryGrid.value p c) ⟨.finite c, .finite d⟩ :=
                  ⟨by simp, by
                    simpa [EBound.toEReal_finite, EReal.coe_le_coe_iff] using
                      (BinaryGrid.value_le_value_iff p c d).2 hcd⟩
                have hdiv := SInterval.mem_div hfm0 hc
                rwa [zero_div] at hdiv
            | posInf =>
                have hc : SInterval.mem p (BinaryGrid.value p c) ⟨.finite c, .posInf⟩ :=
                  ⟨by simp, by simp⟩
                have hdiv := SInterval.mem_div hfm0 hc
                rwa [zero_div] at hdiv
        | posInf =>
            cases hi with
            | negInf | finite _ => simp [SInterval.isEmpty, EBound.blt] at hdf_ne
            | posInf =>
                have h1 : ({ lo := EBound.posInf, hi := EBound.posInf } : SInterval).isEmpty = false := rfl
                unfold SInterval.div SInterval.recip
                simp only [hfm_ne, h1, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                have hmul := SInterval.mem_mul hfm0 (SInterval.mem_realLine p 0)
                rwa [mul_zero] at hmul
      have hsub := SInterval.mem_sub hvm_pt hdiv0
      simpa [sub_zero, ← hrm] using hsub
    · -- When `r ≠ vm`, apply MVT on `[r, vm]` or `[vm, r]`.
      have hslope : ∃ ξ ∈ Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b),
          deriv f ξ = f vm / (vm - r) := by
        rcases lt_or_gt_of_ne hrm with hlt | hgt
        · have hsub_icc : Set.Icc r vm ⊆ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) :=
            Set.Icc_subset_Icc hr_mem.1 hm_mem.2
          have hsub_ioo : Set.Ioo r vm ⊆ Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b) :=
            Set.Ioo_subset_Ioo hr_mem.1 hm_mem.2
          obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_slope f hlt (hcont.mono hsub_icc) (hdiff.mono hsub_ioo)
          refine ⟨ξ, hsub_ioo hξ, ?_⟩
          rw [hderiv, hr, sub_zero]
        · have hsub_icc : Set.Icc vm r ⊆ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) :=
            Set.Icc_subset_Icc hm_mem.1 hr_mem.2
          have hsub_ioo : Set.Ioo vm r ⊆ Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b) :=
            Set.Ioo_subset_Ioo hm_mem.1 hr_mem.2
          obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_slope f hgt (hcont.mono hsub_icc) (hdiff.mono hsub_ioo)
          refine ⟨ξ, hsub_ioo hξ, ?_⟩
          rw [hderiv, hr, zero_sub]
          have hne : vm - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrm)
          have hne' : r - vm ≠ 0 := sub_ne_zero.mpr hrm
          field_simp [hne, hne']
          ring
      obtain ⟨ξ, hξ, hderiv⟩ := hslope
      have hξ_mem : SInterval.mem p (deriv f ξ) dfI := hdf ξ hξ
      have hξ_ne : deriv f ξ ≠ 0 := by
        rcases Bool.or_eq_true_iff.1 hsign with hp | hn
        · exact ne_of_gt (SInterval.pos_of_isPos hp hξ_mem)
        · exact ne_of_lt (SInterval.neg_of_isNeg hn hξ_mem)
      have hr_eq : r = vm - f vm / deriv f ξ := by
        rw [hderiv]
        have hne : vm - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrm)
        have hfm_ne0 : f vm ≠ 0 := by
          intro hf0
          rw [hf0, zero_div] at hderiv
          exact hξ_ne hderiv
        field_simp [hne, hfm_ne0]
        ring
      have hdiv := SInterval.mem_div hfm hξ_mem
      have hsub := SInterval.mem_sub hvm_pt hdiv
      rwa [← hr_eq] at hsub
  · simp only [hsign, Bool.false_eq_true, ↓reduceIte]
    exact mem_finite_iff.2 hr_mem

/-- Soundness of `newtonStep` using Mathlib's Mean Value Theorem (`exists_deriv_eq_slope`)
    with derivative enclosed on the closed interval `[va, vb]`. -/
theorem mem_newtonStep {p : Nat} {a b : Int} {r : ℝ} {f : ℝ → ℝ} {fm dfI : SInterval}
    (hab : a ≤ b)
    (hr_mem : r ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b))
    (hr : f r = 0)
    (hcont : ContinuousOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hfm : SInterval.mem p (f (BinaryGrid.value p ((a + b) / 2))) fm)
    (hdf : ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b), SInterval.mem p (deriv f x) dfI) :
    SInterval.mem p r (newtonStep p a b fm dfI) := by
  have hdf_ne : dfI.isEmpty = false :=
    mem_of_not_isEmpty_finite (hdf r hr_mem)
  exact mem_newtonStep_Ioo hab hr_mem hr hcont hdiff hfm
    (fun x hx => hdf x (Set.Ioo_subset_Icc_self hx)) hdf_ne

/-- Iterated Interval Newton contraction on `[a, b]` for up to `steps` iterations. -/
def newtonContract (p : Nat) (steps : Nat) (fI dfI : SInterval → SInterval) (a b : Int) :
    SInterval :=
  if b < a then SInterval.empty
  else
    match steps with
    | 0 => ⟨.finite a, .finite b⟩
    | n + 1 =>
        let m := (a + b) / 2
        let J := newtonStep p a b (fI (SInterval.point m)) (dfI ⟨.finite a, .finite b⟩)
        match J with
        | ⟨.finite a', .finite b'⟩ =>
            if b' < a' then SInterval.empty
            else if a' = a && b' = b then J
            else newtonContract p n fI dfI a' b'
        | _ => SInterval.empty

theorem newtonContract_subset {p steps : Nat} {fI dfI : SInterval → SInterval} {a b : Int} {x : ℝ}
    (hx : SInterval.mem p x (newtonContract p steps fI dfI a b)) :
    a ≤ b ∧ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) := by
  induction steps generalizing a b with
  | zero =>
      unfold newtonContract at hx
      split at hx
      · exact False.elim (SInterval.not_mem_empty p x hx)
      · have hmem := mem_finite_iff.1 hx
        have hab : a ≤ b := (BinaryGrid.value_le_value_iff p a b).1 (hmem.1.trans hmem.2)
        exact ⟨hab, hmem⟩
  | succ n ih =>
      unfold newtonContract at hx
      split at hx
      · exact False.elim (SInterval.not_mem_empty p x hx)
      · dsimp only at hx
        set J := newtonStep p a b (fI (SInterval.point ((a + b) / 2))) (dfI ⟨.finite a, .finite b⟩)
        cases hJ : J with
        | mk lo hi =>
          rw [hJ] at hx
          cases lo <;> cases hi <;> dsimp only at hx
          all_goals try exact False.elim (SInterval.not_mem_empty p x hx)
          rename_i a' b'
          split at hx
          · exact False.elim (SInterval.not_mem_empty p x hx)
          · split at hx
            · have hxJ : SInterval.mem p x J := by rw [hJ]; exact hx
              exact newtonStep_subset hxJ
            · obtain ⟨_, hx'⟩ := ih hx
              have hmemJ : SInterval.mem p x J := by
                rw [hJ]
                exact mem_finite_iff.2 hx'
              exact newtonStep_subset hmemJ

theorem mem_newtonContract {p steps : Nat} {a b : Int} {r : ℝ}
    {f : ℝ → ℝ} {fI dfI : SInterval → SInterval}
    (hab : a ≤ b)
    (hr_mem : r ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b))
    (hr : f r = 0)
    (hcont : ContinuousOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I)) :
    SInterval.mem p r (newtonContract p steps fI dfI a b) := by
  induction steps generalizing a b with
  | zero =>
      unfold newtonContract
      have hnot : ¬ (b < a) := not_lt.mpr hab
      simp only [hnot, ↓reduceIte]
      exact mem_finite_iff.2 hr_mem
  | succ n ih =>
      unfold newtonContract
      have hnot : ¬ (b < a) := not_lt.mpr hab
      simp only [hnot, ↓reduceIte]
      set m := (a + b) / 2
      have hfm : SInterval.mem p (f (BinaryGrid.value p m)) (fI (SInterval.point m)) :=
        hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p m) m).2 rfl)
      have hdf : ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
          SInterval.mem p (deriv f x) (dfI ⟨.finite a, .finite b⟩) :=
        fun x hx => hdfI _ x (mem_finite_iff.2 hx)
      have hrJ : SInterval.mem p r (newtonStep p a b (fI (SInterval.point m))
          (dfI ⟨.finite a, .finite b⟩)) :=
        mem_newtonStep hab hr_mem hr hcont hdiff hfm hdf
      obtain ⟨a', b', hJ, haa', ha'b', hb'b⟩ := newtonStep_finite_bounds_of_mem hrJ
      rw [hJ] at hrJ ⊢
      have hnot' : ¬ (b' < a') := not_lt.mpr ha'b'
      simp only [hnot', ↓reduceIte]
      split
      · exact hrJ
      · have hr_mem' : r ∈ Set.Icc (BinaryGrid.value p a') (BinaryGrid.value p b') :=
          mem_finite_iff.1 hrJ
        have hsub_icc : Set.Icc (BinaryGrid.value p a') (BinaryGrid.value p b') ⊆
            Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) :=
          Set.Icc_subset_Icc
            ((BinaryGrid.value_le_value_iff p a a').2 haa')
            ((BinaryGrid.value_le_value_iff p b' b).2 hb'b)
        have hsub_ioo : Set.Ioo (BinaryGrid.value p a') (BinaryGrid.value p b') ⊆
            Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b) :=
          Set.Ioo_subset_Ioo
            ((BinaryGrid.value_le_value_iff p a a').2 haa')
            ((BinaryGrid.value_le_value_iff p b' b).2 hb'b)
        exact ih ha'b' hr_mem' (hcont.mono hsub_icc) (hdiff.mono hsub_ioo)

/-- Unique existence of a root on `[va, vb]` when `f` is continuous on `[va, vb]`,
    differentiable on `(va, vb)` with `f' > 0` (or `f' < 0`), and `f(va), f(vb)` have
    opposite signs. -/
theorem exists_unique_root_of_sign_change_and_deriv {f : ℝ → ℝ} {va vb : ℝ}
    (hle : va ≤ vb)
    (hcont : ContinuousOn f (Set.Icc va vb))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo va vb))
    (hderiv : (∀ x ∈ Set.Ioo va vb, 0 < deriv f x) ∨ (∀ x ∈ Set.Ioo va vb, deriv f x < 0))
    (hsign : (f va ≤ 0 ∧ 0 ≤ f vb) ∨ (0 ≤ f va ∧ f vb ≤ 0)) :
    ∃! r, r ∈ Set.Icc va vb ∧ f r = 0 := by
  have hex : ∃ r ∈ Set.Icc va vb, f r = 0 := by
    rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc hle hcont ⟨ha, hb⟩
    · exact intermediate_value_Icc' hle hcont ⟨hb, ha⟩
  obtain ⟨r, hr_mem, hr0⟩ := hex
  refine ⟨r, ⟨hr_mem, hr0⟩, ?_⟩
  intro y ⟨hy_mem, hy0⟩
  by_contra hne
  have hslope : ∃ c ∈ Set.Ioo va vb, deriv f c = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsub_icc : Set.Icc y r ⊆ Set.Icc va vb := Set.Icc_subset_Icc hy_mem.1 hr_mem.2
      have hsub_ioo : Set.Ioo y r ⊆ Set.Ioo va vb := Set.Ioo_subset_Ioo hy_mem.1 hr_mem.2
      obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope f hlt (hcont.mono hsub_icc) (hdiff.mono hsub_ioo)
      refine ⟨c, hsub_ioo hc, ?_⟩
      rw [hderiv_c, hr0, hy0, sub_self, zero_div]
    · have hsub_icc : Set.Icc r y ⊆ Set.Icc va vb := Set.Icc_subset_Icc hr_mem.1 hy_mem.2
      have hsub_ioo : Set.Ioo r y ⊆ Set.Ioo va vb := Set.Ioo_subset_Ioo hr_mem.1 hy_mem.2
      obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope f hlt (hcont.mono hsub_icc) (hdiff.mono hsub_ioo)
      refine ⟨c, hsub_ioo hc, ?_⟩
      rw [hderiv_c, hy0, hr0, sub_self, zero_div]
  obtain ⟨c, hc, hc0⟩ := hslope
  rcases hderiv with hpos | hneg
  · exact (hpos c hc).ne' hc0
  · exact (hneg c hc).ne hc0

/-! ### 2. Verified `cutRoot` (Bracketed Bisection + Interval Newton) -/

/-- Hybrid Interval Newton + bisection refinement loop on a sign-changing bracket `[a, b]`.
    `inc = true` denotes `f(a) ≤ 0 ≤ f(b)`; `inc = false` denotes `f(a) ≥ 0 ≥ f(b)`. -/
def cutRootLoop (p : Nat) (steps : Nat) (fI dfI : SInterval → SInterval)
    (inc : Bool) (a b : Int) : SInterval :=
  if b < a then SInterval.empty
  else
    match steps with
    | 0 => ⟨.finite a, .finite b⟩
    | n + 1 =>
        let m := (a + b) / 2
        let J := newtonStep p a b (fI (SInterval.point m)) (dfI ⟨.finite a, .finite b⟩)
        match J with
        | ⟨.finite a', .finite b'⟩ =>
            if b' < a' then SInterval.empty
            else
              let m' := (a' + b') / 2
              let fm' := fI (SInterval.point m')
              let next :=
                if inc then
                  if isStrictNeg fm' then (m', b')
                  else if isStrictPos fm' then (a', m')
                  else (a', b')
                else
                  if isStrictPos fm' then (m', b')
                  else if isStrictNeg fm' then (a', m')
                  else (a', b')
              if next.1 == a && next.2 == b then J
              else cutRootLoop p n fI dfI inc next.1 next.2
        | _ => SInterval.empty

/-- Verified root finder on `[lo, hi]` using sign-change check followed by hybrid
    Interval Newton + bisection refinement. -/
def cutRootOn (p steps : Nat) (fI dfI : SInterval → SInterval) (lo hi : Int) : SInterval :=
  if hi < lo then SInterval.empty
  else
    let flo := fI (SInterval.point lo)
    let fhi := fI (SInterval.point hi)
    if isStrictNeg flo && isStrictPos fhi then
      cutRootLoop p steps fI dfI true lo hi
    else if isStrictPos flo && isStrictNeg fhi then
      cutRootLoop p steps fI dfI false lo hi
    else
      ⟨.finite lo, .finite hi⟩

/-- Verified root finder on the default unit interval `[0, 1]`. -/
def cutRoot (p steps : Nat) (fI dfI : SInterval → SInterval) : SInterval :=
  cutRootOn p steps fI dfI 0 (BinaryGrid.scale p)

private theorem cutRootLoop_subset {p steps : Nat} {fI dfI : SInterval → SInterval}
    {inc : Bool} {a b : Int} {x : ℝ}
    (hx : SInterval.mem p x (cutRootLoop p steps fI dfI inc a b)) :
    a ≤ b ∧ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) := by
  induction steps generalizing a b with
  | zero =>
      unfold cutRootLoop at hx
      split at hx
      · exact False.elim (SInterval.not_mem_empty p x hx)
      · have hmem := mem_finite_iff.1 hx
        have hab : a ≤ b := (BinaryGrid.value_le_value_iff p a b).1 (hmem.1.trans hmem.2)
        exact ⟨hab, hmem⟩
  | succ n ih =>
      unfold cutRootLoop at hx
      split at hx
      · exact False.elim (SInterval.not_mem_empty p x hx)
      · rename_i hba
        have hab : a ≤ b := not_lt.mp hba
        dsimp only at hx
        set J := newtonStep p a b (fI (SInterval.point ((a + b) / 2))) (dfI ⟨.finite a, .finite b⟩)
        cases hJ : J with
        | mk lo hi =>
          rw [hJ] at hx
          cases lo <;> cases hi <;> dsimp only at hx
          all_goals try exact False.elim (SInterval.not_mem_empty p x hx)
          rename_i a' b'
          split at hx
          · exact False.elim (SInterval.not_mem_empty p x hx)
          · rename_i hb'a'
            have ha'b' : a' ≤ b' := not_lt.mp hb'a'
            have hx_box : ∀ y, SInterval.mem p y ⟨.finite a', .finite b'⟩ →
                SInterval.mem p y ⟨.finite a, .finite b⟩ := fun y hy => by
              have hmemJ : SInterval.mem p y J := by rw [hJ]; exact hy
              exact mem_finite_iff.2 (newtonStep_subset hmemJ).2
            set m' := (a' + b') / 2
            set fm' := fI (SInterval.point m')
            set next := if inc then
                if isStrictNeg fm' then (m', b')
                else if isStrictPos fm' then (a', m')
                else (a', b')
              else
                if isStrictPos fm' then (m', b')
                else if isStrictNeg fm' then (a', m')
                else (a', b')
            change SInterval.mem p x (if (next.1 == a && next.2 == b) = true then
                ⟨.finite a', .finite b'⟩ else cutRootLoop p n fI dfI inc next.1 next.2) at hx
            by_cases hfix : (next.1 == a && next.2 == b) = true
            · simp only [hfix, ↓reduceIte] at hx
              exact ⟨hab, mem_finite_iff.1 (hx_box x hx)⟩
            · simp only [hfix, Bool.false_eq_true, ↓reduceIte] at hx
              obtain ⟨_, hx_next⟩ := ih hx
              have hm' : a' ≤ m' ∧ m' ≤ b' := midpoint_between ha'b'
              have hbranch : (next.1 = m' ∧ next.2 = b') ∨ (next.1 = a' ∧ next.2 = m') ∨
                  (next.1 = a' ∧ next.2 = b') := by
                cases inc
                · dsimp [next]
                  by_cases h1 : isStrictPos fm' = true
                  · simp [h1]
                  · by_cases h2 : isStrictNeg fm' = true <;> simp [h1, h2]
                · dsimp [next]
                  by_cases h1 : isStrictNeg fm' = true
                  · simp [h1]
                  · by_cases h2 : isStrictPos fm' = true <;> simp [h1, h2]
              have hx' : x ∈ Set.Icc (BinaryGrid.value p a') (BinaryGrid.value p b') := by
                rcases hbranch with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1, h2] at hx_next
                  exact ⟨((BinaryGrid.value_le_value_iff p a' m').2 hm'.1).trans hx_next.1, hx_next.2⟩
                · rw [h1, h2] at hx_next
                  exact ⟨hx_next.1, hx_next.2.trans ((BinaryGrid.value_le_value_iff p m' b').2 hm'.2)⟩
                · rwa [h1, h2] at hx_next
              exact ⟨hab, mem_finite_iff.1 (hx_box x (mem_finite_iff.2 hx'))⟩

theorem cutRootOn_subset {p steps : Nat} {fI dfI : SInterval → SInterval} {lo hi : Int} {x : ℝ}
    (hx : SInterval.mem p x (cutRootOn p steps fI dfI lo hi)) :
    lo ≤ hi ∧ x ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi) := by
  unfold cutRootOn at hx
  dsimp only at hx
  split at hx
  · exact False.elim (SInterval.not_mem_empty p x hx)
  · split at hx
    · exact cutRootLoop_subset hx
    · split at hx
      · exact cutRootLoop_subset hx
      · have hmem := mem_finite_iff.1 hx
        have hle : lo ≤ hi := (BinaryGrid.value_le_value_iff p lo hi).1 (hmem.1.trans hmem.2)
        exact ⟨hle, hmem⟩

private theorem cutRootLoop_finite_bounds_of_sign {p steps : Nat} {a b : Int}
    {f : ℝ → ℝ} {fI dfI : SInterval → SInterval} {inc : Bool}
    (hab : a ≤ b)
    (hsign : if inc then f (BinaryGrid.value p a) ≤ 0 ∧ 0 ≤ f (BinaryGrid.value p b)
      else 0 ≤ f (BinaryGrid.value p a) ∧ f (BinaryGrid.value p b) ≤ 0)
    (hcont : ContinuousOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I)) :
    ∃ a' b' : Int, cutRootLoop p steps fI dfI inc a b = ⟨.finite a', .finite b'⟩ ∧
      a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧
      (if inc then f (BinaryGrid.value p a') ≤ 0 ∧ 0 ≤ f (BinaryGrid.value p b')
        else 0 ≤ f (BinaryGrid.value p a') ∧ f (BinaryGrid.value p b') ≤ 0) := by
  induction steps generalizing a b with
  | zero =>
      unfold cutRootLoop
      have hnot : ¬ (b < a) := not_lt.mpr hab
      simp only [hnot, ↓reduceIte]
      exact ⟨a, b, rfl, le_rfl, hab, le_rfl, hsign⟩
  | succ n ih =>
      unfold cutRootLoop
      have hnot : ¬ (b < a) := not_lt.mpr hab
      simp only [hnot, ↓reduceIte]
      set va := BinaryGrid.value p a
      set vb := BinaryGrid.value p b
      have hleR : va ≤ vb := (BinaryGrid.value_le_value_iff p a b).2 hab
      have hex_root : ∃ r ∈ Set.Icc va vb, f r = 0 := by
        cases inc
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsign
          exact intermediate_value_Icc' hleR hcont ⟨hsign.2, hsign.1⟩
        · simp only [↓reduceIte] at hsign
          exact intermediate_value_Icc hleR hcont hsign
      obtain ⟨r, hr_mem, hr0⟩ := hex_root
      set m := (a + b) / 2
      have hfm : SInterval.mem p (f (BinaryGrid.value p m)) (fI (SInterval.point m)) :=
        hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p m) m).2 rfl)
      have hdf : ∀ x ∈ Set.Icc va vb, SInterval.mem p (deriv f x) (dfI ⟨.finite a, .finite b⟩) :=
        fun x hx => hdfI _ x (mem_finite_iff.2 hx)
      have hrJ : SInterval.mem p r (newtonStep p a b (fI (SInterval.point m))
          (dfI ⟨.finite a, .finite b⟩)) :=
        mem_newtonStep hab hr_mem hr0 hcont hdiff hfm hdf
      obtain ⟨a', b', hJ, haa', ha'b', hb'b⟩ := newtonStep_finite_bounds_of_mem hrJ
      rw [hJ] at hrJ ⊢
      have hnot' : ¬ (b' < a') := not_lt.mpr ha'b'
      simp only [hnot', ↓reduceIte]
      set va' := BinaryGrid.value p a'
      set vb' := BinaryGrid.value p b'
      have hsub_icc : Set.Icc va' vb' ⊆ Set.Icc va vb :=
        Set.Icc_subset_Icc
          ((BinaryGrid.value_le_value_iff p a a').2 haa')
          ((BinaryGrid.value_le_value_iff p b' b).2 hb'b)
      have hsign' : if inc then f va' ≤ 0 ∧ 0 ≤ f vb' else 0 ≤ f va' ∧ f vb' ≤ 0 := by
        have hdf_box := hdfI _ (BinaryGrid.value p m) (mem_finite_iff.2
          ⟨(BinaryGrid.value_le_value_iff p a m).2 (midpoint_between hab).1,
           (BinaryGrid.value_le_value_iff p m b).2 (midpoint_between hab).2⟩)
        have hbox_ne : ({ lo := EBound.finite a, hi := EBound.finite b } : SInterval).isEmpty = false := by
          simp [SInterval.isEmpty, EBound.blt, hab]
        have hfm_ne : (fI (SInterval.point m)).isEmpty = false := mem_of_not_isEmpty_finite hfm
        have hdf_ne : (dfI ⟨.finite a, .finite b⟩).isEmpty = false := mem_of_not_isEmpty_finite hdf_box
        have hne_cond : (({ lo := EBound.finite a, hi := EBound.finite b } : SInterval).isEmpty ||
            (fI (SInterval.point m)).isEmpty ||
            (dfI ⟨.finite a, .finite b⟩).isEmpty) = false := by
          rw [hbox_ne, hfm_ne, hdf_ne]; rfl
        by_cases hdsign : ((dfI ⟨.finite a, .finite b⟩).isPos ||
            (dfI ⟨.finite a, .finite b⟩).isNeg) = true
        · have hrm' : r ∈ Set.Icc va' vb' := mem_finite_iff.1 hrJ
          rcases Bool.or_eq_true_iff.1 hdsign with hpos | hneg
          · have hmono : StrictMonoOn f (Set.Icc va vb) := by
              refine strictMonoOn_of_deriv_pos (convex_Icc va vb) hcont ?_
              intro x hx
              rw [interior_Icc] at hx
              exact SInterval.pos_of_isPos hpos (hdf x (Set.Ioo_subset_Icc_self hx))
            have ha'r : f va' ≤ 0 := by
              rw [← hr0]
              exact hmono.monotoneOn (hsub_icc (Set.left_mem_Icc.2
                ((BinaryGrid.value_le_value_iff p a' b').2 ha'b'))) (hsub_icc hrm') hrm'.1
            have hrb' : 0 ≤ f vb' := by
              rw [← hr0]
              exact hmono.monotoneOn (hsub_icc hrm') (hsub_icc (Set.right_mem_Icc.2
                ((BinaryGrid.value_le_value_iff p a' b').2 ha'b'))) hrm'.2
            cases inc
            · simp only [Bool.false_eq_true, ↓reduceIte] at hsign ⊢
              have heq_va_vb : va = vb := by
                by_contra hne
                have hvlt : va < vb := lt_of_le_of_ne hleR hne
                have := hmono (Set.left_mem_Icc.2 hleR) (Set.right_mem_Icc.2 hleR) hvlt
                linarith
              have hba : b ≤ a := (BinaryGrid.value_le_value_iff p b a).1 heq_va_vb.ge
              have heq_ab : a = b := le_antisymm hab hba
              have ha'eq : a' = a := by omega
              have hb'eq : b' = b := by omega
              dsimp only [va', vb', va, vb] at hsign ⊢
              rw [ha'eq, hb'eq]
              exact hsign
            · simp only [↓reduceIte]
              exact ⟨ha'r, hrb'⟩
          · have hanti : StrictAntiOn f (Set.Icc va vb) := by
              refine strictAntiOn_of_deriv_neg (convex_Icc va vb) hcont ?_
              intro x hx
              rw [interior_Icc] at hx
              exact SInterval.neg_of_isNeg hneg (hdf x (Set.Ioo_subset_Icc_self hx))
            have ha'r : 0 ≤ f va' := by
              rw [← hr0]
              exact hanti.antitoneOn (hsub_icc (Set.left_mem_Icc.2
                ((BinaryGrid.value_le_value_iff p a' b').2 ha'b'))) (hsub_icc hrm') hrm'.1
            have hrb' : f vb' ≤ 0 := by
              rw [← hr0]
              exact hanti.antitoneOn (hsub_icc hrm') (hsub_icc (Set.right_mem_Icc.2
                ((BinaryGrid.value_le_value_iff p a' b').2 ha'b'))) hrm'.2
            cases inc
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨ha'r, hrb'⟩
            · simp only [↓reduceIte] at hsign ⊢
              have heq_va_vb : va = vb := by
                by_contra hne
                have hvlt : va < vb := lt_of_le_of_ne hleR hne
                have := hanti (Set.left_mem_Icc.2 hleR) (Set.right_mem_Icc.2 hleR) hvlt
                linarith
              have hba : b ≤ a := (BinaryGrid.value_le_value_iff p b a).1 heq_va_vb.ge
              have heq_ab : a = b := le_antisymm hab hba
              have ha'eq : a' = a := by omega
              have hb'eq : b' = b := by omega
              dsimp only [va', vb', va, vb] at hsign ⊢
              rw [ha'eq, hb'eq]
              exact hsign
        · have hJ_box : newtonStep p a b (fI (SInterval.point m)) (dfI ⟨.finite a, .finite b⟩) =
              ⟨.finite a, .finite b⟩ := by
            unfold newtonStep
            simp only [hne_cond, Bool.false_eq_true, ↓reduceIte, hdsign]
          rw [hJ] at hJ_box
          injection hJ_box with ha'eq' hb'eq'
          injection ha'eq' with ha'eq
          injection hb'eq' with hb'eq
          dsimp only [va', vb', va, vb] at hsign ⊢
          rw [ha'eq, hb'eq]
          exact hsign
      set m' := (a' + b') / 2
      have hm'_int : a' ≤ m' ∧ m' ≤ b' := midpoint_between ha'b'
      set fm' := fI (SInterval.point m')
      have hfm' : SInterval.mem p (f (BinaryGrid.value p m')) fm' :=
        hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p m') m').2 rfl)
      set next := if inc then
          if isStrictNeg fm' then (m', b')
          else if isStrictPos fm' then (a', m')
          else (a', b')
        else
          if isStrictPos fm' then (m', b')
          else if isStrictNeg fm' then (a', m')
          else (a', b')
      have hnext_bounds : a' ≤ next.1 ∧ next.1 ≤ next.2 ∧ next.2 ≤ b' := by
        cases inc <;> dsimp [next] <;> split_ifs <;> omega
      have hsign_next : if inc then f (BinaryGrid.value p next.1) ≤ 0 ∧ 0 ≤ f (BinaryGrid.value p next.2)
          else 0 ≤ f (BinaryGrid.value p next.1) ∧ f (BinaryGrid.value p next.2) ≤ 0 := by
        cases inc
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsign' ⊢
          dsimp only [va', vb'] at hsign'
          dsimp [next]
          split_ifs with h1 h2
          · exact ⟨(pos_of_isStrictPos h1 hfm').le, hsign'.2⟩
          · exact ⟨hsign'.1, (neg_of_isStrictNeg h2 hfm').le⟩
          · exact hsign'
        · simp only [↓reduceIte] at hsign' ⊢
          dsimp only [va', vb'] at hsign'
          dsimp [next]
          split_ifs with h1 h2
          · exact ⟨(neg_of_isStrictNeg h1 hfm').le, hsign'.2⟩
          · exact ⟨hsign'.1, (pos_of_isStrictPos h2 hfm').le⟩
          · exact hsign'
      split
      · exact ⟨a', b', rfl, haa', ha'b', hb'b, hsign'⟩
      · have hsub_next_icc : Set.Icc (BinaryGrid.value p next.1) (BinaryGrid.value p next.2) ⊆
            Set.Icc va vb :=
          Set.Icc_subset_Icc
            ((BinaryGrid.value_le_value_iff p a next.1).2 (haa'.trans hnext_bounds.1))
            ((BinaryGrid.value_le_value_iff p next.2 b).2 (hnext_bounds.2.2.trans hb'b))
        have hsub_next_ioo : Set.Ioo (BinaryGrid.value p next.1) (BinaryGrid.value p next.2) ⊆
            Set.Ioo va vb :=
          Set.Ioo_subset_Ioo
            ((BinaryGrid.value_le_value_iff p a next.1).2 (haa'.trans hnext_bounds.1))
            ((BinaryGrid.value_le_value_iff p next.2 b).2 (hnext_bounds.2.2.trans hb'b))
        obtain ⟨a₂, b₂, hres, ha2, ha2b2, hb2, hsign2⟩ :=
          ih hnext_bounds.2.1 hsign_next (hcont.mono hsub_next_icc) (hdiff.mono hsub_next_ioo)
        exact ⟨a₂, b₂, hres, haa'.trans (hnext_bounds.1.trans ha2), ha2b2,
          hb2.trans (hnext_bounds.2.2.trans hb'b), hsign2⟩

theorem exists_mem_cutRootOn {p steps : Nat} {lo hi : Int}
    {f : ℝ → ℝ} {fI dfI : SInterval → SInterval}
    (hle : lo ≤ hi)
    (hcont : ContinuousOn f (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (BinaryGrid.value p lo) (BinaryGrid.value p hi)))
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I))
    (hsign : (f (BinaryGrid.value p lo) ≤ 0 ∧ 0 ≤ f (BinaryGrid.value p hi)) ∨
             (0 ≤ f (BinaryGrid.value p lo) ∧ f (BinaryGrid.value p hi) ≤ 0)) :
    ∃ r ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi),
      SInterval.mem p r (cutRootOn p steps fI dfI lo hi) ∧ f r = 0 := by
  unfold cutRootOn
  have hnot : ¬ (hi < lo) := not_lt.mpr hle
  simp only [hnot, ↓reduceIte]
  set flo := fI (SInterval.point lo)
  set fhi := fI (SInterval.point hi)
  have hflo : SInterval.mem p (f (BinaryGrid.value p lo)) flo :=
    hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p lo) lo).2 rfl)
  have hfhi : SInterval.mem p (f (BinaryGrid.value p hi)) fhi :=
    hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p hi) hi).2 rfl)
  by_cases h1 : (isStrictNeg flo && isStrictPos fhi) = true
  · simp only [h1, ↓reduceIte]
    rcases Bool.and_eq_true_iff.1 h1 with ⟨hn, hp⟩
    have hsign_t : f (BinaryGrid.value p lo) ≤ 0 ∧ 0 ≤ f (BinaryGrid.value p hi) :=
      ⟨(neg_of_isStrictNeg hn hflo).le, (pos_of_isStrictPos hp hfhi).le⟩
    obtain ⟨a', b', hres, ha, hab', hb, hsign'⟩ :=
      cutRootLoop_finite_bounds_of_sign (inc := true) hle hsign_t hcont hdiff hfI hdfI
    have hsub : Set.Icc (BinaryGrid.value p a') (BinaryGrid.value p b') ⊆
        Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi) :=
      Set.Icc_subset_Icc
        ((BinaryGrid.value_le_value_iff p lo a').2 ha)
        ((BinaryGrid.value_le_value_iff p b' hi).2 hb)
    have hle' : BinaryGrid.value p a' ≤ BinaryGrid.value p b' :=
      (BinaryGrid.value_le_value_iff p a' b').2 hab'
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hle' (hcont.mono hsub) hsign'
    refine ⟨r, hsub hr_mem, ?_, hr0⟩
    rw [hres]
    exact mem_finite_iff.2 hr_mem
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (isStrictPos flo && isStrictNeg fhi) = true
    · simp only [h2, ↓reduceIte]
      rcases Bool.and_eq_true_iff.1 h2 with ⟨hp, hn⟩
      have hsign_f : 0 ≤ f (BinaryGrid.value p lo) ∧ f (BinaryGrid.value p hi) ≤ 0 :=
        ⟨(pos_of_isStrictPos hp hflo).le, (neg_of_isStrictNeg hn hfhi).le⟩
      obtain ⟨a', b', hres, ha, hab', hb, hsign'⟩ :=
        cutRootLoop_finite_bounds_of_sign (inc := false) hle hsign_f hcont hdiff hfI hdfI
      have hsub : Set.Icc (BinaryGrid.value p a') (BinaryGrid.value p b') ⊆
          Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi) :=
        Set.Icc_subset_Icc
          ((BinaryGrid.value_le_value_iff p lo a').2 ha)
          ((BinaryGrid.value_le_value_iff p b' hi).2 hb)
      have hle' : BinaryGrid.value p a' ≤ BinaryGrid.value p b' :=
        (BinaryGrid.value_le_value_iff p a' b').2 hab'
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc' hle' (hcont.mono hsub) ⟨hsign'.2, hsign'.1⟩
      refine ⟨r, hsub hr_mem, ?_, hr0⟩
      rw [hres]
      exact mem_finite_iff.2 hr_mem
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hleR : BinaryGrid.value p lo ≤ BinaryGrid.value p hi :=
        (BinaryGrid.value_le_value_iff p lo hi).2 hle
      have hex : ∃ r ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi), f r = 0 := by
        rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact intermediate_value_Icc hleR hcont ⟨ha, hb⟩
        · exact intermediate_value_Icc' hleR hcont ⟨hb, ha⟩
      obtain ⟨r, hr_mem, hr0⟩ := hex
      exact ⟨r, hr_mem, mem_finite_iff.2 hr_mem, hr0⟩

private theorem mem_cutRootLoop_of_monotone {p steps : Nat} {a b : Int} {r : ℝ}
    {f : ℝ → ℝ} {fI dfI : SInterval → SInterval} {inc : Bool}
    (hab : a ≤ b)
    (hr_mem : r ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b))
    (hr : f r = 0)
    (hcont : ContinuousOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I))
    (hmono : if inc then MonotoneOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b))
      else AntitoneOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b))) :
    SInterval.mem p r (cutRootLoop p steps fI dfI inc a b) := by
  induction steps generalizing a b with
  | zero =>
      unfold cutRootLoop
      have hnot : ¬ (b < a) := not_lt.mpr hab
      simp only [hnot, ↓reduceIte]
      exact mem_finite_iff.2 hr_mem
  | succ n ih =>
      unfold cutRootLoop
      have hnot : ¬ (b < a) := not_lt.mpr hab
      simp only [hnot, ↓reduceIte]
      set m := (a + b) / 2
      have hfm : SInterval.mem p (f (BinaryGrid.value p m)) (fI (SInterval.point m)) :=
        hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p m) m).2 rfl)
      have hdf : ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
          SInterval.mem p (deriv f x) (dfI ⟨.finite a, .finite b⟩) :=
        fun x hx => hdfI _ x (mem_finite_iff.2 hx)
      have hrJ : SInterval.mem p r (newtonStep p a b (fI (SInterval.point m))
          (dfI ⟨.finite a, .finite b⟩)) :=
        mem_newtonStep hab hr_mem hr hcont hdiff hfm hdf
      obtain ⟨a', b', hJ, haa', ha'b', hb'b⟩ := newtonStep_finite_bounds_of_mem hrJ
      rw [hJ] at hrJ ⊢
      have hnot' : ¬ (b' < a') := not_lt.mpr ha'b'
      simp only [hnot', ↓reduceIte]
      have hr_mem' : r ∈ Set.Icc (BinaryGrid.value p a') (BinaryGrid.value p b') :=
        mem_finite_iff.1 hrJ
      have hsub_icc' : Set.Icc (BinaryGrid.value p a') (BinaryGrid.value p b') ⊆
          Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) :=
        Set.Icc_subset_Icc
          ((BinaryGrid.value_le_value_iff p a a').2 haa')
          ((BinaryGrid.value_le_value_iff p b' b).2 hb'b)
      set m' := (a' + b') / 2
      have hm'_int : a' ≤ m' ∧ m' ≤ b' := midpoint_between ha'b'
      have hm'_mem' : BinaryGrid.value p m' ∈ Set.Icc (BinaryGrid.value p a') (BinaryGrid.value p b') :=
        ⟨(BinaryGrid.value_le_value_iff p a' m').2 hm'_int.1,
         (BinaryGrid.value_le_value_iff p m' b').2 hm'_int.2⟩
      set fm' := fI (SInterval.point m')
      have hfm' : SInterval.mem p (f (BinaryGrid.value p m')) fm' :=
        hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p m') m').2 rfl)
      set next := if inc then
          if isStrictNeg fm' then (m', b')
          else if isStrictPos fm' then (a', m')
          else (a', b')
        else
          if isStrictPos fm' then (m', b')
          else if isStrictNeg fm' then (a', m')
          else (a', b')
      have hnext_bounds : a' ≤ next.1 ∧ next.1 ≤ next.2 ∧ next.2 ≤ b' := by
        cases inc <;> dsimp [next] <;> split_ifs <;> omega
      have hr_next : r ∈ Set.Icc (BinaryGrid.value p next.1) (BinaryGrid.value p next.2) := by
        cases inc
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmono
          dsimp [next]
          split_ifs with h1 h2
          · have hlt : f r < f (BinaryGrid.value p m') := by
              rw [hr]; exact pos_of_isStrictPos h1 hfm'
            have hmr : BinaryGrid.value p m' ≤ r := by
              by_contra hnot_le
              have hr_lt : r ≤ BinaryGrid.value p m' := (not_le.mp hnot_le).le
              have := hmono (hsub_icc' hr_mem') (hsub_icc' hm'_mem') hr_lt
              linarith
            exact ⟨hmr, hr_mem'.2⟩
          · have hlt : f (BinaryGrid.value p m') < f r := by
              rw [hr]; exact neg_of_isStrictNeg h2 hfm'
            have hrm : r ≤ BinaryGrid.value p m' := by
              by_contra hnot_le
              have hm_lt : BinaryGrid.value p m' ≤ r := (not_le.mp hnot_le).le
              have := hmono (hsub_icc' hm'_mem') (hsub_icc' hr_mem') hm_lt
              linarith
            exact ⟨hr_mem'.1, hrm⟩
          · exact hr_mem'
        · simp only [↓reduceIte] at hmono
          dsimp [next]
          split_ifs with h1 h2
          · have hlt : f (BinaryGrid.value p m') < f r := by
              rw [hr]; exact neg_of_isStrictNeg h1 hfm'
            have hmr : BinaryGrid.value p m' ≤ r := by
              by_contra hnot_le
              have hr_lt : r ≤ BinaryGrid.value p m' := (not_le.mp hnot_le).le
              have := hmono (hsub_icc' hr_mem') (hsub_icc' hm'_mem') hr_lt
              linarith
            exact ⟨hmr, hr_mem'.2⟩
          · have hlt : f r < f (BinaryGrid.value p m') := by
              rw [hr]; exact pos_of_isStrictPos h2 hfm'
            have hrm : r ≤ BinaryGrid.value p m' := by
              by_contra hnot_le
              have hm_lt : BinaryGrid.value p m' ≤ r := (not_le.mp hnot_le).le
              have := hmono (hsub_icc' hm'_mem') (hsub_icc' hr_mem') hm_lt
              linarith
            exact ⟨hr_mem'.1, hrm⟩
          · exact hr_mem'
      split
      · exact hrJ
      · have hsub_next_icc : Set.Icc (BinaryGrid.value p next.1) (BinaryGrid.value p next.2) ⊆
            Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) :=
          Set.Icc_subset_Icc
            ((BinaryGrid.value_le_value_iff p a next.1).2 (haa'.trans hnext_bounds.1))
            ((BinaryGrid.value_le_value_iff p next.2 b).2 (hnext_bounds.2.2.trans hb'b))
        have hsub_next_ioo : Set.Ioo (BinaryGrid.value p next.1) (BinaryGrid.value p next.2) ⊆
            Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b) :=
          Set.Ioo_subset_Ioo
            ((BinaryGrid.value_le_value_iff p a next.1).2 (haa'.trans hnext_bounds.1))
            ((BinaryGrid.value_le_value_iff p next.2 b).2 (hnext_bounds.2.2.trans hb'b))
        have hmono' : if inc then MonotoneOn f (Set.Icc (BinaryGrid.value p next.1) (BinaryGrid.value p next.2))
            else AntitoneOn f (Set.Icc (BinaryGrid.value p next.1) (BinaryGrid.value p next.2)) := by
          cases inc
          · simp only [Bool.false_eq_true, ↓reduceIte] at hmono ⊢
            exact hmono.mono hsub_next_icc
          · simp only [↓reduceIte] at hmono ⊢
            exact hmono.mono hsub_next_icc
        exact ih hnext_bounds.2.1 hr_next (hcont.mono hsub_next_icc) (hdiff.mono hsub_next_ioo) hmono'

theorem mem_cutRootOn_of_monotone {p steps : Nat} {lo hi : Int} {r : ℝ}
    {f : ℝ → ℝ} {fI dfI : SInterval → SInterval}
    (hle : lo ≤ hi)
    (hr_mem : r ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi))
    (hr : f r = 0)
    (hcont : ContinuousOn f (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (BinaryGrid.value p lo) (BinaryGrid.value p hi)))
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I))
    (hmono : MonotoneOn f (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)) ∨
             AntitoneOn f (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi))) :
    SInterval.mem p r (cutRootOn p steps fI dfI lo hi) := by
  unfold cutRootOn
  have hnot : ¬ (hi < lo) := not_lt.mpr hle
  simp only [hnot, ↓reduceIte]
  set flo := fI (SInterval.point lo)
  set fhi := fI (SInterval.point hi)
  have hflo : SInterval.mem p (f (BinaryGrid.value p lo)) flo :=
    hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p lo) lo).2 rfl)
  have hfhi : SInterval.mem p (f (BinaryGrid.value p hi)) fhi :=
    hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p hi) hi).2 rfl)
  have hleR : BinaryGrid.value p lo ≤ BinaryGrid.value p hi :=
    (BinaryGrid.value_le_value_iff p lo hi).2 hle
  by_cases h1 : (isStrictNeg flo && isStrictPos fhi) = true
  · simp only [h1, ↓reduceIte]
    rcases Bool.and_eq_true_iff.1 h1 with ⟨hn, hp⟩
    have hlt_lo : f (BinaryGrid.value p lo) < 0 := neg_of_isStrictNeg hn hflo
    have hlt_hi : 0 < f (BinaryGrid.value p hi) := pos_of_isStrictPos hp hfhi
    have hmono_inc : MonotoneOn f (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)) := by
      rcases hmono with hm | ha
      · exact hm
      · exfalso
        have := ha (Set.left_mem_Icc.2 hleR) (Set.right_mem_Icc.2 hleR) hleR
        linarith
    exact mem_cutRootLoop_of_monotone (inc := true) hle hr_mem hr hcont hdiff hfI hdfI hmono_inc
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (isStrictPos flo && isStrictNeg fhi) = true
    · simp only [h2, ↓reduceIte]
      rcases Bool.and_eq_true_iff.1 h2 with ⟨hp, hn⟩
      have hlt_lo : 0 < f (BinaryGrid.value p lo) := pos_of_isStrictPos hp hflo
      have hlt_hi : f (BinaryGrid.value p hi) < 0 := neg_of_isStrictNeg hn hfhi
      have hmono_dec : AntitoneOn f (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)) := by
        rcases hmono with hm | ha
        · exfalso
          have := hm (Set.left_mem_Icc.2 hleR) (Set.right_mem_Icc.2 hleR) hleR
          linarith
        · exact ha
      exact mem_cutRootLoop_of_monotone (inc := false) hle hr_mem hr hcont hdiff hfI hdfI hmono_dec
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact mem_finite_iff.2 hr_mem

/-- Combined `cutRootOn` soundness: encloses every root in a monotone bracket AND
    guarantees root existence inside the returned interval via IVT. -/
theorem mem_cutRootOn {p steps : Nat} {lo hi : Int}
    {f : ℝ → ℝ} {fI dfI : SInterval → SInterval}
    (hle : lo ≤ hi)
    (hcont : ContinuousOn f (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (BinaryGrid.value p lo) (BinaryGrid.value p hi)))
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I))
    (hmono : MonotoneOn f (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)) ∨
             AntitoneOn f (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)))
    (hsign : (f (BinaryGrid.value p lo) ≤ 0 ∧ 0 ≤ f (BinaryGrid.value p hi)) ∨
             (0 ≤ f (BinaryGrid.value p lo) ∧ f (BinaryGrid.value p hi) ≤ 0)) :
    (∀ r ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi),
      f r = 0 → SInterval.mem p r (cutRootOn p steps fI dfI lo hi)) ∧
    (∃ r ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi),
      SInterval.mem p r (cutRootOn p steps fI dfI lo hi) ∧ f r = 0) :=
  ⟨fun _ hr_mem hr => mem_cutRootOn_of_monotone hle hr_mem hr hcont hdiff hfI hdfI hmono,
   exists_mem_cutRootOn hle hcont hdiff hfI hdfI hsign⟩

theorem exists_mem_cutRoot {p steps : Nat}
    {f : ℝ → ℝ} {fI dfI : SInterval → SInterval}
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo 0 1))
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I))
    (hsign : (f 0 ≤ 0 ∧ 0 ≤ f 1) ∨ (0 ≤ f 0 ∧ f 1 ≤ 0)) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, SInterval.mem p r (cutRoot p steps fI dfI) ∧ f r = 0 := by
  have h01 : BinaryGrid.value p 0 = 0 ∧ BinaryGrid.value p (BinaryGrid.scale p) = 1 :=
    ⟨BinaryGrid.value_zero p, BinaryGrid.value_scale p⟩
  simpa [cutRoot, h01.1, h01.2] using
    exists_mem_cutRootOn (BinaryGrid.scale_pos p).le
      (by simpa [h01.1, h01.2] using hcont)
      (by simpa [h01.1, h01.2] using hdiff)
      hfI hdfI (by simpa [h01.1, h01.2] using hsign)

theorem mem_cutRoot_of_monotone {p steps : Nat} {r : ℝ}
    {f : ℝ → ℝ} {fI dfI : SInterval → SInterval}
    (hr_mem : r ∈ Set.Icc (0 : ℝ) 1)
    (hr : f r = 0)
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo 0 1))
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I))
    (hmono : MonotoneOn f (Set.Icc 0 1) ∨ AntitoneOn f (Set.Icc 0 1)) :
    SInterval.mem p r (cutRoot p steps fI dfI) := by
  have h01 : BinaryGrid.value p 0 = 0 ∧ BinaryGrid.value p (BinaryGrid.scale p) = 1 :=
    ⟨BinaryGrid.value_zero p, BinaryGrid.value_scale p⟩
  exact mem_cutRootOn_of_monotone (BinaryGrid.scale_pos p).le
    (by simpa [h01.1, h01.2] using hr_mem) hr
    (by simpa [h01.1, h01.2] using hcont)
    (by simpa [h01.1, h01.2] using hdiff)
    hfI hdfI (by simpa [h01.1, h01.2] using hmono)

/-- Combined `cutRoot` soundness on `[0, 1]`: encloses every root in a monotone bracket
    AND proves root existence via IVT (`intermediate_value_Icc` / `intermediate_value_Icc'`). -/
theorem mem_cutRoot {p steps : Nat}
    {f : ℝ → ℝ} {fI dfI : SInterval → SInterval}
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo 0 1))
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I))
    (hmono : MonotoneOn f (Set.Icc 0 1) ∨ AntitoneOn f (Set.Icc 0 1))
    (hsign : (f 0 ≤ 0 ∧ 0 ≤ f 1) ∨ (0 ≤ f 0 ∧ f 1 ≤ 0)) :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, f r = 0 → SInterval.mem p r (cutRoot p steps fI dfI)) ∧
    (∃ r ∈ Set.Icc (0 : ℝ) 1, SInterval.mem p r (cutRoot p steps fI dfI) ∧ f r = 0) :=
  ⟨fun _ hr_mem hr => mem_cutRoot_of_monotone hr_mem hr hcont hdiff hfI hdfI hmono,
   exists_mem_cutRoot hcont hdiff hfI hdfI hsign⟩

/-! ### 3. Verified `firstRoot` (Leftmost Root on `[0, 1]` for Raytracing) -/

/-- Outcome of `firstRoot` on `[0, 1]`. -/
inductive FirstRootStatus where
  /-- Entire `[0, 1]` is certified strictly positive (`∀ x ∈ [0, 1], 0 < f x`). -/
  | positive
  /-- Certified positive prefix `[0, posEnd]` (`0 < f`) and bracket enclosing the leftmost root `r*`. -/
  | found
  /-- Value at `0` is certified `≤ 0`, so leftmost root is `0`. -/
  | nonposAtZero
  /-- Scan depth or precision exhausted; `bracket` still encloses `r*` if a root exists. -/
  | inconclusive
  deriving DecidableEq, Repr

/-- Certified output of `firstRoot`. -/
structure FirstRootResult where
  status : FirstRootStatus
  posEnd : Int
  bracket : SInterval
  deriving DecidableEq, Repr

/-- Internal outcome of the left-to-right scanner `scanFirstRoot`. -/
inductive ScanOutcome where
  | allPos
  | found (posEnd lo hi : Int)
  | inconclusive (posEnd lo hi : Int)

/-- Refine a certified negative-derivative bracket `[a, b]` inside `scanFirstRoot`. -/
def refineNegBracket (p refineSteps : Nat) (fI dfI : SInterval → SInterval) (a b : Int) :
    ScanOutcome :=
  let J := cutRootLoop p refineSteps fI dfI false a b
  match J with
  | ⟨.finite a', .finite b'⟩ =>
      if a ≤ a' && a' ≤ b' && b' ≤ b then
        let posEnd := if isStrictPos (fI (SInterval.point a')) then a' else a
        .found posEnd a' b'
      else
        .found a a b
  | _ => .found a a b

/-- Left-to-right certified scanner over `[a, b]` on grid `p`. -/
def scanFirstRoot (p : Nat) (fI dfI : SInterval → SInterval) (refineSteps : Nat) :
    Nat → Int → Int → ScanOutcome
  | depth, a, b =>
      let box : SInterval := ⟨.finite a, .finite b⟩
      let fBox := fI box
      if isStrictPos fBox then
        .allPos
      else
        let fb := fI (SInterval.point b)
        let dfBox := dfI box
        if isNonposInterval fb && isStrictNeg dfBox then
          refineNegBracket p refineSteps fI dfI a b
        else
          match depth with
          | 0 =>
              if isNonposInterval fb then .found a a b
              else .inconclusive a a b
          | d + 1 =>
              let m := (a + b) / 2
              if m == a || m == b then
                if isNonposInterval fb then .found a a b
                else .inconclusive a a b
              else
                match scanFirstRoot p fI dfI refineSteps d a m with
                | .allPos => scanFirstRoot p fI dfI refineSteps d m b
                | .found posEnd lo hi => .found posEnd lo hi
                | .inconclusive posEnd _ _ =>
                    if isNonposInterval fb then .found posEnd posEnd b
                    else .inconclusive posEnd posEnd b

/-- Verified leftmost-root solver on `[0, 1]` matching raytracing semantics:
    scans left-to-right certifying `[0, posEnd]` strictly positive and refining the first
    crossing bracket via Interval Newton + bisection. -/
def firstRoot (p scanDepth refineSteps : Nat) (fI dfI : SInterval → SInterval) : FirstRootResult :=
  let f0 := fI (SInterval.point 0)
  if isNonposInterval f0 then
    ⟨.nonposAtZero, 0, SInterval.point 0⟩
  else if !isStrictPos f0 then
    ⟨.inconclusive, 0, SInterval.unitInterval p⟩
  else
    match scanFirstRoot p fI dfI refineSteps scanDepth 0 (BinaryGrid.scale p) with
    | .allPos => ⟨.positive, BinaryGrid.scale p, SInterval.empty⟩
    | .found posEnd lo hi => ⟨.found, posEnd, ⟨.finite lo, .finite hi⟩⟩
    | .inconclusive posEnd lo hi => ⟨.inconclusive, posEnd, ⟨.finite lo, .finite hi⟩⟩

private theorem leftmost_root_props {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc 0 1))
    (h0 : 0 < f 0)
    (hne : ({ x ∈ Set.Icc (0 : ℝ) 1 | f x ≤ 0 }).Nonempty) :
    let rStar := sInf { x ∈ Set.Icc (0 : ℝ) 1 | f x ≤ 0 }
    rStar ∈ Set.Icc (0 : ℝ) 1 ∧ f rStar = 0 ∧ ∀ x ∈ Set.Ico (0 : ℝ) rStar, 0 < f x := by
  set S : Set ℝ := { x ∈ Set.Icc (0 : ℝ) 1 | f x ≤ 0 }
  set rStar : ℝ := sInf S
  have hS_closed : IsClosed S := by
    have hEq : S = Set.Icc 0 1 ∩ f ⁻¹' Set.Iic 0 := by ext x; simp [S]
    rw [hEq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddBelow S := ⟨0, fun _ hx => hx.1.1⟩
  have hr_mem_S : rStar ∈ S := hS_closed.csInf_mem hne hS_bdd
  have hr_icc : rStar ∈ Set.Icc (0 : ℝ) 1 := hr_mem_S.1
  have hr_le : f rStar ≤ 0 := hr_mem_S.2
  have hr_lt : ∀ x ∈ Set.Ico (0 : ℝ) rStar, 0 < f x := by
    intro x hx
    by_contra hnot
    have hfx : f x ≤ 0 := not_lt.mp hnot
    have hx_mem : x ∈ S := ⟨⟨hx.1, hx.2.le.trans hr_icc.2⟩, hfx⟩
    have hle : rStar ≤ x := csInf_le hS_bdd hx_mem
    linarith [hx.2]
  have hr_pos : 0 < rStar := by
    by_contra hnot
    have hr0 : rStar = 0 := le_antisymm (not_lt.mp hnot) hr_icc.1
    rw [hr0] at hr_le
    linarith
  have hr_ge : 0 ≤ f rStar := by
    have hsub : nhdsWithin rStar (Set.Iio rStar) ≤ nhdsWithin rStar (Set.Icc (0 : ℝ) 1) := by
      rw [nhdsWithin_le_iff]
      exact Filter.mem_of_superset (Ioo_mem_nhdsLT hr_pos)
        (fun x hx => ⟨hx.1.le, hx.2.le.trans hr_icc.2⟩)
    have htend : Filter.Tendsto f (nhdsWithin rStar (Set.Iio rStar)) (nhds (f rStar)) :=
      (hcont rStar hr_icc).tendsto.mono_left hsub
    have hev : ∀ᶠ x in nhdsWithin rStar (Set.Iio rStar), 0 ≤ f x := by
      filter_upwards [Ioo_mem_nhdsLT hr_pos] with x hx
      exact (hr_lt x ⟨hx.1.le, hx.2⟩).le
    exact ge_of_tendsto htend hev
  exact ⟨hr_icc, le_antisymm hr_le hr_ge, hr_lt⟩

private abbrev ScanPost (p : Nat) (f : ℝ → ℝ) (a b : Int) : ScanOutcome → Prop
  | .allPos => ∀ x ∈ Set.Icc (0 : ℝ) (BinaryGrid.value p b), 0 < f x
  | .found posEnd lo hi =>
      a ≤ posEnd ∧ posEnd ≤ lo ∧ lo ≤ hi ∧ hi ≤ b ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (BinaryGrid.value p posEnd), 0 < f x) ∧
      f (BinaryGrid.value p hi) ≤ 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (BinaryGrid.value p b), f x ≤ 0 →
        sInf { y ∈ Set.Icc (0 : ℝ) 1 | f y ≤ 0 } ∈
          Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi))
  | .inconclusive posEnd lo hi =>
      a ≤ posEnd ∧ posEnd ≤ lo ∧ lo ≤ hi ∧ hi ≤ b ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (BinaryGrid.value p posEnd), 0 < f x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (BinaryGrid.value p b), f x ≤ 0 →
        x ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi))

private theorem refineNegBracket_sound {p refineSteps : Nat} {a b : Int}
    {f : ℝ → ℝ} {fI dfI : SInterval → SInterval}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ BinaryGrid.scale p)
    (hprefix : ∀ x ∈ Set.Icc (0 : ℝ) (BinaryGrid.value p a), 0 < f x)
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo 0 1))
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I))
    (hfb_np : isNonposInterval (fI (SInterval.point b)) = true)
    (hdf_neg : isStrictNeg (dfI ⟨.finite a, .finite b⟩) = true) :
    ScanPost p f a b (refineNegBracket p refineSteps fI dfI a b) := by
  have h0a : (0 : ℝ) ≤ BinaryGrid.value p a := by
    simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 a).2 ha0
  have hb1R : BinaryGrid.value p b ≤ 1 := by
    simpa [BinaryGrid.value_scale] using
      (BinaryGrid.value_le_value_iff p b (BinaryGrid.scale p)).2 hb1
  have hsub_icc : Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) ⊆ Set.Icc 0 1 :=
    Set.Icc_subset_Icc h0a hb1R
  have hsub_ioo : Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b) ⊆ Set.Ioo 0 1 :=
    Set.Ioo_subset_Ioo h0a hb1R
  have hfb_mem : SInterval.mem p (f (BinaryGrid.value p b)) (fI (SInterval.point b)) :=
    hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p b) b).2 rfl)
  have hfa_pos : 0 < f (BinaryGrid.value p a) := hprefix (BinaryGrid.value p a) ⟨h0a, le_rfl⟩
  have hfb_le : f (BinaryGrid.value p b) ≤ 0 := nonpos_of_isNonposInterval hfb_np hfb_mem
  have hanti : StrictAntiOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont.mono hsub_icc) ?_
    intro x hx
    rw [interior_Icc] at hx
    exact neg_of_isStrictNeg hdf_neg
      (hdfI _ x (mem_finite_iff.2 (Set.Ioo_subset_Icc_self hx)))
  obtain ⟨a', b', hJ, haa', ha'b', hb'b, hsign'⟩ :=
    cutRootLoop_finite_bounds_of_sign (inc := false) hab
      ⟨hfa_pos.le, hfb_le⟩ (hcont.mono hsub_icc) (hdiff.mono hsub_ioo) hfI hdfI
  unfold refineNegBracket
  rw [hJ]
  have hbounds : (a ≤ a' && a' ≤ b' && b' ≤ b) = true := by
    simp [haa', ha'b', hb'b]
  simp only [hbounds, ↓reduceIte]
  have hne_S : ({ y ∈ Set.Icc (0 : ℝ) 1 | f y ≤ 0 }).Nonempty :=
    ⟨BinaryGrid.value p b, hsub_icc (Set.right_mem_Icc.2
      ((BinaryGrid.value_le_value_iff p a b).2 hab)), hfb_le⟩
  have h0_pos : 0 < f 0 := hprefix 0 ⟨le_rfl, h0a⟩
  obtain ⟨hr_icc, hr0, _⟩ := leftmost_root_props hcont h0_pos hne_S
  set S : Set ℝ := { y ∈ Set.Icc (0 : ℝ) 1 | f y ≤ 0 }
  set rStar : ℝ := sInf S
  have hrStar_ab : rStar ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) := by
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hlt : rStar < BinaryGrid.value p a := not_le.mp hnot
      have := hprefix rStar ⟨hr_icc.1, hlt.le⟩
      linarith
    · exact csInf_le (⟨0, fun _ hy => hy.1.1⟩ : BddBelow S)
        ⟨hsub_icc (Set.right_mem_Icc.2 ((BinaryGrid.value_le_value_iff p a b).2 hab)), hfb_le⟩
  have hrStar_mem : SInterval.mem p rStar ⟨.finite a', .finite b'⟩ := by
    rw [← hJ]
    exact mem_cutRootLoop_of_monotone (inc := false) hab hrStar_ab hr0
      (hcont.mono hsub_icc) (hdiff.mono hsub_ioo) hfI hdfI hanti.antitoneOn
  split_ifs with ha'pos
  · have hfa' : SInterval.mem p (f (BinaryGrid.value p a')) (fI (SInterval.point a')) :=
      hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p a') a').2 rfl)
    have hfa'_pos : 0 < f (BinaryGrid.value p a') := pos_of_isStrictPos ha'pos hfa'
    refine ⟨haa', le_rfl, ha'b', hb'b, ?_, hsign'.2, fun _ _ _ => mem_finite_iff.1 hrStar_mem⟩
    intro x hx
    rcases le_or_gt x (BinaryGrid.value p a) with hxa | hax
    · exact hprefix x ⟨hx.1, hxa⟩
    · have hx_ab : x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) :=
        ⟨hax.le, hx.2.trans ((BinaryGrid.value_le_value_iff p a' b).2 (ha'b'.trans hb'b))⟩
      have ha'_ab : BinaryGrid.value p a' ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) :=
        ⟨(BinaryGrid.value_le_value_iff p a a').2 haa',
         (BinaryGrid.value_le_value_iff p a' b).2 (ha'b'.trans hb'b)⟩
      exact lt_of_lt_of_le hfa'_pos (hanti.antitoneOn hx_ab ha'_ab hx.2)
  · exact ⟨le_rfl, haa', ha'b', hb'b, hprefix, hsign'.2, fun _ _ _ => mem_finite_iff.1 hrStar_mem⟩

private theorem scanFirstRoot_leaf_sound {p : Nat} {a b : Int}
    {f : ℝ → ℝ} {fI : SInterval → SInterval}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ BinaryGrid.scale p)
    (hprefix : ∀ x ∈ Set.Icc (0 : ℝ) (BinaryGrid.value p a), 0 < f x)
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I)) :
    ScanPost p f a b
      (if isNonposInterval (fI (SInterval.point b)) then .found a a b
       else .inconclusive a a b) := by
  have h0a : (0 : ℝ) ≤ BinaryGrid.value p a := by
    simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 a).2 ha0
  have hb1R : BinaryGrid.value p b ≤ 1 := by
    simpa [BinaryGrid.value_scale] using
      (BinaryGrid.value_le_value_iff p b (BinaryGrid.scale p)).2 hb1
  have hsub_icc : Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) ⊆ Set.Icc 0 1 :=
    Set.Icc_subset_Icc h0a hb1R
  set fb := fI (SInterval.point b)
  have hfb_mem : SInterval.mem p (f (BinaryGrid.value p b)) fb :=
    hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p b) b).2 rfl)
  by_cases hfb_np : isNonposInterval fb = true
  · simp only [hfb_np, ↓reduceIte, ScanPost]
    have hfb_le : f (BinaryGrid.value p b) ≤ 0 := nonpos_of_isNonposInterval hfb_np hfb_mem
    refine ⟨le_rfl, le_rfl, hab, le_rfl, hprefix, hfb_le, ?_⟩
    intro _ _ _
    set S : Set ℝ := { y ∈ Set.Icc (0 : ℝ) 1 | f y ≤ 0 }
    have hne_S : S.Nonempty :=
      ⟨BinaryGrid.value p b, hsub_icc (Set.right_mem_Icc.2
        ((BinaryGrid.value_le_value_iff p a b).2 hab)), hfb_le⟩
    refine ⟨?_, ?_⟩
    · apply le_csInf hne_S
      intro y hy
      by_contra hnot
      have hya : y < BinaryGrid.value p a := not_le.mp hnot
      have := hprefix y ⟨hy.1.1, hya.le⟩
      linarith [hy.2]
    · exact csInf_le (⟨0, fun _ hy => hy.1.1⟩ : BddBelow S)
        ⟨hsub_icc (Set.right_mem_Icc.2 ((BinaryGrid.value_le_value_iff p a b).2 hab)), hfb_le⟩
  · simp only [hfb_np, Bool.false_eq_true, ↓reduceIte, ScanPost]
    refine ⟨le_rfl, le_rfl, hab, le_rfl, hprefix, ?_⟩
    intro x hx _
    refine ⟨?_, hx.2⟩
    by_contra hnot
    have hxa : x < BinaryGrid.value p a := not_le.mp hnot
    have := hprefix x ⟨hx.1, hxa.le⟩
    linarith

private theorem scanFirstRoot_sound {p refineSteps scanDepth : Nat} {a b : Int}
    {f : ℝ → ℝ} {fI dfI : SInterval → SInterval}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ BinaryGrid.scale p)
    (hprefix : ∀ x ∈ Set.Icc (0 : ℝ) (BinaryGrid.value p a), 0 < f x)
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo 0 1))
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I)) :
    ScanPost p f a b (scanFirstRoot p fI dfI refineSteps scanDepth a b) := by
  induction scanDepth generalizing a b with
  | zero =>
      unfold scanFirstRoot
      by_cases hpos : isStrictPos (fI ⟨.finite a, .finite b⟩) = true
      · simp only [hpos, ↓reduceIte, ScanPost]
        intro x hx
        rcases le_or_gt x (BinaryGrid.value p a) with hxa | hax
        · exact hprefix x ⟨hx.1, hxa⟩
        · exact pos_of_isStrictPos hpos (hfI _ x (mem_finite_iff.2 ⟨hax.le, hx.2⟩))
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
        by_cases hbr : (isNonposInterval (fI (SInterval.point b)) &&
            isStrictNeg (dfI ⟨.finite a, .finite b⟩)) = true
        · simp only [hbr, ↓reduceIte]
          rcases Bool.and_eq_true_iff.1 hbr with ⟨hfb_np, hdf_neg⟩
          exact refineNegBracket_sound ha0 hab hb1 hprefix hcont hdiff hfI hdfI hfb_np hdf_neg
        · simp only [hbr, Bool.false_eq_true, ↓reduceIte]
          exact scanFirstRoot_leaf_sound ha0 hab hb1 hprefix hfI
  | succ d ih =>
      unfold scanFirstRoot
      by_cases hpos : isStrictPos (fI ⟨.finite a, .finite b⟩) = true
      · simp only [hpos, ↓reduceIte, ScanPost]
        intro x hx
        rcases le_or_gt x (BinaryGrid.value p a) with hxa | hax
        · exact hprefix x ⟨hx.1, hxa⟩
        · exact pos_of_isStrictPos hpos (hfI _ x (mem_finite_iff.2 ⟨hax.le, hx.2⟩))
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
        by_cases hbr : (isNonposInterval (fI (SInterval.point b)) &&
            isStrictNeg (dfI ⟨.finite a, .finite b⟩)) = true
        · simp only [hbr, ↓reduceIte]
          rcases Bool.and_eq_true_iff.1 hbr with ⟨hfb_np, hdf_neg⟩
          exact refineNegBracket_sound ha0 hab hb1 hprefix hcont hdiff hfI hdfI hfb_np hdf_neg
        · simp only [hbr, Bool.false_eq_true, ↓reduceIte]
          set m := (a + b) / 2
          have hm_bounds : a ≤ m ∧ m ≤ b := midpoint_between hab
          by_cases hmeq : (m == a || m == b) = true
          · simp only [hmeq, ↓reduceIte]
            exact scanFirstRoot_leaf_sound ha0 hab hb1 hprefix hfI
          · simp only [hmeq, Bool.false_eq_true, ↓reduceIte]
            have h0a : (0 : ℝ) ≤ BinaryGrid.value p a := by
              simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 a).2 ha0
            have hb1R : BinaryGrid.value p b ≤ 1 := by
              simpa [BinaryGrid.value_scale] using
                (BinaryGrid.value_le_value_iff p b (BinaryGrid.scale p)).2 hb1
            have hsub_icc : Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) ⊆ Set.Icc 0 1 :=
              Set.Icc_subset_Icc h0a hb1R
            have hleft := ih ha0 hm_bounds.1 (hm_bounds.2.trans hb1) hprefix
            cases hres_l : scanFirstRoot p fI dfI refineSteps d a m with
            | allPos =>
                rw [hres_l] at hleft
                have hright := ih (ha0.trans hm_bounds.1) hm_bounds.2 hb1 hleft
                cases hres_r : scanFirstRoot p fI dfI refineSteps d m b
                · rw [hres_r] at hright; exact hright
                · rename_i posEnd lo hi
                  rw [hres_r] at hright
                  rcases hright with ⟨h1, h2, h3, h4, h5, h6, h7⟩
                  exact ⟨hm_bounds.1.trans h1, h2, h3, h4, h5, h6, h7⟩
                · rename_i posEnd lo hi
                  rw [hres_r] at hright
                  rcases hright with ⟨h1, h2, h3, h4, h5, h6⟩
                  exact ⟨hm_bounds.1.trans h1, h2, h3, h4, h5, h6⟩
            | found posEnd lo hi =>
                rw [hres_l] at hleft
                rcases hleft with ⟨h1, h2, h3, h4, h5, h6, h7⟩
                refine ⟨h1, h2, h3, h4.trans hm_bounds.2, h5, h6, ?_⟩
                intro _ _ _
                have h0_pos : 0 < f 0 := hprefix 0 ⟨le_rfl, h0a⟩
                have hm_pos_le : BinaryGrid.value p m ≤ 1 := by
                  simpa [BinaryGrid.value_scale] using
                    (BinaryGrid.value_le_value_iff p m (BinaryGrid.scale p)).2 (hm_bounds.2.trans hb1)
                have hhi_le_m : BinaryGrid.value p hi ≤ BinaryGrid.value p m :=
                  (BinaryGrid.value_le_value_iff p hi m).2 h4
                have h0_hi : (0 : ℝ) ≤ BinaryGrid.value p hi := by
                  simpa [BinaryGrid.value_zero] using
                    (BinaryGrid.value_le_value_iff p 0 hi).2 (ha0.trans (h1.trans (h2.trans h3)))
                have hhi_in_01 : BinaryGrid.value p hi ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨h0_hi, hhi_le_m.trans hm_pos_le⟩
                set S : Set ℝ := { y ∈ Set.Icc (0 : ℝ) 1 | f y ≤ 0 }
                have hS_ne : S.Nonempty := ⟨BinaryGrid.value p hi, hhi_in_01, h6⟩
                have hr_le_m : sInf S ≤ BinaryGrid.value p m :=
                  (csInf_le (⟨0, fun _ hy => hy.1.1⟩ : BddBelow S) ⟨hhi_in_01, h6⟩).trans hhi_le_m
                have hr_icc_m : sInf S ∈ Set.Icc (0 : ℝ) (BinaryGrid.value p m) :=
                  ⟨(leftmost_root_props hcont h0_pos hS_ne).1.1, hr_le_m⟩
                have hfr0 : f (sInf S) ≤ 0 :=
                  (leftmost_root_props hcont h0_pos hS_ne).2.1.le
                exact h7 _ hr_icc_m hfr0
            | inconclusive posEnd _ _ =>
                rw [hres_l] at hleft
                rcases hleft with ⟨h1, h2, h3, h4, h5, _⟩
                set fb := fI (SInterval.point b)
                have hfb_mem : SInterval.mem p (f (BinaryGrid.value p b)) fb :=
                  hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p b) b).2 rfl)
                by_cases hfb_np : isNonposInterval fb = true
                · simp only [hfb_np, ↓reduceIte, ScanPost]
                  have hfb_le : f (BinaryGrid.value p b) ≤ 0 := nonpos_of_isNonposInterval hfb_np hfb_mem
                  refine ⟨h1, le_rfl, h2.trans (h3.trans (h4.trans hm_bounds.2)), le_rfl, h5, hfb_le, ?_⟩
                  intro _ _ _
                  set S : Set ℝ := { y ∈ Set.Icc (0 : ℝ) 1 | f y ≤ 0 }
                  have hne_S : S.Nonempty :=
                    ⟨BinaryGrid.value p b, hsub_icc (Set.right_mem_Icc.2
                      ((BinaryGrid.value_le_value_iff p a b).2 hab)), hfb_le⟩
                  refine ⟨?_, ?_⟩
                  · apply le_csInf hne_S
                    intro y hy
                    by_contra hnot
                    have hya : y < BinaryGrid.value p posEnd := not_le.mp hnot
                    have := h5 y ⟨hy.1.1, hya.le⟩
                    linarith [hy.2]
                  · exact csInf_le (⟨0, fun _ hy => hy.1.1⟩ : BddBelow S)
                      ⟨hsub_icc (Set.right_mem_Icc.2 ((BinaryGrid.value_le_value_iff p a b).2 hab)), hfb_le⟩
                · simp only [hfb_np, Bool.false_eq_true, ↓reduceIte, ScanPost]
                  refine ⟨h1, le_rfl, h2.trans (h3.trans (h4.trans hm_bounds.2)), le_rfl, h5, ?_⟩
                  intro x hx _
                  refine ⟨?_, hx.2⟩
                  by_contra hnot
                  have hxp : x < BinaryGrid.value p posEnd := not_le.mp hnot
                  have := h5 x ⟨hx.1, hxp.le⟩
                  linarith

/-- Soundness of `firstRoot` against `r* = sInf { x ∈ Set.Icc 0 1 | f x ≤ 0 }`:
    - When `status = .positive`: `∀ x ∈ [0, 1], 0 < f x` (no root in `[0, 1]`).
    - When `status = .found`: `[0, posEnd]` is strictly positive, `r* ∈ [0, 1]`, `r* ∈ bracket`,
      `f r* = 0`, and `∀ x ∈ [0, r*), 0 < f x`.
    - When `status = .nonposAtZero`: `f 0 ≤ 0`, `r* = 0`, and `r* ∈ bracket`.
    - When `status = .inconclusive`: whenever a root exists in `[0, 1]`, `r* ∈ bracket`. -/
theorem mem_firstRoot {p scanDepth refineSteps : Nat}
    {f : ℝ → ℝ} {fI dfI : SInterval → SInterval}
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo 0 1))
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I)) :
    let res := firstRoot p scanDepth refineSteps fI dfI
    let S : Set ℝ := { x ∈ Set.Icc (0 : ℝ) 1 | f x ≤ 0 }
    let rStar : ℝ := sInf S
    (res.status = .positive → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) ∧
    (res.status = .found →
      0 ≤ res.posEnd ∧ res.posEnd ≤ BinaryGrid.scale p ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (BinaryGrid.value p res.posEnd), 0 < f x) ∧
      S.Nonempty ∧ rStar ∈ Set.Icc (0 : ℝ) 1 ∧ SInterval.mem p rStar res.bracket ∧
      f rStar = 0 ∧ ∀ x ∈ Set.Ico (0 : ℝ) rStar, 0 < f x) ∧
    (res.status = .nonposAtZero →
      f 0 ≤ 0 ∧ S.Nonempty ∧ rStar = 0 ∧ SInterval.mem p rStar res.bracket) ∧
    (S.Nonempty → res.status ≠ .positive → SInterval.mem p rStar res.bracket) := by
  dsimp only
  set S : Set ℝ := { x ∈ Set.Icc (0 : ℝ) 1 | f x ≤ 0 }
  set rStar : ℝ := sInf S
  have h01 : BinaryGrid.value p 0 = 0 ∧ BinaryGrid.value p (BinaryGrid.scale p) = 1 :=
    ⟨BinaryGrid.value_zero p, BinaryGrid.value_scale p⟩
  have hf0_mem : SInterval.mem p (f 0) (fI (SInterval.point 0)) := by
    rw [← h01.1]
    exact hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p 0) 0).2 rfl)
  unfold firstRoot
  by_cases hnp0 : isNonposInterval (fI (SInterval.point 0)) = true
  · simp only [hnp0, ↓reduceIte]
    have hf0 : f 0 ≤ 0 := nonpos_of_isNonposInterval hnp0 hf0_mem
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, hf0⟩
    have hr0 : rStar = 0 :=
      le_antisymm (csInf_le (⟨0, fun _ hx => hx.1.1⟩ : BddBelow S) h0S)
        (le_csInf ⟨0, h0S⟩ (fun _ hx => hx.1.1))
    have hmem0 : SInterval.mem p rStar (SInterval.point 0) := by
      rw [hr0, SInterval.mem_point_iff, h01.1]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨hf0, ⟨0, h0S⟩, hr0, hmem0⟩, fun _ _ => hmem0⟩
  · simp only [hnp0, Bool.false_eq_true, ↓reduceIte]
    by_cases hpos0 : isStrictPos (fI (SInterval.point 0)) = true
    · simp only [hpos0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hf0_pos : 0 < f 0 := pos_of_isStrictPos hpos0 hf0_mem
      have hprefix0 : ∀ x ∈ Set.Icc (0 : ℝ) (BinaryGrid.value p 0), 0 < f x := by
        intro x hx
        rw [h01.1] at hx
        have hx0 : x = 0 := le_antisymm hx.2 hx.1
        simpa [hx0] using hf0_pos
      have hscan := scanFirstRoot_sound (refineSteps := refineSteps) (scanDepth := scanDepth)
        (a := 0) (b := BinaryGrid.scale p) le_rfl (BinaryGrid.scale_pos p).le le_rfl
        hprefix0 hcont hdiff hfI hdfI
      cases hres : scanFirstRoot p fI dfI refineSteps scanDepth 0 (BinaryGrid.scale p)
      · rw [hres] at hscan
        dsimp only at hscan ⊢
        exact ⟨fun _ x hx => hscan x (by simpa [h01.2] using hx),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ hne => False.elim (hne rfl)⟩
      · rename_i posEnd lo hi
        rw [hres] at hscan
        dsimp only at hscan ⊢
        rcases hscan with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        have hhi_01 : BinaryGrid.value p hi ∈ Set.Icc (0 : ℝ) 1 := by
          have h0_hi : (0 : ℝ) ≤ BinaryGrid.value p hi := by
            simpa [h01.1] using (BinaryGrid.value_le_value_iff p 0 hi).2 (h1.trans (h2.trans h3))
          have hhi_1 : BinaryGrid.value p hi ≤ 1 := by
            simpa [h01.2] using (BinaryGrid.value_le_value_iff p hi (BinaryGrid.scale p)).2 h4
          exact ⟨h0_hi, hhi_1⟩
        have hS_ne : S.Nonempty := ⟨BinaryGrid.value p hi, hhi_01, h6⟩
        obtain ⟨hr_icc, hr0, hr_lt⟩ := leftmost_root_props hcont hf0_pos hS_ne
        have hr_mem_br : SInterval.mem p rStar ⟨.finite lo, .finite hi⟩ := by
          apply mem_finite_iff.2
          exact h7 (BinaryGrid.value p hi) (by rw [h01.2]; exact hhi_01) h6
        exact ⟨fun h => absurd h (by decide),
          fun _ => ⟨h1, h2.trans (h3.trans h4), h5, hS_ne, hr_icc, hr_mem_br, hr0, hr_lt⟩,
          fun h => absurd h (by decide), fun _ _ => hr_mem_br⟩
      · rename_i posEnd lo hi
        rw [hres] at hscan
        dsimp only at hscan ⊢
        rcases hscan with ⟨_, _, _, _, _, h6⟩
        refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun hne _ => ?_⟩
        obtain ⟨hr_icc, hr0, _⟩ := leftmost_root_props hcont hf0_pos hne
        exact mem_finite_iff.2 (h6 rStar (by rw [h01.2]; exact hr_icc) hr0.le)
    · simp only [hpos0, Bool.not_false, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun hne _ => ?_⟩
      have hS_closed : IsClosed S := by
        have hEq : S = Set.Icc 0 1 ∩ f ⁻¹' Set.Iic 0 := by ext x; simp [S]
        rw [hEq]
        exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hr_mem : rStar ∈ S := hS_closed.csInf_mem hne ⟨0, fun _ hx => hx.1.1⟩
      exact SInterval.mem_unitInterval hr_mem.1.1 hr_mem.1.2

/-! ### 4. Implicit Function Theorem Derivative Lifting (`iftDeriv1`, `iftJet1`, `rootCarrier`) -/

/-- Order-1 implicit differentiation theorem:
    if `F(r(t), t) = 0` near `t₀`, `r` is differentiable at `t₀`, `F` is `C¹` at `(r(t₀), t₀)`,
    and `∂_r F(r(t₀), t₀) ≠ 0`, then `deriv r t₀ = - (∂_t F) / (∂_r F)`. -/
theorem iftDeriv1 {F : ℝ × ℝ → ℝ} {r : ℝ → ℝ} {t₀ : ℝ}
    (heq : (fun t => F (r t, t)) =ᶠ[nhds t₀] (fun _ => 0))
    (hr : DifferentiableAt ℝ r t₀)
    (hF : ContDiffAt ℝ 1 F (r t₀, t₀))
    (hFr : deriv (fun x => F (x, t₀)) (r t₀) ≠ 0) :
    deriv r t₀ = - deriv (fun t => F (r t₀, t)) t₀ / deriv (fun x => F (x, t₀)) (r t₀) := by
  have hF_diff : DifferentiableAt ℝ F (r t₀, t₀) :=
    hF.differentiableAt (by simp)
  set L := fderiv ℝ F (r t₀, t₀)
  have hL : HasFDerivAt F L (r t₀, t₀) := hF_diff.hasFDerivAt
  have hg : HasDerivAt (fun t => (r t, t)) (deriv r t₀, 1) t₀ :=
    hr.hasDerivAt.prodMk (hasDerivAt_id t₀)
  have hcomp : HasDerivAt (fun t => F (r t, t)) (L (deriv r t₀, 1)) t₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => (r t, t)) t₀ hL hg
  have hzero : HasDerivAt (fun t => F (r t, t)) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq heq
  have hL0 : L (deriv r t₀, 1) = 0 := hcomp.unique hzero
  have hdecomp : (deriv r t₀, (1 : ℝ)) = deriv r t₀ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul, smul_eq_mul] at hL0
  have hx : HasDerivAt (fun x : ℝ => F (x, t₀)) (L (1, 0)) (r t₀) :=
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, t₀)) (r t₀) hL
      ((hasDerivAt_id (r t₀)).prodMk (hasDerivAt_const (r t₀) t₀))
  have ht : HasDerivAt (fun t : ℝ => F (r t₀, t)) (L (0, 1)) t₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (r t₀, t)) t₀ hL
      ((hasDerivAt_const t₀ (r t₀)).prodMk (hasDerivAt_id t₀))
  rw [← hx.deriv, ← ht.deriv] at hL0
  exact eq_div_of_mul_eq hFr (eq_neg_of_add_eq_zero_left hL0)

/-- Regularity lifting via Mathlib's `ContDiffAt.implicitFunction`:
    if `F(r(t), t) = 0` near `t₀`, `r` is continuous at `t₀`, `F` is `C^n` (`n ≠ 0`) at `(r(t₀), t₀)`,
    and `∂_r F(r(t₀), t₀) ≠ 0`, then `r` is `C^n` at `t₀`. -/
theorem contDiffAt_implicit_root {F : ℝ × ℝ → ℝ} {r : ℝ → ℝ} {t₀ : ℝ} {n : ℕ∞ω}
    (heq : (fun t => F (r t, t)) =ᶠ[nhds t₀] (fun _ => 0))
    (hr_cont : ContinuousAt r t₀)
    (hF : ContDiffAt ℝ n F (r t₀, t₀))
    (hn : n ≠ 0)
    (hFr : deriv (fun x => F (x, t₀)) (r t₀) ≠ 0) :
    ContDiffAt ℝ n r t₀ := by
  let G : ℝ × ℝ → ℝ := fun q => F (q.2, q.1)
  have hG : ContDiffAt ℝ n G (t₀, r t₀) :=
    hF.comp (t₀, r t₀) (contDiffAt_snd.prodMk contDiffAt_fst)
  set T : ℝ →L[ℝ] ℝ := fderiv ℝ G (t₀, r t₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hG_diff : DifferentiableAt ℝ G (t₀, r t₀) := hG.differentiableAt hn
  have hGx : HasDerivAt (fun x : ℝ => F (x, t₀)) (T 1) (r t₀) :=
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (t₀, x)) (r t₀)
      hG_diff.hasFDerivAt ((hasDerivAt_const (r t₀) t₀).prodMk (hasDerivAt_id (r t₀)))
  have hT1 : T 1 = deriv (fun x => F (x, t₀)) (r t₀) := hGx.deriv.symm
  have hT1_ne : T 1 ≠ 0 := by rw [hT1]; exact hFr
  let c : ℝ := T 1
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x => x * c
      invFun := fun y => y * c⁻¹
      left_inv := fun x => by simp [c, hT1_ne]
      right_inv := fun y => by simp [c, hT1_ne]
      map_add' := fun x y => by ring
      map_smul' := fun s x => by simp [smul_eq_mul]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hT_inv : T.IsInvertible := by
    refine ⟨e, ?_⟩
    ext1
    simp [e, c]
  let ψ : ℝ → ℝ := hG.implicitFunction hn hT_inv
  have hψ_cd : ContDiffAt ℝ n ψ t₀ := hG.contDiffAt_implicitFunction hn hT_inv
  have hψ_iff : ∀ᶠ v in nhds (t₀, r t₀), G v = G (t₀, r t₀) ↔ ψ v.1 = v.2 :=
    hG.eventually_apply_eq_iff_implicitFunction hn hT_inv
  have hG0 : G (t₀, r t₀) = 0 := heq.self_of_nhds
  have hev_eq : ∀ᶠ t in nhds t₀, G (t, r t) = G (t₀, r t₀) ↔ ψ t = r t :=
    (continuousAt_id.prodMk hr_cont).eventually hψ_iff
  have hr_eq_ψ : r =ᶠ[nhds t₀] ψ := by
    filter_upwards [heq, hev_eq] with t ht hiff
    have hGt : G (t, r t) = G (t₀, r t₀) := by
      change F (r t, t) = G (t₀, r t₀)
      rw [ht, hG0]
    exact (hiff.1 hGt).symm
  exact hψ_cd.congr_of_eventuallyEq hr_eq_ψ

/-- Construct an order-1 Taylor jet `Carrier [1]` for an implicit root `r(t)`:
    when `0 ∉ ∂_r F` (`!drI.isEmpty && (drI.isPos || drI.isNeg)`), certifies `smooth := true`
    with derivative `-(dtI / drI)`; otherwise falls back to `smooth := false`. -/
def iftJet1 (p : Nat) (r0 dtI drI : SInterval) : Carrier [1] :=
  if !drI.isEmpty && (drI.isPos || drI.isNeg) then
    let r1 := SInterval.neg (SInterval.div p dtI drI)
    Jet.ofFn true fun k => if k.1 = 0 then r0 else r1
  else
    Jet.ofFn false fun k => if k.1 = 0 then r0 else SInterval.realLine

/-- Soundness of `iftJet1` when `F(r(t), t) = 0` near `t₀`, `r` is continuous at `t₀`,
    and `F` is `C¹` at `(r(t₀), t₀)`. -/
theorem soundAt_iftJet1 {p : Nat} {F : ℝ × ℝ → ℝ} {r : ℝ → ℝ} {t₀ : ℝ}
    {r0 dtI drI : SInterval}
    (heq : (fun t => F (r t, t)) =ᶠ[nhds t₀] (fun _ => 0))
    (hr_cont : ContinuousAt r t₀)
    (hF : ContDiffAt ℝ 1 F (r t₀, t₀))
    (hr0 : SInterval.mem p (r t₀) r0)
    (hdt : SInterval.mem p (deriv (fun t => F (r t₀, t)) t₀) dtI)
    (hdr : SInterval.mem p (deriv (fun x => F (x, t₀)) (r t₀)) drI) :
    SoundAt p [1] (iftJet1 p r0 dtI drI) (t₀, ()) (fun q => r q.1) := by
  unfold iftJet1
  by_cases hok : (!drI.isEmpty && (drI.isPos || drI.isNeg)) = true
  · simp only [hok, ↓reduceIte]
    have hsign : drI.isPos = true ∨ drI.isNeg = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
      exact hok.2
    have hFr : deriv (fun x => F (x, t₀)) (r t₀) ≠ 0 := by
      rcases hsign with hp | hn
      · exact ne_of_gt (SInterval.pos_of_isPos hp hdr)
      · exact ne_of_lt (SInterval.neg_of_isNeg hn hdr)
    have hr_cd : ContDiffAt ℝ (1 : Nat) r t₀ :=
      contDiffAt_implicit_root heq hr_cont hF (by simp) hFr
    have hr_diff : DifferentiableAt ℝ r t₀ := hr_cd.differentiableAt (by simp)
    have hr_deriv : deriv r t₀ =
        -(deriv (fun t => F (r t₀, t)) t₀ / deriv (fun x => F (x, t₀)) (r t₀)) := by
      have h := iftDeriv1 heq hr_diff hF hFr
      rwa [neg_div] at h
    refine ⟨by simpa [SoundAt] using hr0, fun _ => ?_⟩
    refine ⟨hr_cont.comp continuousAt_fst, Filter.Eventually.of_forall fun _ => hr_cd, fun k => ?_⟩
    rcases k with ⟨k, hk⟩
    cases k with
    | zero =>
        simpa [SoundAt, taylorCoeff_zero] using hr0
    | succ m =>
        have hm0 : m = 0 := by omega
        subst hm0
        simp only [Jet.get_ofFn, Nat.succ_ne_zero, ↓reduceIte, SoundAt]
        change SInterval.mem p (taylorCoeff 1 r t₀) (SInterval.div p dtI drI).neg
        rw [taylorCoeff_one, hr_deriv]
        exact SInterval.mem_neg (SInterval.mem_div hdt hdr)
  · simp only [hok, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simpa [SoundAt] using hr0, fun h => by simp at h⟩

/-- Unconditional fallback soundness of `iftJet1` when `0 ∈ drI` (no regularity needed). -/
theorem soundAt_iftJet1_fallback {p : Nat} {r : ℝ → ℝ} {t₀ : ℝ}
    {r0 dtI drI : SInterval}
    (hfail : (!drI.isEmpty && (drI.isPos || drI.isNeg)) = false)
    (hr0 : SInterval.mem p (r t₀) r0) :
    SoundAt p [1] (iftJet1 p r0 dtI drI) (t₀, ()) (fun q => r q.1) := by
  unfold iftJet1
  simp only [hfail, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by simpa [SoundAt] using hr0, fun h => by simp at h⟩

/-- Non-smooth constant-value fallback `Carrier s` enclosing a real value at order 0
    with `smooth := false` on every differentiation axis. -/
def nonsmoothCarrier (r0 : SInterval) : (s : Shape) → Carrier s
  | [] => r0
  | _ :: ds => Jet.ofFn false fun k => if k.1 = 0 then nonsmoothCarrier r0 ds else Carrier.realLine ds

theorem soundAt_nonsmoothCarrier {p : Nat} {s : Shape} {r0 : SInterval}
    {x₀ : DomPoint s} {r : DomPoint s → ℝ} (hr0 : SInterval.mem p (r x₀) r0) :
    SoundAt p s (nonsmoothCarrier r0 s) x₀ r := by
  induction s with
  | nil =>
      cases x₀
      exact hr0
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [nonsmoothCarrier] using ih hr0, fun h => by simp [nonsmoothCarrier] at h⟩

/-- Lift a root enclosure `r0` and partial derivative enclosures `dtI`, `drI` to an arbitrary
    differentiation shape `s`:
    - `s = []`: plain `SInterval` `r0`
    - `s = [0]`: `smooth := true` when `0 ∉ drI`, `smooth := false` fallback otherwise
    - `s = [1]`: `iftJet1 p r0 dtI drI` (`smooth := true` when `0 ∉ drI`, `smooth := false` fallback)
    - higher orders or nested shapes: `smooth := false` fallback `nonsmoothCarrier r0 s`. -/
def rootCarrier (p : Nat) (r0 dtI drI : SInterval) : (s : Shape) → Carrier s
  | [] => r0
  | [0] => Jet.ofFn (!drI.isEmpty && (drI.isPos || drI.isNeg)) (fun _ => r0)
  | [1] => iftJet1 p r0 dtI drI
  | (_ + 2) :: ds => Jet.ofFn false fun k => if k.1 = 0 then nonsmoothCarrier r0 ds else Carrier.realLine ds
  | 0 :: d' :: ds' => Jet.ofFn false fun k =>
      if k.1 = 0 then nonsmoothCarrier r0 (d' :: ds') else Carrier.realLine (d' :: ds')
  | 1 :: d' :: ds' => Jet.ofFn false fun k =>
      if k.1 = 0 then nonsmoothCarrier r0 (d' :: ds') else Carrier.realLine (d' :: ds')

/-- Predicate capturing the order-1 implicit function data needed when `rootCarrier` certifies
    `smooth = true` (which happens only for shapes `[0]` and `[1]` when `0 ∉ drI`). -/
def RootIFTAt (p : Nat) (dtI drI : SInterval) : (s : Shape) → DomPoint s → (DomPoint s → ℝ) → Prop
  | [], _, _ => True
  | [0], (t₀, ()), r => ContDiffAt ℝ (0 : Nat) (fun t => r (t, ())) t₀
  | [1], (t₀, ()), r =>
      ∃ F : ℝ × ℝ → ℝ,
        (fun t => F (r (t, ()), t)) =ᶠ[nhds t₀] (fun _ => 0) ∧
        ContinuousAt (fun t => r (t, ())) t₀ ∧
        ContDiffAt ℝ 1 F (r (t₀, ()), t₀) ∧
        SInterval.mem p (deriv (fun t => F (r (t₀, ()), t)) t₀) dtI ∧
        SInterval.mem p (deriv (fun x => F (x, t₀)) (r (t₀, ()))) drI
  | (_ + 2) :: _, _, _ => True
  | 0 :: _ :: _, _, _ => True
  | 1 :: _ :: _, _, _ => True

/-- Soundness of `rootCarrier` for every shape `s : Shape`. -/
theorem soundAt_rootCarrier {p : Nat} {s : Shape} {r0 dtI drI : SInterval}
    {x₀ : DomPoint s} {r : DomPoint s → ℝ}
    (hr0 : SInterval.mem p (r x₀) r0)
    (hift : (!drI.isEmpty && (drI.isPos || drI.isNeg)) = true → RootIFTAt p dtI drI s x₀ r) :
    SoundAt p s (rootCarrier p r0 dtI drI s) x₀ r := by
  match s with
  | [] =>
      cases x₀
      exact hr0
  | [0] =>
      rcases x₀ with ⟨t₀, y₀⟩
      cases y₀
      have h0 : SInterval.mem p (r (t₀, PUnit.unit))
          ((rootCarrier p r0 dtI drI [0]).get ⟨0, Nat.zero_lt_succ 0⟩) := by
        change SInterval.mem p (r (t₀, PUnit.unit)) r0
        exact hr0
      refine ⟨h0, fun hsm => ?_⟩
      have hok : (!drI.isEmpty && (drI.isPos || drI.isNeg)) = true := by
        change (!drI.isEmpty && (drI.isPos || drI.isNeg)) = true at hsm
        exact hsm
      have hcd : ContDiffAt ℝ (0 : Nat) (fun t => r (t, ())) t₀ := hift hok
      have hcont : ContinuousAt (fun t => r (t, ())) t₀ := hcd.continuousAt
      have heq_r : r = (fun q : ℝ × Unit => r (q.1, ())) := by
        funext ⟨t, y⟩; cases y; rfl
      refine ⟨?_, Filter.Eventually.of_forall fun _ => hcd, fun k => ?_⟩
      · rw [heq_r]
        exact ContinuousAt.comp (g := fun t => r (t, ())) (f := Prod.fst) hcont continuousAt_fst
      · have hk0 : k = 0 := Fin.eq_zero k
        subst hk0
        change SInterval.mem p (taylorCoeff 0 (fun τ => r (τ, ())) t₀) r0
        rw [taylorCoeff_zero]
        exact hr0
  | [1] =>
      rcases x₀ with ⟨t₀, y₀⟩
      cases y₀
      have heq_r : (fun q : ℝ × Unit => (fun t => r (t, ())) q.1) =ᶠ[nhds (t₀, PUnit.unit)] r :=
        Filter.EventuallyEq.of_eq (by funext ⟨t, y⟩; cases y; rfl)
      change SoundAt p [1] (iftJet1 p r0 dtI drI) (t₀, ()) r
      by_cases hok : (!drI.isEmpty && (drI.isPos || drI.isNeg)) = true
      · obtain ⟨F, heq, hcont, hF, hdt, hdr⟩ := hift hok
        exact soundAt_congr heq_r (soundAt_iftJet1 (r := fun t => r (t, ())) heq hcont hF hr0 hdt hdr)
      · have hfail : (!drI.isEmpty && (drI.isPos || drI.isNeg)) = false := by
          cases h : (!drI.isEmpty && (drI.isPos || drI.isNeg)) <;> simp_all
        exact soundAt_congr heq_r (soundAt_iftJet1_fallback (r := fun t => r (t, ())) hfail hr0)
  | (d + 2) :: ds =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [rootCarrier] using soundAt_nonsmoothCarrier hr0, fun h => by
        simp [rootCarrier] at h⟩
  | 0 :: d' :: ds' =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [rootCarrier] using soundAt_nonsmoothCarrier hr0, fun h => by
        simp [rootCarrier] at h⟩
  | 1 :: d' :: ds' =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [rootCarrier] using soundAt_nonsmoothCarrier hr0, fun h => by
        simp [rootCarrier] at h⟩

/-- End-to-end verified implicit root solver lifting `cutRootOn` to `Carrier s`. -/
def cutRootCarrier (p steps : Nat) (s : Shape)
    (F dFt dFr : SInterval → SInterval → SInterval) (tI : SInterval) (lo hi : Int) : Carrier s :=
  let r0 := cutRootOn p steps (fun x => F x tI) (fun x => dFr x tI) lo hi
  let dtI := dFt r0 tI
  let drI := dFr r0 tI
  rootCarrier p r0 dtI drI s

theorem soundAt_cutRootCarrier_one {p steps : Nat} {lo hi : Int}
    {F : ℝ × ℝ → ℝ} {FI dFt dFr : SInterval → SInterval → SInterval}
    {tI : SInterval} {t₀ : ℝ} {r : ℝ → ℝ}
    (ht : SInterval.mem p t₀ tI)
    (hFI : ∀ I J x t, SInterval.mem p x I → SInterval.mem p t J → SInterval.mem p (F (x, t)) (FI I J))
    (hdFt : ∀ I J x t, SInterval.mem p x I → SInterval.mem p t J →
      SInterval.mem p (deriv (fun τ => F (x, τ)) t) (dFt I J))
    (hdFr : ∀ I J x t, SInterval.mem p x I → SInterval.mem p t J →
      SInterval.mem p (deriv (fun ξ => F (ξ, t)) x) (dFr I J))
    (hle : lo ≤ hi)
    (hr_mem : r t₀ ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi))
    (heq : (fun t => F (r t, t)) =ᶠ[nhds t₀] (fun _ => 0))
    (hr_cont : ContinuousAt r t₀)
    (hF : ContDiffAt ℝ 1 F (r t₀, t₀))
    (hcont : ContinuousOn (fun x => F (x, t₀)) (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)))
    (hdiff : DifferentiableOn ℝ (fun x => F (x, t₀)) (Set.Ioo (BinaryGrid.value p lo) (BinaryGrid.value p hi)))
    (hmono : MonotoneOn (fun x => F (x, t₀)) (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)) ∨
             AntitoneOn (fun x => F (x, t₀)) (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi))) :
    SoundAt p [1] (cutRootCarrier p steps [1] FI dFt dFr tI lo hi) (t₀, ()) (fun q => r q.1) := by
  unfold cutRootCarrier rootCarrier
  dsimp only
  set r0 := cutRootOn p steps (fun x => FI x tI) (fun x => dFr x tI) lo hi
  have hr0 : SInterval.mem p (r t₀) r0 :=
    mem_cutRootOn_of_monotone hle hr_mem heq.self_of_nhds hcont hdiff
      (fun I x hx => hFI I tI x t₀ hx ht)
      (fun I x hx => hdFr I tI x t₀ hx ht)
      hmono
  exact soundAt_iftJet1 heq hr_cont hF hr0
    (hdFt r0 tI (r t₀) t₀ hr0 ht)
    (hdFr r0 tI (r t₀) t₀ hr0 ht)

/-- End-to-end verified implicit leftmost-root solver lifting `firstRoot` to `Carrier s`. -/
def firstRootCarrier (p scanDepth refineSteps : Nat) (s : Shape)
    (F dFt dFr : SInterval → SInterval → SInterval) (tI : SInterval) : Carrier s :=
  let res := firstRoot p scanDepth refineSteps (fun x => F x tI) (fun x => dFr x tI)
  let r0 := res.bracket
  let dtI := dFt r0 tI
  let drI := dFr r0 tI
  rootCarrier p r0 dtI drI s

theorem soundAt_firstRootCarrier_one {p scanDepth refineSteps : Nat}
    {F : ℝ × ℝ → ℝ} {FI dFt dFr : SInterval → SInterval → SInterval}
    {tI : SInterval} {t₀ : ℝ} {r : ℝ → ℝ}
    (ht : SInterval.mem p t₀ tI)
    (hFI : ∀ I J x t, SInterval.mem p x I → SInterval.mem p t J → SInterval.mem p (F (x, t)) (FI I J))
    (hdFt : ∀ I J x t, SInterval.mem p x I → SInterval.mem p t J →
      SInterval.mem p (deriv (fun τ => F (x, τ)) t) (dFt I J))
    (hdFr : ∀ I J x t, SInterval.mem p x I → SInterval.mem p t J →
      SInterval.mem p (deriv (fun ξ => F (ξ, t)) x) (dFr I J))
    (hr_def : r t₀ = sInf { x ∈ Set.Icc (0 : ℝ) 1 | F (x, t₀) ≤ 0 })
    (hne : ({ x ∈ Set.Icc (0 : ℝ) 1 | F (x, t₀) ≤ 0 }).Nonempty)
    (heq : (fun t => F (r t, t)) =ᶠ[nhds t₀] (fun _ => 0))
    (hr_cont : ContinuousAt r t₀)
    (hF : ContDiffAt ℝ 1 F (r t₀, t₀))
    (hcont : ContinuousOn (fun x => F (x, t₀)) (Set.Icc 0 1))
    (hdiff : DifferentiableOn ℝ (fun x => F (x, t₀)) (Set.Ioo 0 1)) :
    SoundAt p [1] (firstRootCarrier p scanDepth refineSteps [1] FI dFt dFr tI) (t₀, ())
      (fun q => r q.1) := by
  unfold firstRootCarrier rootCarrier
  dsimp only
  set res := firstRoot p scanDepth refineSteps (fun x => FI x tI) (fun x => dFr x tI)
  have hm := mem_firstRoot (p := p) (scanDepth := scanDepth) (refineSteps := refineSteps)
    hcont hdiff (fun I x hx => hFI I tI x t₀ hx ht) (fun I x hx => hdFr I tI x t₀ hx ht)
  have hnotpos : res.status ≠ .positive := by
    intro hpos
    obtain ⟨x, hx_icc, hx_le⟩ := hne
    have := hm.1 hpos x hx_icc
    linarith
  have hr0 : SInterval.mem p (r t₀) res.bracket := by
    rw [hr_def]
    exact hm.2.2.2 hne hnotpos
  exact soundAt_iftJet1 heq hr_cont hF hr0
    (hdFt res.bracket tI (r t₀) t₀ hr0 ht)
    (hdFr res.bracket tI (r t₀) t₀ hr0 ht)

end Smooth.Root
