module

public import Smooth.Primitives.Optimize.Quantify

@[expose] public section

/-!
# Dedekind Cut Bisection (`Smooth.Primitives.Dedekind`)

Monotone Dedekind-cut bisection (`dedekindCut`, `dedekindCut01`) with indeterminate-center probing.
-/

namespace Smooth.Optimize

open Smooth
open FloatLib.Numerics.Interval

/-! ### Dedekind Cut Bisection (`dedekindCut`, `dedekindCut01`) -/

/-- Probe left subintervals `(a + m) / 2, ...` when the midpoint cut value is indeterminate. -/
def probeLeft (cut : SInterval → SInterval) : Nat → Int → Int → Int
  | 0, a, _ => a
  | k + 1, a, m =>
      if a + 1 < m then
        let q := (a + m) / 2
        if (cut (SInterval.point q)).isNeg then q
        else probeLeft cut k a q
      else a

/-- Probe right subintervals `(m + b) / 2, ...` when the midpoint cut value is indeterminate. -/
def probeRight (cut : SInterval → SInterval) : Nat → Int → Int → Int
  | 0, _, b => b
  | k + 1, m, b =>
      if m + 1 < b then
        let q := (m + b) / 2
        if (cut (SInterval.point q)).isPos then q
        else probeRight cut k q b
      else b

private theorem probeLeft_spec {p : Nat} {cut : SInterval → SInterval} {r : ℝ}
    {lo0 hi0 : Int}
    (hleft : ∀ z : Int, lo0 ≤ z → z ≤ hi0 →
      (cut (SInterval.point z)).isNeg = true → BinaryGrid.value p z ≤ r)
    (k : Nat) {a m : Int} (hlo0 : lo0 ≤ a) (hhi0 : m ≤ hi0)
    (ham : a ≤ m) (har : BinaryGrid.value p a ≤ r) :
    let a' := probeLeft cut k a m
    a ≤ a' ∧ a' ≤ m ∧ BinaryGrid.value p a' ≤ r := by
  induction k generalizing a m with
  | zero => exact ⟨le_rfl, ham, har⟩
  | succ k ih =>
      unfold probeLeft
      split
      · rename_i hlt
        dsimp only
        let q := (a + m) / 2
        have hq1 : a ≤ q := by omega
        have hq2 : q ≤ m := by omega
        split
        · rename_i hneg
          exact ⟨hq1, hq2, hleft q (hlo0.trans hq1) (hq2.trans hhi0) hneg⟩
        · have ih' := ih hlo0 (hq2.trans hhi0) hq1 har
          exact ⟨ih'.1, ih'.2.1.trans hq2, ih'.2.2⟩
      · exact ⟨le_rfl, ham, har⟩

private theorem probeRight_spec {p : Nat} {cut : SInterval → SInterval} {r : ℝ}
    {lo0 hi0 : Int}
    (hright : ∀ z : Int, lo0 ≤ z → z ≤ hi0 →
      (cut (SInterval.point z)).isPos = true → r ≤ BinaryGrid.value p z)
    (k : Nat) {m b : Int} (hlo0 : lo0 ≤ m) (hhi0 : b ≤ hi0)
    (hmb : m ≤ b) (hbr : r ≤ BinaryGrid.value p b) :
    let b' := probeRight cut k m b
    m ≤ b' ∧ b' ≤ b ∧ r ≤ BinaryGrid.value p b' := by
  induction k generalizing m b with
  | zero => exact ⟨hmb, le_rfl, hbr⟩
  | succ k ih =>
      unfold probeRight
      split
      · rename_i hlt
        dsimp only
        let q := (m + b) / 2
        have hq1 : m ≤ q := by omega
        have hq2 : q ≤ b := by omega
        split
        · rename_i hpos
          exact ⟨hq1, hq2, hright q (hlo0.trans hq1) (hq2.trans hhi0) hpos⟩
        · have ih' := ih (hlo0.trans hq1) hhi0 hq2 hbr
          exact ⟨hq1.trans ih'.1, ih'.2.1, ih'.2.2⟩
      · exact ⟨hmb, le_rfl, hbr⟩

/-- Bisection loop for monotone Dedekind cuts on `[a, b]`. -/
def dedekindCutGo (cut : SInterval → SInterval) : Nat → Int → Int → SInterval
  | 0, a, b => cellInterval a b
  | steps + 1, a, b =>
      if a + 1 < b then
        let m := (a + b) / 2
        let cm := cut (SInterval.point m)
        if cm.isNeg then
          dedekindCutGo cut steps m b
        else if cm.isPos then
          dedekindCutGo cut steps a m
        else
          let a' := probeLeft cut 4 a m
          let b' := probeRight cut 4 m b
          if a < a' || b' < b then
            dedekindCutGo cut steps a' b'
          else
            cellInterval a b
      else
        cellInterval a b

/-- Monotone Dedekind-cut bisection on `[lo, hi]` (with indeterminate-center probing). -/
def dedekindCut (maxSteps : Nat) (lo hi : Int) (cut : SInterval → SInterval) : SInterval :=
  if lo ≤ hi then dedekindCutGo cut maxSteps lo hi else SInterval.empty

private theorem mem_dedekindCutGo {p steps : Nat} {lo0 hi0 lo hi : Int}
    {cut : SInterval → SInterval} {r : ℝ}
    (hlo0 : lo0 ≤ lo) (hhi0 : hi ≤ hi0)
    (hlo : BinaryGrid.value p lo ≤ r) (hhi : r ≤ BinaryGrid.value p hi)
    (hleft : ∀ z : Int, lo0 ≤ z → z ≤ hi0 →
      (cut (SInterval.point z)).isNeg = true → BinaryGrid.value p z ≤ r)
    (hright : ∀ z : Int, lo0 ≤ z → z ≤ hi0 →
      (cut (SInterval.point z)).isPos = true → r ≤ BinaryGrid.value p z) :
    SInterval.mem p r (dedekindCutGo cut steps lo hi) := by
  induction steps generalizing lo hi with
  | zero => exact (mem_cellInterval_iff p r lo hi).2 ⟨hlo, hhi⟩
  | succ s ih =>
      unfold dedekindCutGo
      split
      · rename_i hlt
        dsimp only
        let m := (lo + hi) / 2
        have hm1 : lo ≤ m := by omega
        have hm2 : m ≤ hi := by omega
        split
        · rename_i hneg
          exact ih (hlo0.trans hm1) hhi0 (hleft m (hlo0.trans hm1) (hm2.trans hhi0) hneg) hhi
        · split
          · rename_i hpos
            exact ih hlo0 (hm2.trans hhi0) hlo (hright m (hlo0.trans hm1) (hm2.trans hhi0) hpos)
          · have hL := probeLeft_spec hleft 4 hlo0 (hm2.trans hhi0) hm1 hlo
            have hR := probeRight_spec hright 4 (hlo0.trans hm1) hhi0 hm2 hhi
            split
            · exact ih (hlo0.trans hL.1) (hR.2.1.trans hhi0) hL.2.2 hR.2.2
            · exact (mem_cellInterval_iff p r lo hi).2 ⟨hlo, hhi⟩
      · exact (mem_cellInterval_iff p r lo hi).2 ⟨hlo, hhi⟩

/-- Soundness of `dedekindCut`: if `r ∈ [lo, hi]` and `cut` separates left (`isNeg ⇒ z ≤ r`)
    from right (`isPos ⇒ r ≤ z`) on `[lo, hi]`, then `r ∈ dedekindCut maxSteps lo hi cut`. -/
theorem mem_dedekindCut {p maxSteps : Nat} {lo hi : Int}
    {cut : SInterval → SInterval} {r : ℝ}
    (hlo : BinaryGrid.value p lo ≤ r) (hhi : r ≤ BinaryGrid.value p hi)
    (hleft : ∀ z : Int, lo ≤ z → z ≤ hi →
      (cut (SInterval.point z)).isNeg = true → BinaryGrid.value p z ≤ r)
    (hright : ∀ z : Int, lo ≤ z → z ≤ hi →
      (cut (SInterval.point z)).isPos = true → r ≤ BinaryGrid.value p z) :
    SInterval.mem p r (dedekindCut maxSteps lo hi cut) := by
  have hle : lo ≤ hi := (BinaryGrid.value_le_value_iff p lo hi).1 (hlo.trans hhi)
  simp only [dedekindCut, hle, ↓reduceIte]
  exact mem_dedekindCutGo le_rfl le_rfl hlo hhi hleft hright

/-- Dedekind cut soundness for any monotone function `g : ℝ → ℝ` (not necessarily continuous)
    satisfying `g r = 0` and enclosed by `cut`. -/
theorem mem_dedekindCut_of_monotone {p maxSteps : Nat} {lo hi : Int}
    {cut : SInterval → SInterval} {g : ℝ → ℝ} {r : ℝ}
    (hlo : BinaryGrid.value p lo ≤ r) (hhi : r ≤ BinaryGrid.value p hi)
    (hg : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (g x) (cut I))
    (hmono : MonotoneOn g (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)))
    (hroot : g r = 0) :
    SInterval.mem p r (dedekindCut maxSteps lo hi cut) := by
  apply mem_dedekindCut hlo hhi
  · intro z hzlo hzhi hz
    have hgz : g (BinaryGrid.value p z) < 0 :=
      SInterval.neg_of_isNeg hz (hg _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p z) z).2 rfl))
    by_contra hlt
    have hz_gt : r < BinaryGrid.value p z := lt_of_not_ge hlt
    have hmem_z : BinaryGrid.value p z ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi) :=
      ⟨(BinaryGrid.value_le_value_iff p lo z).2 hzlo, (BinaryGrid.value_le_value_iff p z hi).2 hzhi⟩
    have := hmono ⟨hlo, hhi⟩ hmem_z hz_gt.le
    linarith
  · intro z hzlo hzhi hz
    have hgz : 0 < g (BinaryGrid.value p z) :=
      SInterval.pos_of_isPos hz (hg _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p z) z).2 rfl))
    by_contra hlt
    have hz_lt : BinaryGrid.value p z < r := lt_of_not_ge hlt
    have hmem_z : BinaryGrid.value p z ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi) :=
      ⟨(BinaryGrid.value_le_value_iff p lo z).2 hzlo, (BinaryGrid.value_le_value_iff p z hi).2 hzhi⟩
    have := hmono hmem_z ⟨hlo, hhi⟩ hz_lt.le
    linarith

/-- Dedekind cut on `[0, 1]` at binary grid precision `p`. -/
def dedekindCut01 (p maxSteps : Nat) (cut : SInterval → SInterval) : SInterval :=
  dedekindCut maxSteps 0 (BinaryGrid.scale p) cut

theorem mem_dedekindCut01 {p maxSteps : Nat} {cut : SInterval → SInterval} {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hleft : ∀ z : Int, 0 ≤ z → z ≤ BinaryGrid.scale p →
      (cut (SInterval.point z)).isNeg = true → BinaryGrid.value p z ≤ r)
    (hright : ∀ z : Int, 0 ≤ z → z ≤ BinaryGrid.scale p →
      (cut (SInterval.point z)).isPos = true → r ≤ BinaryGrid.value p z) :
    SInterval.mem p r (dedekindCut01 p maxSteps cut) :=
  mem_dedekindCut (by simpa [BinaryGrid.value_zero] using h0)
    (by simpa [BinaryGrid.value_scale] using h1) hleft hright


end Smooth.Optimize
