module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Adaptive Boxes in `n` Dimensions (`Smooth.Multi.Box`)

A kernel-reducible engine for universally quantified statements and integrals of polynomial
expressions over boxes in `ℝⁿ`.

- `MExpr`: polynomial expressions in `n` variables.
- `MExpr.range`: natural midpoint-radius enclosure on a cell.
- `MExpr.slope`: algebraic first-order enclosure. It witnesses
  `e x - e c = ∑ i, s i * (x i - c i)` with each `s i` in a computed ball, so bounds on a cell
  tighten at first order and soundness needs no calculus.
- `refine`, `refine_sound`: generic adaptive splitting of any cell test.
- `widestAxis`, `midOf`, `radOf`: the shared split rule and the cell of a box `[lo, hi]`.
- `posBox`, `posBox_sound`: certified `∀ x ∈ box, 0 < e x`.
- `integral_cell_split`: additivity of a box integral under bisection.
- `integrateCells`, `integrateCells_sound`: generic adaptive enclosure of any quantity that adds
  up under bisection. The integrators in `SecondOrder`, `ElemIntegral`, and `ElemSecond` supply only
  a cell enclosure, a stopping rule, and an axis rule.
-/

namespace Smooth.Multi

open Set MeasureTheory

/-! ### Expressions -/

/-- Polynomial expressions in `n` variables. -/
inductive MExpr (n : ℕ) where
  | const (q : ℚ)
  | var (i : Fin n)
  | add (a b : MExpr n)
  | sub (a b : MExpr n)
  | mul (a b : MExpr n)

namespace MExpr

variable {n : ℕ}

/-- Real denotation. -/
def denote : MExpr n → (Fin n → ℝ) → ℝ
  | .const q, _ => q
  | .var i, x => x i
  | .add a b, x => a.denote x + b.denote x
  | .sub a b, x => a.denote x - b.denote x
  | .mul a b, x => a.denote x * b.denote x

/-- Exact rational evaluation. -/
def evalQ : MExpr n → (Fin n → ℚ) → ℚ
  | .const q, _ => q
  | .var i, c => c i
  | .add a b, c => a.evalQ c + b.evalQ c
  | .sub a b, c => a.evalQ c - b.evalQ c
  | .mul a b, c => a.evalQ c * b.evalQ c

theorem evalQ_cast (e : MExpr n) (c : Fin n → ℚ) :
    ((e.evalQ c : ℚ) : ℝ) = e.denote fun i => (c i : ℝ) := by
  induction e with
  | const q => rfl
  | var i => rfl
  | add a b iha ihb => simp [evalQ, denote, iha, ihb]
  | sub a b iha ihb => simp [evalQ, denote, iha, ihb]
  | mul a b iha ihb => simp [evalQ, denote, iha, ihb]

theorem continuous_denote (e : MExpr n) : Continuous e.denote := by
  induction e with
  | const q => exact continuous_const
  | var i => exact continuous_apply i
  | add a b iha ihb => exact iha.add ihb
  | sub a b iha ihb => exact iha.sub ihb
  | mul a b iha ihb => exact iha.mul ihb

end MExpr

/-! ### Balls -/

/-- A rational midpoint and radius. -/
abbrev Ball := ℚ × ℚ

/-- Membership in a ball. -/
def Ball.Mem (b : Ball) (v : ℝ) : Prop := |v - (b.1 : ℝ)| ≤ (b.2 : ℝ)

/-- Ball addition. -/
def Ball.add (a b : Ball) : Ball := (a.1 + b.1, a.2 + b.2)

/-- Ball subtraction. -/
def Ball.sub (a b : Ball) : Ball := (a.1 - b.1, a.2 + b.2)

/-- Ball multiplication. -/
def Ball.mul (a b : Ball) : Ball := (a.1 * b.1, |a.1| * b.2 + |b.1| * a.2 + a.2 * b.2)

/-- An upper bound on the absolute value of a ball's members. -/
def Ball.absUB (b : Ball) : ℚ := |b.1| + b.2

theorem Ball.mem_add {a b : Ball} {u v : ℝ} (hu : a.Mem u) (hv : b.Mem v) :
    (a.add b).Mem (u + v) := by
  simp only [Ball.Mem, Ball.add, Rat.cast_add] at *
  have e : u + v - ((a.1 : ℝ) + b.1) = (u - a.1) + (v - b.1) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hu hv)

theorem Ball.mem_sub {a b : Ball} {u v : ℝ} (hu : a.Mem u) (hv : b.Mem v) :
    (a.sub b).Mem (u - v) := by
  simp only [Ball.Mem, Ball.sub, Rat.cast_add, Rat.cast_sub] at *
  have e : u - v - ((a.1 : ℝ) - b.1) = (u - a.1) - (v - b.1) := by ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add hu hv)

theorem Ball.mem_mul {a b : Ball} {u v : ℝ} (hu : a.Mem u) (hv : b.Mem v) :
    (a.mul b).Mem (u * v) := by
  simp only [Ball.Mem, Ball.mul, Rat.cast_add, Rat.cast_mul, Rat.cast_abs] at *
  have hr : (0 : ℝ) ≤ a.2 := (abs_nonneg _).trans hu
  have hs : (0 : ℝ) ≤ b.2 := (abs_nonneg _).trans hv
  have e : u * v - (a.1 : ℝ) * b.1 =
      (u - a.1) * b.1 + (a.1 : ℝ) * (v - b.1) + (u - a.1) * (v - b.1) := by ring
  rw [e]
  calc |(u - a.1) * b.1 + (a.1 : ℝ) * (v - b.1) + (u - a.1) * (v - b.1)|
      ≤ |(u - a.1) * b.1| + |(a.1 : ℝ) * (v - b.1)| + |(u - a.1) * (v - b.1)| :=
        abs_add_three _ _ _
    _ = |u - a.1| * |(b.1 : ℝ)| + |(a.1 : ℝ)| * |v - b.1| + |u - a.1| * |v - b.1| := by
        simp only [abs_mul]
    _ ≤ a.2 * |(b.1 : ℝ)| + |(a.1 : ℝ)| * b.2 + a.2 * b.2 := by gcongr
    _ = |(a.1 : ℝ)| * b.2 + |(b.1 : ℝ)| * a.2 + a.2 * b.2 := by ring

theorem Ball.abs_le_absUB {b : Ball} {v : ℝ} (h : b.Mem v) : |v| ≤ (b.absUB : ℝ) := by
  simp only [Ball.Mem, Ball.absUB, Rat.cast_add, Rat.cast_abs] at *
  have e : v = (v - b.1) + b.1 := by ring
  calc |v| = |(v - b.1) + b.1| := by rw [← e]
    _ ≤ |v - b.1| + |(b.1 : ℝ)| := abs_add_le _ _
    _ ≤ |(b.1 : ℝ)| + b.2 := by linarith

/-! ### Cells -/

variable {n : ℕ}

/-- `x` lies in the cell with center `c` and per-axis radius `r`. -/
def InBox (c r : Fin n → ℚ) (x : Fin n → ℝ) : Prop := ∀ i, |x i - (c i : ℝ)| ≤ (r i : ℝ)

/-- The cell as a set. -/
def cell (c r : Fin n → ℚ) : Set (Fin n → ℝ) :=
  Icc (fun i => (c i : ℝ) - r i) (fun i => (c i : ℝ) + r i)

theorem mem_cell {c r : Fin n → ℚ} {x : Fin n → ℝ} : x ∈ cell c r ↔ InBox c r x := by
  simp only [cell, mem_Icc, Pi.le_def, InBox, abs_le]
  exact ⟨fun h i => ⟨by linarith [h.1 i], by linarith [h.2 i]⟩,
    fun h => ⟨fun i => by linarith [(h i).1], fun i => by linarith [(h i).2]⟩⟩

/-- Center of the lower half along axis `i`. -/
def leftCenter (c r : Fin n → ℚ) (i : Fin n) : Fin n → ℚ := Function.update c i (c i - r i / 2)

/-- Center of the upper half along axis `i`. -/
def rightCenter (c r : Fin n → ℚ) (i : Fin n) : Fin n → ℚ := Function.update c i (c i + r i / 2)

/-- Radius of either half along axis `i`. -/
def halfRadius (r : Fin n → ℚ) (i : Fin n) : Fin n → ℚ := Function.update r i (r i / 2)

theorem inBox_split {c r : Fin n → ℚ} {x : Fin n → ℝ} (h : InBox c r x) (i : Fin n) :
    InBox (leftCenter c r i) (halfRadius r i) x ∨
      InBox (rightCenter c r i) (halfRadius r i) x := by
  have hb := abs_le.mp (h i)
  have hr : (0 : ℝ) ≤ r i := (abs_nonneg _).trans (h i)
  rcases le_total (x i) (c i : ℝ) with hx | hx
  · refine Or.inl fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [leftCenter, halfRadius, Function.update_self]
      push_cast
      exact abs_le.mpr ⟨by linarith [hb.1], by linarith⟩
    · simpa [leftCenter, halfRadius, Function.update_of_ne hj] using h j
  · refine Or.inr fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [rightCenter, halfRadius, Function.update_self]
      push_cast
      exact abs_le.mpr ⟨by linarith, by linarith [hb.2]⟩
    · simpa [rightCenter, halfRadius, Function.update_of_ne hj] using h j

/-- Adaptive refinement of a cell test. Each path splits at most `fuel` times. -/
def refine (test : (Fin n → ℚ) → (Fin n → ℚ) → Bool)
    (axis : (Fin n → ℚ) → (Fin n → ℚ) → Option (Fin n)) :
    ℕ → (Fin n → ℚ) → (Fin n → ℚ) → Bool
  | 0, c, r => test c r
  | k + 1, c, r =>
      test c r ||
        match axis c r with
        | none => false
        | some i =>
            refine test axis k (leftCenter c r i) (halfRadius r i) &&
              refine test axis k (rightCenter c r i) (halfRadius r i)

theorem refine_sound {test : (Fin n → ℚ) → (Fin n → ℚ) → Bool}
    {axis : (Fin n → ℚ) → (Fin n → ℚ) → Option (Fin n)} {P : (Fin n → ℝ) → Prop}
    (htest : ∀ c r, test c r = true → ∀ x, InBox c r x → P x) {k : ℕ} {c r : Fin n → ℚ}
    (h : refine test axis k c r = true) {x : Fin n → ℝ} (hx : InBox c r x) : P x := by
  induction k generalizing c r with
  | zero => exact htest c r h x hx
  | succ k ih =>
      rw [refine, Bool.or_eq_true] at h
      rcases h with h | h
      · exact htest c r h x hx
      · cases hax : axis c r with
        | none => simp [hax] at h
        | some i =>
            simp only [hax, Bool.and_eq_true] at h
            rcases inBox_split hx i with hl | hr
            · exact ih h.1 hl
            · exact ih h.2 hr

/-- The widest axis of a cell, the first one on ties. `none` only in dimension `0`. -/
def widestAxis (r : Fin n → ℚ) : Option (Fin n) :=
  (List.finRange n).foldl
    (fun best i =>
      match best with
      | none => some i
      | some j => if r j < r i then some i else some j)
    none

/-- The center of the box `[lo, hi]`. -/
def midOf (lo hi : Fin n → ℚ) (i : Fin n) : ℚ := (lo i + hi i) / 2

/-- The per-axis radius of the box `[lo, hi]`. -/
def radOf (lo hi : Fin n → ℚ) (i : Fin n) : ℚ := (hi i - lo i) / 2

theorem inBox_midOf {lo hi : Fin n → ℚ} {x : Fin n → ℝ}
    (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ)) : InBox (midOf lo hi) (radOf lo hi) x := by
  intro i
  simp only [midOf, radOf]
  push_cast
  exact abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-! ### Cell bounds -/

namespace MExpr

/-- Natural midpoint-radius enclosure on a cell. -/
def range (c r : Fin n → ℚ) : MExpr n → Ball
  | .const q => (q, 0)
  | .var i => (c i, r i)
  | .add a b => (a.range c r).add (b.range c r)
  | .sub a b => (a.range c r).sub (b.range c r)
  | .mul a b => (a.range c r).mul (b.range c r)

theorem range_sound (e : MExpr n) {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : InBox c r x) :
    (e.range c r).Mem (e.denote x) := by
  induction e with
  | const q => simp [range, denote, Ball.Mem]
  | var i => exact hx i
  | add a b iha ihb => exact Ball.mem_add iha ihb
  | sub a b iha ihb => exact Ball.mem_sub iha ihb
  | mul a b iha ihb => exact Ball.mem_mul iha ihb

/-- Enclosure of the slope of `e` along axis `i`, with respect to the center. -/
def slope (c r : Fin n → ℚ) (i : Fin n) : MExpr n → Ball
  | .const _ => (0, 0)
  | .var j => (if j = i then 1 else 0, 0)
  | .add a b => (a.slope c r i).add (b.slope c r i)
  | .sub a b => (a.slope c r i).sub (b.slope c r i)
  | .mul a b =>
      ((a.slope c r i).mul (b.range c r)).add
        (Ball.mul (a.evalQ c, 0) (b.slope c r i))

theorem slope_sound (e : MExpr n) {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : InBox c r x) :
    ∃ s : Fin n → ℝ, (∀ i, (e.slope c r i).Mem (s i)) ∧
      e.denote x - e.denote (fun i => (c i : ℝ)) = ∑ i, s i * (x i - (c i : ℝ)) := by
  induction e with
  | const q => exact ⟨0, fun i => by simp [slope, Ball.Mem], by simp [denote]⟩
  | var j =>
      refine ⟨fun i => if j = i then 1 else 0, fun i => ?_, ?_⟩
      · by_cases h : j = i <;> simp [slope, Ball.Mem, h]
      · simp [denote]
  | add a b iha ihb =>
      obtain ⟨sa, hsa, ea⟩ := iha
      obtain ⟨sb, hsb, eb⟩ := ihb
      refine ⟨fun i => sa i + sb i, fun i => Ball.mem_add (hsa i) (hsb i), ?_⟩
      simp only [denote, add_mul, Finset.sum_add_distrib, ← ea, ← eb]
      ring
  | sub a b iha ihb =>
      obtain ⟨sa, hsa, ea⟩ := iha
      obtain ⟨sb, hsb, eb⟩ := ihb
      refine ⟨fun i => sa i - sb i, fun i => Ball.mem_sub (hsa i) (hsb i), ?_⟩
      simp only [denote, sub_mul, Finset.sum_sub_distrib, ← ea, ← eb]
      ring
  | mul a b iha ihb =>
      obtain ⟨sa, hsa, ea⟩ := iha
      obtain ⟨sb, hsb, eb⟩ := ihb
      refine ⟨fun i => sa i * b.denote x + a.denote (fun j => (c j : ℝ)) * sb i,
        fun i => Ball.mem_add (Ball.mem_mul (hsa i) (b.range_sound hx)) ?_, ?_⟩
      · refine Ball.mem_mul (a := (a.evalQ c, 0)) ?_ (hsb i)
        simp [Ball.Mem, evalQ_cast]
      · have h : ∑ i, (sa i * b.denote x + a.denote (fun j => (c j : ℝ)) * sb i) *
              (x i - (c i : ℝ)) =
            (∑ i, sa i * (x i - (c i : ℝ))) * b.denote x +
              a.denote (fun j => (c j : ℝ)) * ∑ i, sb i * (x i - (c i : ℝ)) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        simp only [denote]
        rw [h, ← ea, ← eb]
        ring

/-- First-order radius of `e` on a cell, and each axis's contribution. -/
def smear (e : MExpr n) (c r : Fin n → ℚ) (i : Fin n) : ℚ := (e.slope c r i).absUB * r i

/-- Total first-order radius. -/
def smearSum (e : MExpr n) (c r : Fin n → ℚ) : ℚ := (List.ofFn (e.smear c r)).sum

theorem smearSum_cast (e : MExpr n) (c r : Fin n → ℚ) :
    ((e.smearSum c r : ℚ) : ℝ) = ∑ i, ((e.smear c r i : ℚ) : ℝ) := by
  simp [smearSum, List.sum_ofFn]

theorem abs_sub_center_le (e : MExpr n) {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : InBox c r x) :
    |e.denote x - ((e.evalQ c : ℚ) : ℝ)| ≤ ((e.smearSum c r : ℚ) : ℝ) := by
  obtain ⟨s, hs, es⟩ := e.slope_sound hx
  rw [evalQ_cast, es, smearSum_cast]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, smear, Rat.cast_mul]
  exact mul_le_mul (Ball.abs_le_absUB (hs i)) (hx i) (abs_nonneg _)
    ((abs_nonneg _).trans (Ball.abs_le_absUB (hs i)))

/-- Best lower bound on a cell. -/
def lowerB (e : MExpr n) (c r : Fin n → ℚ) : ℚ :=
  let b := e.range c r
  max (b.1 - b.2) (e.evalQ c - e.smearSum c r)

/-- Best upper bound on a cell. -/
def upperB (e : MExpr n) (c r : Fin n → ℚ) : ℚ :=
  let b := e.range c r
  min (b.1 + b.2) (e.evalQ c + e.smearSum c r)

theorem lowerB_le (e : MExpr n) {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : InBox c r x) :
    ((e.lowerB c r : ℚ) : ℝ) ≤ e.denote x := by
  have h₁ := abs_le.mp (e.range_sound hx)
  have h₂ := abs_le.mp (e.abs_sub_center_le hx)
  simp only [lowerB, Rat.cast_max, Rat.cast_sub]
  exact max_le (by linarith [h₁.1]) (by linarith [h₂.1])

theorem le_upperB (e : MExpr n) {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : InBox c r x) :
    e.denote x ≤ ((e.upperB c r : ℚ) : ℝ) := by
  have h₁ := abs_le.mp (e.range_sound hx)
  have h₂ := abs_le.mp (e.abs_sub_center_le hx)
  simp only [upperB, Rat.cast_min, Rat.cast_add]
  exact le_min (by linarith [h₁.2]) (by linarith [h₂.2])

/-- The axis contributing the largest first-order uncertainty. -/
def bestAxis (e : MExpr n) (c r : Fin n → ℚ) : Option (Fin n) :=
  ((List.finRange n).foldl
    (fun (best : Option (Fin n × ℚ)) i =>
      let s := e.smear c r i
      match best with
      | none => some (i, s)
      | some (j, t) => if t < s then some (i, s) else some (j, t))
    none).map Prod.fst

end MExpr

/-! ### Universal quantification -/

/-- Checks `∀ x` in the cell, `0 < e x`, by adaptive splitting. -/
def posBox (e : MExpr n) (fuel : ℕ) (c r : Fin n → ℚ) : Bool :=
  refine (fun c r => decide (0 < e.lowerB c r)) e.bestAxis fuel c r

theorem posBox_sound {e : MExpr n} {fuel : ℕ} {c r : Fin n → ℚ}
    (h : posBox e fuel c r = true) {x : Fin n → ℝ} (hx : InBox c r x) : 0 < e.denote x := by
  refine refine_sound (P := fun x => 0 < e.denote x) ?_ h hx
  intro c r ht x hx
  have hq : 0 < e.lowerB c r := by simpa using ht
  have hq' : (0 : ℝ) < ((e.lowerB c r : ℚ) : ℝ) := by exact_mod_cast hq
  exact hq'.trans_le (e.lowerB_le hx)

/-! ### Integration over cells -/

/-- Volume of a cell. -/
def cellVol (r : Fin n → ℚ) : ℚ := (List.ofFn fun i => 2 * r i).prod

theorem cellVol_cast (r : Fin n → ℚ) : ((cellVol r : ℚ) : ℝ) = ∏ i, (2 * (r i : ℝ)) := by
  simp [cellVol, List.prod_ofFn]

theorem measure_cell {c r : Fin n → ℚ} (hr : ∀ i, 0 ≤ r i) :
    volume.real (cell c r) = ((cellVol r : ℚ) : ℝ) := by
  have hr' : ∀ i, (0 : ℝ) ≤ 2 * (r i : ℝ) := fun i => by
    have : (0 : ℝ) ≤ r i := by exact_mod_cast hr i
    positivity
  rw [cellVol_cast, Measure.real, cell, Real.volume_Icc_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : (c i : ℝ) + r i - ((c i : ℝ) - r i) = 2 * r i := by ring
  rw [e, ENNReal.toReal_ofReal (hr' i)]

theorem integrableOn_cell (e : MExpr n) (c r : Fin n → ℚ) :
    IntegrableOn e.denote (cell c r) volume :=
  e.continuous_denote.continuousOn.integrableOn_compact isCompact_Icc

theorem halfRadius_nonneg {r : Fin n → ℚ} (hr : ∀ i, 0 ≤ r i) (i j : Fin n) :
    0 ≤ halfRadius r i j := by
  by_cases h : j = i
  · subst h
    simp only [halfRadius, Function.update_self]
    linarith [hr j]
  · simpa [halfRadius, Function.update_of_ne h] using hr j

theorem cell_eq_union {c r : Fin n → ℚ} (hr : ∀ i, 0 ≤ r i) (i : Fin n) :
    cell c r = cell (leftCenter c r i) (halfRadius r i) ∪
      cell (rightCenter c r i) (halfRadius r i) := by
  ext x
  simp only [mem_union, mem_cell]
  constructor
  · exact fun h => inBox_split h i
  · have hri : (0 : ℝ) ≤ r i := by exact_mod_cast hr i
    rintro (h | h) j
    · by_cases hj : j = i
      · subst hj
        have := abs_le.mp (h j)
        simp only [leftCenter, halfRadius, Function.update_self] at this
        push_cast at this
        exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
      · simpa [leftCenter, halfRadius, Function.update_of_ne hj] using h j
    · by_cases hj : j = i
      · subst hj
        have := abs_le.mp (h j)
        simp only [rightCenter, halfRadius, Function.update_self] at this
        push_cast at this
        exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
      · simpa [rightCenter, halfRadius, Function.update_of_ne hj] using h j

theorem measure_halves_inter {c r : Fin n → ℚ} (i : Fin n) :
    volume (cell (leftCenter c r i) (halfRadius r i) ∩
      cell (rightCenter c r i) (halfRadius r i)) = 0 := by
  let a : Fin n → ℝ := fun j => (rightCenter c r i j : ℝ) - halfRadius r i j
  let b : Fin n → ℝ := fun j => (leftCenter c r i j : ℝ) + halfRadius r i j
  have hsub : cell (leftCenter c r i) (halfRadius r i) ∩
      cell (rightCenter c r i) (halfRadius r i) ⊆ Icc a b :=
    fun x hx => ⟨hx.2.1, hx.1.2⟩
  refine measure_mono_null hsub ?_
  rw [Real.volume_Icc_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [a, b, leftCenter, rightCenter, halfRadius, Function.update_self]
  push_cast
  have e : (c i : ℝ) - r i / 2 + r i / 2 - ((c i : ℝ) + r i / 2 - r i / 2) = 0 := by ring
  rw [e, ENNReal.ofReal_zero]

theorem integral_cell_split (e : MExpr n) {c r : Fin n → ℚ} (hr : ∀ i, 0 ≤ r i) (i : Fin n) :
    ∫ x in cell c r, e.denote x =
      (∫ x in cell (leftCenter c r i) (halfRadius r i), e.denote x) +
        ∫ x in cell (rightCenter c r i) (halfRadius r i), e.denote x := by
  rw [cell_eq_union hr i]
  exact setIntegral_union₀ (measure_halves_inter i)
    measurableSet_Icc.nullMeasurableSet (integrableOn_cell e _ _) (integrableOn_cell e _ _)

/-! ### Adaptive integration -/

/-- Adaptive enclosure of a quantity that adds up over the two halves of a split cell, such as an
integral. `enc` encloses one cell, `none` meaning it failed. A cell keeps its own enclosure when
`stop` accepts it or `axis` gives no split, and each path splits at most `fuel` times. The result
is `none` if a kept cell has no enclosure. -/
def integrateCells (enc : (Fin n → ℚ) → (Fin n → ℚ) → Option (ℚ × ℚ))
    (stop : (Fin n → ℚ) → (Fin n → ℚ) → Option (ℚ × ℚ) → Bool)
    (axis : (Fin n → ℚ) → (Fin n → ℚ) → Option (Fin n)) :
    ℕ → (Fin n → ℚ) → (Fin n → ℚ) → Option (ℚ × ℚ)
  | 0, c, r => enc c r
  | k + 1, c, r =>
      let C := enc c r
      if stop c r C then C
      else
        match axis c r with
        | none => C
        | some i =>
            match integrateCells enc stop axis k (leftCenter c r i) (halfRadius r i),
              integrateCells enc stop axis k (rightCenter c r i) (halfRadius r i) with
            | some L, some R => some (L.1 + R.1, L.2 + R.2)
            | _, _ => none

/-- `integrateCells` is sound for any bound `B c r a b` that each cell enclosure satisfies and
that adds up over the halves of a split. -/
theorem integrateCells_sound {enc : (Fin n → ℚ) → (Fin n → ℚ) → Option (ℚ × ℚ)}
    {stop : (Fin n → ℚ) → (Fin n → ℚ) → Option (ℚ × ℚ) → Bool}
    {axis : (Fin n → ℚ) → (Fin n → ℚ) → Option (Fin n)}
    {B : (Fin n → ℚ) → (Fin n → ℚ) → ℚ → ℚ → Prop}
    (henc : ∀ {c r a b}, (∀ i, 0 ≤ r i) → enc c r = some (a, b) → B c r a b)
    (hsplit : ∀ {c r a b a' b'}, (∀ i, 0 ≤ r i) → ∀ i,
      B (leftCenter c r i) (halfRadius r i) a b → B (rightCenter c r i) (halfRadius r i) a' b' →
      B c r (a + a') (b + b'))
    (k : ℕ) {c r : Fin n → ℚ} (hr : ∀ i, 0 ≤ r i) {a b : ℚ}
    (h : integrateCells enc stop axis k c r = some (a, b)) : B c r a b := by
  induction k generalizing c r a b with
  | zero => exact henc hr h
  | succ k ih =>
      simp only [integrateCells] at h
      split_ifs at h
      · exact henc hr h
      · cases hax : axis c r with
        | none =>
            simp only [hax] at h
            exact henc hr h
        | some i =>
            simp only [hax] at h
            cases hL : integrateCells enc stop axis k (leftCenter c r i) (halfRadius r i) with
            | none => simp [hL] at h
            | some L =>
                cases hR : integrateCells enc stop axis k (rightCenter c r i) (halfRadius r i) with
                | none => simp [hL, hR] at h
                | some R =>
                    simp only [hL, hR, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact hsplit hr i (ih (halfRadius_nonneg hr i) hL)
                      (ih (halfRadius_nonneg hr i) hR)

/-- Whether an enclosure exists and lies in `[lo, hi]`. -/
def enclosedIn (lo hi : ℚ) : Option (ℚ × ℚ) → Bool
  | some (a, b) => decide (lo ≤ a) && decide (b ≤ hi)
  | none => false

theorem enclosedIn_sound {lo hi : ℚ} {I : Option (ℚ × ℚ)} (h : enclosedIn lo hi I = true) :
    ∃ a b, I = some (a, b) ∧ lo ≤ a ∧ b ≤ hi := by
  match I, h with
  | some (a, b), h =>
      simp only [enclosedIn, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨a, b, rfl, h⟩

/-! ### Rational Matrix Table Freezing -/

/-- Reads a matrix entry from a table of rows. -/
@[noinline] def readRows {n : ℕ} (t : List (List ℚ)) (i j : Fin n) : ℚ := (t.getD i []).getD j 0

/-- Evaluates a matrix into a table of rows. -/
@[noinline] def buildRows {n : ℕ} (A : Fin n → Fin n → ℚ) : List (List ℚ) :=
  List.ofFn fun i => List.ofFn fun j => A i j

/-- Stores a matrix in a table for the kernel. Compiled code eta-expands this definition, so a
caller that needs sharing there must bind `buildRows A` to a variable and use `readRows`. -/
def freeze {n : ℕ} (A : Fin n → Fin n → ℚ) : Fin n → Fin n → ℚ :=
  readRows (buildRows A)

theorem readRows_buildRows {n : ℕ} (A : Fin n → Fin n → ℚ) : readRows (buildRows A) = freeze A := rfl

theorem freeze_eq {n : ℕ} (A : Fin n → Fin n → ℚ) : freeze A = A := by
  funext i j
  simp [freeze, readRows, buildRows, List.getD_eq_getElem?_getD]

end Smooth.Multi
