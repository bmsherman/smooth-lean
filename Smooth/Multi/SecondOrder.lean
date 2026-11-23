module

public import Smooth.Multi.Box

@[expose] public section

/-!
# Second-Order Box Integrals (`Smooth.Multi.SecondOrder`)

On a cell with center `c`, every polynomial splits as

`e x = e c + ∑ i, g i * (x i - c i) + E x`, with `|E x| ≤ R` and `R = O(radius²)`.

The linear term integrates to zero over a cell symmetric about `c`, so

`∫ e ∈ vol * [e c - R, e c + R]`.

- `MExpr.second`: one pass computing the natural enclosure and the remainder bound `R`.
- `MExpr.second_sound`: the decomposition above.
- `integral_linear_cell`: the linear term vanishes.
- `integrate`, `integrate_sound`: certified adaptive enclosure of a box integral.
-/

namespace Smooth.Multi

open Set MeasureTheory

variable {n : ℕ}

namespace MExpr

/-- Exact gradient of `e` at a rational point. -/
def gradAt (c : Fin n → ℚ) (i : Fin n) : MExpr n → ℚ
  | .const _ => 0
  | .var j => if j = i then 1 else 0
  | .add a b => a.gradAt c i + b.gradAt c i
  | .sub a b => a.gradAt c i - b.gradAt c i
  | .mul a b => a.evalQ c * b.gradAt c i + b.evalQ c * a.gradAt c i

/-- The linear part of `e` at `c`. -/
noncomputable def linPart (e : MExpr n) (c : Fin n → ℚ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ((e.gradAt c i : ℚ) : ℝ) * (x i - (c i : ℝ))

/-- Product rule for a natural enclosure paired with a second-order remainder. -/
def secondMul (A B : Ball × ℚ) : Ball × ℚ :=
  (A.1.mul B.1, |A.1.1| * B.2 + |B.1.1| * A.2 + A.1.2 * B.1.2)

/-- The natural enclosure of `e` on a cell and a bound on its second-order remainder. -/
def second (c r : Fin n → ℚ) : MExpr n → Ball × ℚ
  | .const q => ((q, 0), 0)
  | .var i => ((c i, r i), 0)
  | .add a b =>
      let A := a.second c r
      let B := b.second c r
      (A.1.add B.1, A.2 + B.2)
  | .sub a b =>
      let A := a.second c r
      let B := b.second c r
      (A.1.sub B.1, A.2 + B.2)
  | .mul a b => secondMul (a.second c r) (b.second c r)

theorem second_fst (e : MExpr n) (c r : Fin n → ℚ) : (e.second c r).1 = e.range c r := by
  induction e with
  | const q => rfl
  | var i => rfl
  | add a b iha ihb => simp [second, range, iha, ihb]
  | sub a b iha ihb => simp [second, range, iha, ihb]
  | mul a b iha ihb => simp [second, secondMul, range, iha, ihb]

theorem range_center (e : MExpr n) (c r : Fin n → ℚ) : (e.range c r).1 = e.evalQ c := by
  induction e with
  | const q => rfl
  | var i => rfl
  | add a b iha ihb => simp [range, evalQ, Ball.add, iha, ihb]
  | sub a b iha ihb => simp [range, evalQ, Ball.sub, iha, ihb]
  | mul a b iha ihb => simp [range, evalQ, Ball.mul, iha, ihb]

/-- The second-order remainder bound. -/
def rem2 (e : MExpr n) (c r : Fin n → ℚ) : ℚ := (e.second c r).2

theorem linPart_mul (a b : MExpr n) (c : Fin n → ℚ) (x : Fin n → ℝ) :
    (a.mul b).linPart c x =
      ((a.evalQ c : ℚ) : ℝ) * b.linPart c x + ((b.evalQ c : ℚ) : ℝ) * a.linPart c x := by
  simp only [linPart, gradAt, Rat.cast_add, Rat.cast_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `e` is its center value plus its linear part, up to the second-order remainder. -/
theorem second_sound (e : MExpr n) {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : InBox c r x) :
    |e.denote x - ((e.evalQ c : ℚ) : ℝ) - e.linPart c x| ≤ ((e.second c r).2 : ℝ) := by
  induction e with
  | const q => simp [denote, evalQ, linPart, gradAt, second]
  | var j =>
      have hs : ∑ i, (((if j = i then 1 else 0 : ℚ)) : ℝ) * (x i - (c i : ℝ)) = x j - c j := by
        have h : ∀ i, (((if j = i then 1 else 0 : ℚ)) : ℝ) * (x i - (c i : ℝ)) =
            if j = i then x i - (c i : ℝ) else 0 := fun i => by split_ifs <;> simp
        simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp [denote, evalQ, linPart, gradAt, second, hs]
  | add a b iha ihb =>
      have e : (a.add b).denote x - (((a.add b).evalQ c : ℚ) : ℝ) - (a.add b).linPart c x =
          (a.denote x - ((a.evalQ c : ℚ) : ℝ) - a.linPart c x) +
            (b.denote x - ((b.evalQ c : ℚ) : ℝ) - b.linPart c x) := by
        simp only [denote, evalQ, linPart, gradAt, Rat.cast_add, add_mul,
          Finset.sum_add_distrib]
        ring
      rw [e]
      simp only [second, Rat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add iha ihb)
  | sub a b iha ihb =>
      have e : (a.sub b).denote x - (((a.sub b).evalQ c : ℚ) : ℝ) - (a.sub b).linPart c x =
          (a.denote x - ((a.evalQ c : ℚ) : ℝ) - a.linPart c x) -
            (b.denote x - ((b.evalQ c : ℚ) : ℝ) - b.linPart c x) := by
        simp only [denote, evalQ, linPart, gradAt, Rat.cast_sub, sub_mul,
          Finset.sum_sub_distrib]
        ring
      rw [e]
      simp only [second, Rat.cast_add]
      exact (abs_sub _ _).trans (add_le_add iha ihb)
  | mul a b iha ihb =>
      have hda : |a.denote x - ((a.evalQ c : ℚ) : ℝ)| ≤ (((a.second c r).1.2 : ℚ) : ℝ) := by
        have h := a.range_sound hx
        rw [Ball.Mem, range_center] at h
        rwa [second_fst]
      have hdb : |b.denote x - ((b.evalQ c : ℚ) : ℝ)| ≤ (((b.second c r).1.2 : ℚ) : ℝ) := by
        have h := b.range_sound hx
        rw [Ball.Mem, range_center] at h
        rwa [second_fst]
      have ca : (a.second c r).1.1 = a.evalQ c := by rw [second_fst, range_center]
      have cb : (b.second c r).1.1 = b.evalQ c := by rw [second_fst, range_center]
      have e : (a.mul b).denote x - (((a.mul b).evalQ c : ℚ) : ℝ) - (a.mul b).linPart c x =
          ((a.evalQ c : ℚ) : ℝ) * (b.denote x - ((b.evalQ c : ℚ) : ℝ) - b.linPart c x) +
            ((b.evalQ c : ℚ) : ℝ) * (a.denote x - ((a.evalQ c : ℚ) : ℝ) - a.linPart c x) +
            (a.denote x - ((a.evalQ c : ℚ) : ℝ)) * (b.denote x - ((b.evalQ c : ℚ) : ℝ)) := by
        rw [linPart_mul]
        simp only [denote, evalQ, Rat.cast_mul]
        ring
      rw [e]
      simp only [second, secondMul, Rat.cast_add, Rat.cast_mul, Rat.cast_abs, ca, cb]
      refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ihb (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left iha (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul hda hdb (abs_nonneg _) ((abs_nonneg _).trans hda)

/-- Pointwise sum of two gradient lists. -/
def gradAdd (a b : List ℚ) : List ℚ := List.zipWith (· + ·) a b

/-- Pointwise difference of two gradient lists. -/
def gradSub (a b : List ℚ) : List ℚ := List.zipWith (· - ·) a b

/-- Product rule on gradient lists, given the two center values. -/
def gradMul (u v : ℚ) (a b : List ℚ) : List ℚ := List.zipWith (fun x y => u * y + v * x) a b

/-- One pass computing the enclosure, second-order remainder, and exact center gradient. -/
def jet (c r : Fin n → ℚ) : MExpr n → (Ball × ℚ) × List ℚ
  | .const q => (((q, 0), 0), List.replicate n 0)
  | .var i => (((c i, r i), 0), List.ofFn fun j : Fin n => if i = j then 1 else 0)
  | .add a b =>
      let A := a.jet c r
      let B := b.jet c r
      ((A.1.1.add B.1.1, A.1.2 + B.1.2), gradAdd A.2 B.2)
  | .sub a b =>
      let A := a.jet c r
      let B := b.jet c r
      ((A.1.1.sub B.1.1, A.1.2 + B.1.2), gradSub A.2 B.2)
  | .mul a b =>
      let A := a.jet c r
      let B := b.jet c r
      (secondMul A.1 B.1, gradMul A.1.1.1 B.1.1.1 A.2 B.2)

theorem jet_fst (e : MExpr n) (c r : Fin n → ℚ) : (e.jet c r).1 = e.second c r := by
  induction e with
  | const q => rfl
  | var i => rfl
  | add a b iha ihb => simp [jet, second, iha, ihb]
  | sub a b iha ihb => simp [jet, second, iha, ihb]
  | mul a b iha ihb => simp [jet, second, iha, ihb]

theorem jet_length (e : MExpr n) (c r : Fin n → ℚ) : (e.jet c r).2.length = n := by
  induction e with
  | const q => simp [jet]
  | var i => simp [jet]
  | add a b iha ihb => simp [jet, gradAdd, iha, ihb]
  | sub a b iha ihb => simp [jet, gradSub, iha, ihb]
  | mul a b iha ihb => simp [jet, gradMul, iha, ihb]

theorem getD_zipWith {g : ℚ → ℚ → ℚ} {a b : List ℚ} (ha : a.length = n) (hb : b.length = n)
    (i : Fin n) :
    (List.zipWith g a b).getD i 0 = g (a.getD i 0) (b.getD i 0) := by
  have hia : (i : ℕ) < a.length := ha ▸ i.2
  have hib : (i : ℕ) < b.length := hb ▸ i.2
  simp [List.getD_eq_getElem?_getD, hia, hib]

theorem jet_grad (e : MExpr n) (c r : Fin n → ℚ) (i : Fin n) :
    (e.jet c r).2.getD i 0 = e.gradAt c i := by
  induction e with
  | const q => simp [jet, gradAt, List.getD_eq_getElem?_getD]
  | var j => simp [jet, gradAt, List.getD_eq_getElem?_getD]
  | add a b iha ihb =>
      simp only [jet, gradAdd, gradAt]
      rw [getD_zipWith (jet_length a c r) (jet_length b c r), iha, ihb]
  | sub a b iha ihb =>
      simp only [jet, gradSub, gradAt]
      rw [getD_zipWith (jet_length a c r) (jet_length b c r), iha, ihb]
  | mul a b iha ihb =>
      simp only [jet, gradMul, gradAt]
      rw [getD_zipWith (jet_length a c r) (jet_length b c r), iha, ihb, jet_fst, jet_fst,
        second_fst, second_fst, range_center, range_center]

/-- The first-order radius from a gradient list. -/
def gradRad (G : List ℚ) (r : Fin n → ℚ) : ℚ := (List.ofFn fun i => |G.getD i 0| * r i).sum

/-- The best center enclosure from one jet pass. -/
def center (e : MExpr n) (c r : Fin n → ℚ) : Ball :=
  let J := e.jet c r
  (J.1.1.1, min J.1.1.2 (gradRad J.2 r + J.1.2))

theorem center_sound (e : MExpr n) {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : InBox c r x) :
    (e.center c r).Mem (e.denote x) := by
  have hv : (e.jet c r).1.1.1 = e.evalQ c := by rw [jet_fst, second_fst, range_center]
  have hnat : |e.denote x - ((e.evalQ c : ℚ) : ℝ)| ≤ (((e.jet c r).1.1.2 : ℚ) : ℝ) := by
    have h := e.range_sound hx
    rw [Ball.Mem, range_center] at h
    rwa [jet_fst, second_fst]
  have hlin : |e.linPart c x| ≤ ((gradRad (e.jet c r).2 r : ℚ) : ℝ) := by
    simp only [gradRad, linPart, jet_grad]
    rw [Rat.cast_list_sum, List.map_ofFn]
    simp only [Function.comp_def, Rat.cast_mul, Rat.cast_abs, List.sum_ofFn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
  have hsec := e.second_sound hx
  have hR : (e.second c r).2 = (e.jet c r).1.2 := by rw [jet_fst]
  rw [hR] at hsec
  simp only [center, Ball.Mem, hv, Rat.cast_min, Rat.cast_add]
  refine le_min hnat ?_
  have e' : e.denote x - ((e.evalQ c : ℚ) : ℝ) =
      e.linPart c x + (e.denote x - ((e.evalQ c : ℚ) : ℝ) - e.linPart c x) := by ring
  rw [e']
  exact (abs_add_le _ _).trans (add_le_add hlin hsec)

end MExpr

/-! ### Symmetry of a cell -/

theorem reflect_mem_cell {c r : Fin n → ℚ} {x : Fin n → ℝ} :
    (fun i => 2 * (c i : ℝ)) - x ∈ cell c r ↔ x ∈ cell c r := by
  simp only [mem_cell, InBox, Pi.sub_apply]
  refine forall_congr' fun i => ?_
  have e : 2 * (c i : ℝ) - x i - c i = -(x i - c i) := by ring
  rw [e, abs_neg]

/-- A coordinate's offset from the center integrates to zero over the cell. -/
theorem integral_offset_cell (c r : Fin n → ℚ) (i : Fin n) :
    ∫ x in cell c r, (x i - (c i : ℝ)) = 0 := by
  classical
  let F : (Fin n → ℝ) → ℝ := (cell c r).indicator fun x => x i - (c i : ℝ)
  have hrefl : ∀ x, F ((fun i => 2 * (c i : ℝ)) - x) = -F x := by
    intro x
    by_cases hx : x ∈ cell c r
    · have hx' := reflect_mem_cell.mpr hx
      simp only [F, indicator_of_mem hx, indicator_of_mem hx', Pi.sub_apply]
      ring
    · have hx' : (fun i => 2 * (c i : ℝ)) - x ∉ cell c r := fun h => hx (reflect_mem_cell.mp h)
      simp only [F, indicator_of_notMem hx, indicator_of_notMem hx', neg_zero]
  have hs := integral_sub_left_eq_self F (volume : Measure (Fin n → ℝ))
    (fun i => 2 * (c i : ℝ))
  simp only [hrefl, integral_neg] at hs
  have hF : ∫ x, F x = ∫ x in cell c r, (x i - (c i : ℝ)) :=
    integral_indicator measurableSet_Icc
  rw [← hF]
  linarith

theorem integrableOn_offset (c r : Fin n → ℚ) (i : Fin n) :
    IntegrableOn (fun x : Fin n → ℝ => x i - (c i : ℝ)) (cell c r) volume :=
  ((continuous_apply i).sub continuous_const).continuousOn.integrableOn_compact isCompact_Icc

/-- The linear part of `e` integrates to zero over the cell. -/
theorem integral_linear_cell (e : MExpr n) (c r : Fin n → ℚ) :
    ∫ x in cell c r, e.linPart c x = 0 := by
  simp only [MExpr.linPart]
  rw [integral_finsetSum _ fun i _ => (integrableOn_offset c r i).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_offset_cell, mul_zero]

theorem integrableOn_linPart (e : MExpr n) (c r : Fin n → ℚ) :
    IntegrableOn (e.linPart c) (cell c r) volume := by
  unfold MExpr.linPart
  exact integrable_finsetSum _ fun i _ => (integrableOn_offset c r i).const_mul _

/-- One cell's second-order integral enclosure. -/
def cellInt (e : MExpr n) (c r : Fin n → ℚ) : ℚ × ℚ :=
  let R := e.rem2 c r
  let v := e.evalQ c
  (cellVol r * (v - R), cellVol r * (v + R))

theorem cellInt_sound (e : MExpr n) {c r : Fin n → ℚ} (hr : ∀ i, 0 ≤ r i) :
    (((cellInt e c r).1 : ℚ) : ℝ) ≤ ∫ x in cell c r, e.denote x ∧
      ∫ x in cell c r, e.denote x ≤ (((cellInt e c r).2 : ℚ) : ℝ) := by
  have hfin : volume (cell c r) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hconst : ∀ a : ℝ, IntegrableOn (fun _ => a) (cell c r) volume :=
    fun a => integrableOn_const hfin
  have hL := integrableOn_linPart e c r
  have hint : ∀ a : ℝ, ∫ x in cell c r, (a + e.linPart c x) = (cellVol r : ℝ) * a := by
    intro a
    rw [integral_add (hconst a) hL, integral_linear_cell, setIntegral_const, measure_cell hr,
      smul_eq_mul, add_zero]
  have hpt : ∀ x ∈ cell c r,
      |e.denote x - ((e.evalQ c : ℚ) : ℝ) - e.linPart c x| ≤ ((e.rem2 c r : ℚ) : ℝ) :=
    fun x hx => e.second_sound (mem_cell.mp hx)
  constructor
  · have h := setIntegral_mono_on ((hconst (((e.evalQ c : ℚ) : ℝ) - (e.rem2 c r : ℚ))).add hL)
      (integrableOn_cell e c r) measurableSet_Icc fun x hx => by
        have := (abs_le.mp (hpt x hx)).1
        simp only [Pi.add_apply]
        linarith
    have h' : ∫ x in cell c r, (((e.evalQ c : ℚ) : ℝ) - (e.rem2 c r : ℚ) + e.linPart c x) ≤
        ∫ x in cell c r, e.denote x := h
    rw [hint] at h'
    simpa [cellInt] using h'
  · have h := setIntegral_mono_on (integrableOn_cell e c r)
      ((hconst (((e.evalQ c : ℚ) : ℝ) + (e.rem2 c r : ℚ))).add hL) measurableSet_Icc
      fun x hx => by
        have := (abs_le.mp (hpt x hx)).2
        simp only [Pi.add_apply]
        linarith
    have h' : ∫ x in cell c r, e.denote x ≤
        ∫ x in cell c r, (((e.evalQ c : ℚ) : ℝ) + (e.rem2 c r : ℚ) + e.linPart c x) := h
    rw [hint] at h'
    simpa [cellInt] using h'

/-- The axis whose bisection leaves the smallest total remainder. -/
def splitAxis (e : MExpr n) (c r : Fin n → ℚ) : Option (Fin n) :=
  let score (i : Fin n) : ℚ :=
    e.rem2 (leftCenter c r i) (halfRadius r i) + e.rem2 (rightCenter c r i) (halfRadius r i)
  ((List.finRange n).foldl
    (fun (best : Option (Fin n × ℚ)) i =>
      let s := score i
      match best with
      | none => some (i, s)
      | some (j, t) => if s < t then some (i, s) else some (j, t))
    none).map Prod.fst

/-- Certified second-order enclosure of `∫ x in cell c r, e x`. A cell stops splitting once its
pointwise remainder interval has width at most `tol`. -/
def integrate (e : MExpr n) (tol : ℚ) : ℕ → (Fin n → ℚ) → (Fin n → ℚ) → ℚ × ℚ
  | 0, c, r => cellInt e c r
  | k + 1, c, r =>
      if 2 * e.rem2 c r ≤ tol then cellInt e c r
      else
        match splitAxis e c r with
        | none => cellInt e c r
        | some i =>
            let L := integrate e tol k (leftCenter c r i) (halfRadius r i)
            let R := integrate e tol k (rightCenter c r i) (halfRadius r i)
            (L.1 + R.1, L.2 + R.2)

theorem integrate_sound (e : MExpr n) (tol : ℚ) (k : ℕ) {c r : Fin n → ℚ}
    (hr : ∀ i, 0 ≤ r i) :
    (((integrate e tol k c r).1 : ℚ) : ℝ) ≤ ∫ x in cell c r, e.denote x ∧
      ∫ x in cell c r, e.denote x ≤ (((integrate e tol k c r).2 : ℚ) : ℝ) := by
  induction k generalizing c r with
  | zero => simpa [integrate] using cellInt_sound e hr
  | succ k ih =>
      rw [integrate]
      split_ifs with htol
      · exact cellInt_sound e hr
      · cases hax : splitAxis e c r with
        | none => simpa using cellInt_sound e hr
        | some i =>
            have hL := ih (c := leftCenter c r i) (halfRadius_nonneg hr i)
            have hR := ih (c := rightCenter c r i) (halfRadius_nonneg hr i)
            rw [integral_cell_split e hr i]
            simp only [Rat.cast_add]
            exact ⟨add_le_add hL.1 hR.1, add_le_add hL.2 hR.2⟩

/-- Check that a second-order enclosure lies in `[lo, hi]`. -/
def checkIntegral (e : MExpr n) (tol : ℚ) (k : ℕ) (c r : Fin n → ℚ) (lo hi : ℚ) : Bool :=
  let I := integrate e tol k c r
  decide (lo ≤ I.1) && decide (I.2 ≤ hi)

theorem checkIntegral_sound {e : MExpr n} {tol : ℚ} {k : ℕ} {c r : Fin n → ℚ} {lo hi : ℚ}
    (hr : ∀ i, 0 ≤ r i) (h : checkIntegral e tol k c r lo hi = true) :
    (lo : ℝ) ≤ ∫ x in cell c r, e.denote x ∧ ∫ x in cell c r, e.denote x ≤ (hi : ℝ) := by
  simp only [checkIntegral, Bool.and_eq_true, decide_eq_true_eq] at h
  have hI := integrate_sound e tol k (c := c) (r := r) hr
  exact ⟨(Rat.cast_le (K := ℝ).mpr h.1).trans hI.1, hI.2.trans (Rat.cast_le (K := ℝ).mpr h.2)⟩

/-! ### Example -/

/-- `∫_{[0, 1]³} x y z = 1/8`, enclosed to within `±0.015` using at most 128 cells. -/
theorem integral_xyz_tight :
    (11 / 100 : ℝ) ≤ ∫ x in cell (fun _ : Fin 3 => (1 / 2 : ℚ)) (fun _ => 1 / 2),
        x 0 * x 1 * x 2 ∧
      ∫ x in cell (fun _ : Fin 3 => (1 / 2 : ℚ)) (fun _ => 1 / 2), x 0 * x 1 * x 2 ≤
        (14 / 100 : ℝ) := by
  let e : MExpr 3 := .mul (.mul (.var 0) (.var 1)) (.var 2)
  have hc : checkIntegral e 0 7 (fun _ => 1 / 2) (fun _ => 1 / 2) (11 / 100) (14 / 100) = true := by
    decide +kernel
  have h := checkIntegral_sound (fun _ => by norm_num) hc
  norm_num [e, MExpr.denote] at h ⊢
  exact h

end Smooth.Multi
