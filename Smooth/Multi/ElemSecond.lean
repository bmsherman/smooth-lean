module

public import Smooth.Multi.ElemIntegral

@[expose] public section

/-!
# Second-Order Elementary Integrals (`Smooth.Multi.ElemSecond`)

A cell integral of `e : FExpr n` accurate to second order. On a cell with center `c`, the mean value
theorem gives `e x - e c = ∑ i, gᵢ (x i - c i)` with each `gᵢ` a partial derivative at a point of
the cell. Writing `gᵢ = mᵢ + δᵢ` with `|δᵢ| ≤ ρᵢ`, the `mᵢ` terms integrate to zero over the
symmetric cell, and the rest is at most `∑ ρᵢ rᵢ`. Since `ρᵢ` shrinks with the cell, the error per
unit volume is quadratic in the cell size, where `Smooth.Multi.ElemIntegral` is linear.

Partial derivatives are symbolic (`FExpr.diff`). They are valid where every denominator is nonzero,
which `defOk` checks on the whole cell with interval enclosures.
-/

namespace Smooth.Multi

open MeasureTheory Set Smooth Smooth.SInterval

variable {n : ℕ}

namespace FExpr

/-- The symbolic partial derivative along coordinate `i`. -/
def diff (i : Fin n) : FExpr n → FExpr n
  | .const _ => .const 0
  | .var j => .const (if j = i then 1 else 0)
  | .neg a => .neg (diff i a)
  | .add a b => .add (diff i a) (diff i b)
  | .sub a b => .sub (diff i a) (diff i b)
  | .mul a b => .add (.mul (diff i a) b) (.mul a (diff i b))
  | .div a b => .div (.sub (.mul (diff i a) b) (.mul a (diff i b))) (.mul b b)
  | .pow _ 0 => .const 0
  | .pow a (k + 1) => .mul (.mul (.const (k + 1)) (.pow a k)) (diff i a)
  | .sin a => .mul (.cos a) (diff i a)
  | .cos a => .neg (.mul (.sin a) (diff i a))
  | .exp a => .mul (.exp a) (diff i a)
  | .log a => .div (diff i a) a

/-- Every denominator of `e` is nonzero at `x`. -/
def Defined (x : Fin n → ℝ) : FExpr n → Prop
  | .const _ | .var _ => True
  | .neg a | .pow a _ | .sin a | .cos a | .exp a => Defined x a
  | .add a b | .sub a b | .mul a b => Defined x a ∧ Defined x b
  | .div a b => Defined x a ∧ Defined x b ∧ b.denote x ≠ 0
  | .log a => Defined x a ∧ a.denote x ≠ 0

/-- The chain rule along the line `t ↦ x₀ + t v`. -/
theorem hasDerivAt_line (e : FExpr n) (x₀ v : Fin n → ℝ) (t : ℝ)
    (hd : Defined (x₀ + t • v) e) :
    HasDerivAt (fun s => e.denote (x₀ + s • v))
      (∑ i, (diff i e).denote (x₀ + t • v) * v i) t := by
  induction e with
  | const q => simpa [denote, diff] using hasDerivAt_const t (q : ℝ)
  | var j =>
      have h : HasDerivAt (fun s => x₀ j + s * v j) (v j) t := by
        simpa using ((hasDerivAt_id t).mul_const (v j)).const_add (x₀ j)
      have hs : ∑ i, (((if j = i then 1 else 0 : ℚ)) : ℝ) * v i = v j := by
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp
      simpa only [denote, diff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs] using h
  | neg a ih =>
      refine (ih hd).neg.congr_deriv ?_
      simp only [denote, diff, neg_mul, Finset.sum_neg_distrib]
  | add a b iha ihb =>
      refine (iha hd.1).add (ihb hd.2) |>.congr_deriv ?_
      simp only [denote, diff, add_mul, Finset.sum_add_distrib]
  | sub a b iha ihb =>
      refine (iha hd.1).sub (ihb hd.2) |>.congr_deriv ?_
      simp only [denote, diff, sub_mul, Finset.sum_sub_distrib]
  | mul a b iha ihb =>
      refine (iha hd.1).mul (ihb hd.2) |>.congr_deriv ?_
      simp only [denote, diff, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
        (Finset.sum_congr rfl fun i _ => by ring)
  | div a b iha ihb =>
      obtain ⟨ha, hb, hne⟩ := hd
      refine (iha ha).div (ihb hb) hne |>.congr_deriv ?_
      simp only [denote, diff]
      symm
      calc ∑ i, ((diff i a).denote (x₀ + t • v) * b.denote (x₀ + t • v) -
              a.denote (x₀ + t • v) * (diff i b).denote (x₀ + t • v)) /
              (b.denote (x₀ + t • v) * b.denote (x₀ + t • v)) * v i
          = ∑ i, ((diff i a).denote (x₀ + t • v) * v i * b.denote (x₀ + t • v) -
              a.denote (x₀ + t • v) * ((diff i b).denote (x₀ + t • v) * v i)) /
              b.denote (x₀ + t • v) ^ 2 := Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  | pow a k ih =>
      cases k with
      | zero => simpa [denote, diff] using hasDerivAt_const t (1 : ℝ)
      | succ k =>
          refine (ih hd).pow (k + 1) |>.congr_deriv ?_
          simp only [denote, diff, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast
          ring
  | sin a ih =>
      refine (ih hd).sin.congr_deriv ?_
      simp only [denote, diff, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  | cos a ih =>
      refine (ih hd).cos.congr_deriv ?_
      simp only [denote, diff, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  | exp a ih =>
      refine (ih hd).exp.congr_deriv ?_
      simp only [denote, diff, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  | log a ih =>
      refine (ih hd.1).log hd.2 |>.congr_deriv ?_
      simp only [denote, diff, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring

end FExpr

/-! ### Checking definedness on a cell -/

/-- Whether an interval excludes zero. -/
def nonzeroI (I : SInterval) : Bool := I.isPos || I.isNeg

theorem ne_zero_of_nonzeroI {p : ℕ} {I : SInterval} {x : ℝ} (h : nonzeroI I = true)
    (hx : SInterval.mem p x I) : x ≠ 0 := by
  simp only [nonzeroI, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (pos_of_isPos h hx).ne'
  · exact (neg_of_isNeg h hx).ne

/-- Checks that every denominator of `e` stays away from zero on the box `B`. -/
def defOk (p terms : ℕ) (B : Fin n → SInterval) : FExpr n → Bool
  | .const _ | .var _ => true
  | .neg a | .pow a _ | .sin a | .cos a | .exp a => defOk p terms B a
  | .add a b | .sub a b | .mul a b => defOk p terms B a && defOk p terms B b
  | .div a b => defOk p terms B a && defOk p terms B b && nonzeroI (b.eval p terms B)
  | .log a => defOk p terms B a && nonzeroI (a.eval p terms B)

theorem defined_of_defOk {p terms : ℕ} {B : Fin n → SInterval} {x : Fin n → ℝ}
    (hx : ∀ i, SInterval.mem p (x i) (B i)) :
    ∀ {e : FExpr n}, defOk p terms B e = true → FExpr.Defined x e
  | .const _, _ | .var _, _ => trivial
  | .neg a, h | .pow a _, h | .sin a, h | .cos a, h | .exp a, h =>
      defined_of_defOk hx (e := a) h
  | .add a b, h | .sub a b, h | .mul a b, h => by
      simp only [defOk, Bool.and_eq_true] at h
      exact ⟨defined_of_defOk hx h.1, defined_of_defOk hx h.2⟩
  | .div a b, h => by
      simp only [defOk, Bool.and_eq_true] at h
      exact ⟨defined_of_defOk hx h.1.1, defined_of_defOk hx h.1.2,
        ne_zero_of_nonzeroI h.2 (b.eval_sound hx)⟩
  | .log a, h => by
      simp only [defOk, Bool.and_eq_true] at h
      exact ⟨defined_of_defOk hx h.1, ne_zero_of_nonzeroI h.2 (a.eval_sound hx)⟩

/-! ### The mean value bound -/

/-- The real center of a cell. -/
noncomputable def ctr (c : Fin n → ℚ) : Fin n → ℝ := fun i => (c i : ℝ)

theorem segment_mem {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : x ∈ cell c r) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ctr c + t • (x - ctr c) ∈ cell c r := by
  rw [mem_cell] at hx ⊢
  intro i
  have h := hx i
  simp only [ctr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left,
    abs_mul, abs_of_nonneg ht.1] at h ⊢
  calc t * |x i - (c i : ℝ)| ≤ 1 * |x i - (c i : ℝ)| :=
        mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h

/-- A first-order expansion with an interval-bounded gradient. -/
theorem mean_value_bound {e : FExpr n} {c r : Fin n → ℚ} {lo hi : Fin n → ℚ}
    (hdef : ∀ y ∈ cell c r, FExpr.Defined y e)
    (hg : ∀ i, ∀ y ∈ cell c r, (lo i : ℝ) ≤ (FExpr.diff i e).denote y ∧
      (FExpr.diff i e).denote y ≤ (hi i : ℝ))
    {x : Fin n → ℝ} (hx : x ∈ cell c r) :
    |e.denote x - e.denote (ctr c) -
        ∑ i, (((lo i + hi i) / 2 : ℚ) : ℝ) * (x i - (c i : ℝ))| ≤
      ∑ i, (((hi i - lo i) / 2 : ℚ) : ℝ) * (r i : ℝ) := by
  set v : Fin n → ℝ := x - ctr c with hv
  let φ : ℝ → ℝ := fun s => e.denote (ctr c + s • v)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ
      (∑ i, (FExpr.diff i e).denote (ctr c + t • v) * v i) t :=
    fun t ht => FExpr.hasDerivAt_line e (ctr c) v t (hdef _ (segment_mem hx ht))
  obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t => ∑ i, (FExpr.diff i e).denote (ctr c + t • v) * v i) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have h1 : φ 1 = e.denote x := by simp [φ, hv]
  have h0 : φ 0 = e.denote (ctr c) := by simp [φ]
  rw [h1, h0, sub_zero, div_one] at hslope
  have hξ := segment_mem hx (Ioo_subset_Icc_self hτ)
  rw [← hslope, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hgi := hg i _ hξ
  have hvi : |v i| ≤ (r i : ℝ) := by
    have := (mem_cell.mp hx) i
    simpa [hv, ctr] using this
  have hgi' : |(FExpr.diff i e).denote (ctr c + τ • v) - (((lo i + hi i) / 2 : ℚ) : ℝ)| ≤
      (((hi i - lo i) / 2 : ℚ) : ℝ) := by
    rw [abs_le]
    push_cast
    constructor <;> linarith [hgi.1, hgi.2]
  have hρ : (0 : ℝ) ≤ (((hi i - lo i) / 2 : ℚ) : ℝ) := (abs_nonneg _).trans hgi'
  have hxi : x i - (c i : ℝ) = v i := by simp [hv, ctr]
  rw [hxi, ← sub_mul, abs_mul]
  exact mul_le_mul hgi' hvi (abs_nonneg _) hρ

/-! ### One cell -/

/-- Bounds on the `i`th partial derivative over a cell. -/
def gradI (e : FExpr n) (p terms : ℕ) (c r : Fin n → ℚ) (i : Fin n) : Option (ℚ × ℚ) :=
  finBounds p ((FExpr.diff i e).eval p terms (cellI p c r))

def collectGrad (diffs : Fin n → FExpr n) (p terms : ℕ) (B : Fin n → SInterval)
    (r : Fin n → ℚ) : List (Fin n) → Option ℚ
  | [] => some 0
  | i :: rest =>
      match finBounds p ((diffs i).eval p terms B) with
      | none => none
      | some g =>
          match collectGrad diffs p terms B r rest with
          | none => none
          | some acc => some ((g.2 - g.1) / 2 * r i + acc)

private theorem collectGrad_sound {diffs : Fin n → FExpr n} {p terms : ℕ}
    {B : Fin n → SInterval} {r : Fin n → ℚ} {l : List (Fin n)} {R : ℚ}
    (h : collectGrad diffs p terms B r l = some R) :
    ∃ G : Fin n → ℚ × ℚ,
      (∀ i ∈ l, finBounds p ((diffs i).eval p terms B) = some (G i)) ∧
      R = (l.map fun i => ((G i).2 - (G i).1) / 2 * r i).sum := by
  induction l generalizing R with
  | nil =>
      simp only [collectGrad, Option.some.injEq] at h
      exact ⟨fun _ => (0, 0), fun _ hi => (List.not_mem_nil hi).elim, by simp [← h]⟩
  | cons i rest ih =>
      unfold collectGrad at h
      cases hg : finBounds p ((diffs i).eval p terms B) with
      | none => simp [hg] at h
      | some g =>
          simp only [hg] at h
          cases hrest : collectGrad diffs p terms B r rest with
          | none => simp [hrest] at h
          | some acc =>
              simp only [hrest, Option.some.injEq] at h
              obtain ⟨G, hG, hacc⟩ := ih hrest
              by_cases hmem : i ∈ rest
              · have hgi : G i = g := by
                  have h1 := hG i hmem
                  rw [hg, Option.some.injEq] at h1
                  exact h1.symm
                refine ⟨G, ?_, ?_⟩
                · intro j hj
                  rcases List.mem_cons.mp hj with rfl | hj'
                  · rwa [hgi]
                  · exact hG j hj'
                · simp [← h, hacc, hgi]
              · let G' : Fin n → ℚ × ℚ := fun j => if j = i then g else G j
                refine ⟨G', ?_, ?_⟩
                · intro j hj
                  rcases List.mem_cons.mp hj with rfl | hj'
                  · simp [G', hg]
                  · have hne : j ≠ i := fun heq => hmem (heq ▸ hj')
                    simp [G', hne, hG j hj']
                · have hmap : rest.map (fun j => ((G' j).2 - (G' j).1) / 2 * r j) =
                      rest.map (fun j => ((G j).2 - (G j).1) / 2 * r j) := by
                    refine List.map_congr_left fun j hj => ?_
                    have hne : j ≠ i := fun heq => hmem (heq ▸ hj)
                    simp [G', hne]
                  simp [← h, hacc, hmap, G']

/-- A second-order enclosure of `∫ x in cell c r, e x`, using precomputed partial derivatives. -/
def cellInt2With (e : FExpr n) (diffs : Fin n → FExpr n) (p terms : ℕ) (c r : Fin n → ℚ) :
    Option (ℚ × ℚ) :=
  let B := cellI p c r
  if defOk p terms B e then
    match collectGrad diffs p terms B r (List.finRange n) with
    | none => none
    | some R =>
        match finBounds p (e.eval p terms (cellI p c fun _ => 0)) with
        | some (a, b) => some (cellVol r * (a - R), cellVol r * (b + R))
        | none => none
  else none

/-- A second-order enclosure of `∫ x in cell c r, e x`. -/
def cellInt2 (e : FExpr n) (p terms : ℕ) (c r : Fin n → ℚ) : Option (ℚ × ℚ) :=
  cellInt2With e (fun i => FExpr.diff i e) p terms c r

theorem integral_affine_cell (c r : Fin n → ℚ) (m : Fin n → ℝ) :
    ∫ x in cell c r, ∑ i, m i * (x i - (c i : ℝ)) = 0 := by
  rw [integral_finsetSum _ fun i _ => (integrableOn_offset c r i).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_offset_cell, mul_zero]

theorem integrableOn_affine (c r : Fin n → ℚ) (m : Fin n → ℝ) :
    IntegrableOn (fun x : Fin n → ℝ => ∑ i, m i * (x i - (c i : ℝ))) (cell c r) volume :=
  integrable_finsetSum _ fun i _ => (integrableOn_offset c r i).const_mul _

theorem cellInt2With_sound {e : FExpr n} {diffs : Fin n → FExpr n}
    (hdiffs : ∀ i, diffs i = FExpr.diff i e) {p terms : ℕ} {c r : Fin n → ℚ} (hr : ∀ i, 0 ≤ r i)
    {a b : ℚ} (h : cellInt2With e diffs p terms c r = some (a, b)) : IntBound e c r a b := by
  unfold cellInt2With at h
  dsimp only at h
  split_ifs at h with hdefok
  · cases hcol : collectGrad diffs p terms (cellI p c r) r (List.finRange n) with
    | none => simp [hcol] at h
    | some R =>
      simp only [hcol] at h
      cases hc : finBounds p (e.eval p terms (cellI p c fun _ => 0)) with
      | none => simp [hc] at h
      | some ab =>
        obtain ⟨a₀, b₀⟩ := ab
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨G, hG, hR⟩ := collectGrad_sound hcol
        let lo : Fin n → ℚ := fun i => (G i).1
        let hi : Fin n → ℚ := fun i => (G i).2
        have hgb : ∀ i, ∀ y ∈ cell c r, (lo i : ℝ) ≤ (FExpr.diff i e).denote y ∧
            (FExpr.diff i e).denote y ≤ (hi i : ℝ) := by
          intro i y hy
          have hGi : finBounds p ((FExpr.diff i e).eval p terms (cellI p c r)) = some (lo i, hi i) := by
            simpa [hdiffs i] using hG i (List.mem_finRange i)
          exact finBounds_sound hGi ((FExpr.diff i e).eval_sound fun j => mem_cellI (mem_cell.mp hy) j)
        have hdef : ∀ y ∈ cell c r, FExpr.Defined y e := fun y hy =>
          defined_of_defOk (fun i => mem_cellI (mem_cell.mp hy) i) hdefok
        have hctr : (a₀ : ℝ) ≤ e.denote (ctr c) ∧ e.denote (ctr c) ≤ (b₀ : ℝ) := by
          refine finBounds_sound hc (e.eval_sound fun i => mem_cellI ?_ i)
          intro j
          simp [ctr]
        -- the remainder, as a real number
        let ρ : Fin n → ℝ := fun i => (((hi i - lo i) / 2 : ℚ) : ℝ)
        let m : Fin n → ℝ := fun i => (((lo i + hi i) / 2 : ℚ) : ℝ)
        let Rr : ℝ := ∑ i, ρ i * (r i : ℝ)
        have hpt : ∀ x ∈ cell c r, |e.denote x - e.denote (ctr c) - ∑ i, m i * (x i - (c i : ℝ))| ≤ Rr :=
          fun x hx => mean_value_bound hdef hgb hx
        have hfin : volume (cell c r) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
        have hconst : ∀ q : ℝ, IntegrableOn (fun _ => q) (cell c r) volume :=
          fun q => integrableOn_const hfin
        have hL := integrableOn_affine c r m
        have hvol : ∀ q : ℝ, ∫ x in cell c r, (q + ∑ i, m i * (x i - (c i : ℝ))) =
            (cellVol r : ℝ) * q := by
          intro q
          rw [integral_add (hconst q) hL, integral_affine_cell, setIntegral_const, measure_cell hr,
            smul_eq_mul, add_zero]
        have hint : IntegrableOn e.denote (cell c r) volume := by
          refine Measure.integrableOn_of_bounded
            (M := max |(a₀ : ℝ)| |(b₀ : ℝ)| + Rr + ∑ i, |m i| * (r i : ℝ)) hfin
            e.measurable_denote.aestronglyMeasurable ?_
          refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
          have h₁ := abs_le.mp (hpt x hx)
          have hLx : |∑ i, m i * (x i - (c i : ℝ))| ≤ ∑ i, |m i| * (r i : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((mem_cell.mp hx) i) (abs_nonneg _)
          have hc₁ : |e.denote (ctr c)| ≤ max |(a₀ : ℝ)| |(b₀ : ℝ)| := by
            rw [abs_le]
            constructor
            · linarith [neg_abs_le (a₀ : ℝ), le_max_left |(a₀ : ℝ)| |(b₀ : ℝ)|, hctr.1]
            · linarith [le_abs_self (b₀ : ℝ), le_max_right |(a₀ : ℝ)| |(b₀ : ℝ)|, hctr.2]
          rw [Real.norm_eq_abs, abs_le]
          have := abs_le.mp hLx
          have := abs_le.mp hc₁
          constructor <;> linarith
        refine ⟨hint, ?_, ?_⟩
        · have h₁ := setIntegral_mono_on ((hconst ((a₀ : ℝ) - Rr)).add hL) hint measurableSet_Icc
            fun x hx => by
              have := (abs_le.mp (hpt x hx)).1
              simp only [Pi.add_apply]
              linarith [hctr.1]
          have h₁' : ∫ x in cell c r, ((a₀ : ℝ) - Rr + ∑ i, m i * (x i - (c i : ℝ))) ≤
              ∫ x in cell c r, e.denote x := h₁
          rw [hvol] at h₁'
          rw [hR]
          simp only [← Fin.sum_univ_def]
          simp only [Rr, ρ, lo, hi] at h₁'
          push_cast at h₁' ⊢
          linarith
        · have h₂ := setIntegral_mono_on hint ((hconst ((b₀ : ℝ) + Rr)).add hL) measurableSet_Icc
            fun x hx => by
              have := (abs_le.mp (hpt x hx)).2
              simp only [Pi.add_apply]
              linarith [hctr.2]
          have h₂' : ∫ x in cell c r, e.denote x ≤
              ∫ x in cell c r, ((b₀ : ℝ) + Rr + ∑ i, m i * (x i - (c i : ℝ))) := h₂
          rw [hvol] at h₂'
          rw [hR]
          simp only [← Fin.sum_univ_def]
          simp only [Rr, ρ, lo, hi] at h₂'
          push_cast at h₂' ⊢
          linarith

theorem cellInt2_sound {e : FExpr n} {p terms : ℕ} {c r : Fin n → ℚ} (hr : ∀ i, 0 ≤ r i)
    {a b : ℚ} (h : cellInt2 e p terms c r = some (a, b)) : IntBound e c r a b :=
  cellInt2With_sound (fun _ => rfl) hr h

/-- The second-order enclosure, or the first-order one where that fails. -/
def cellBestWith (e : FExpr n) (diffs : Fin n → FExpr n) (p terms : ℕ) (c r : Fin n → ℚ) :
    Option (ℚ × ℚ) :=
  match cellInt2With e diffs p terms c r with
  | some ab => some ab
  | none => cellIntF e p terms c r

theorem cellBestWith_sound {e : FExpr n} {diffs : Fin n → FExpr n}
    (hdiffs : ∀ i, diffs i = FExpr.diff i e) {p terms : ℕ} {c r : Fin n → ℚ} (hr : ∀ i, 0 ≤ r i)
    {a b : ℚ} (h : cellBestWith e diffs p terms c r = some (a, b)) : IntBound e c r a b := by
  unfold cellBestWith at h
  cases h2 : cellInt2With e diffs p terms c r with
  | some ab =>
      rw [h2] at h
      cases h
      exact cellInt2With_sound hdiffs hr h2
  | none =>
      rw [h2] at h
      exact cellIntF_sound hr h

/-- The second-order enclosure, or the first-order one where that fails. -/
def cellBest (e : FExpr n) (p terms : ℕ) (c r : Fin n → ℚ) : Option (ℚ × ℚ) :=
  cellBestWith e (fun i => FExpr.diff i e) p terms c r

theorem cellBest_sound {e : FExpr n} {p terms : ℕ} {c r : Fin n → ℚ} (hr : ∀ i, 0 ≤ r i)
    {a b : ℚ} (h : cellBest e p terms c r = some (a, b)) : IntBound e c r a b :=
  cellBestWith_sound (fun _ => rfl) hr h

/-- Second-order enclosure of `∫ x in cell c r, e x`, splitting until each cell's enclosure is at
most `tol` wide. Precomputes the symbolic partial derivatives once. -/
def integrate2F (e : FExpr n) (p terms : ℕ) (tol : ℚ) :
    ℕ → (Fin n → ℚ) → (Fin n → ℚ) → Option (ℚ × ℚ) :=
  let diffList := List.ofFn fun i : Fin n => FExpr.diff i e
  let diffs : Fin n → FExpr n := fun i => diffList.getD i.val (.const 0)
  integrateCells (cellBestWith e diffs p terms) (fun _ _ C => narrow tol C) (fun _ r => widestAxis r)

theorem integrate2F_sound {e : FExpr n} {p terms : ℕ} {tol : ℚ} (k : ℕ) :
    ∀ {c r : Fin n → ℚ}, (∀ i, 0 ≤ r i) → ∀ {a b : ℚ},
      integrate2F e p terms tol k c r = some (a, b) → IntBound e c r a b := by
  intro c r hr a b h
  refine integrateCells_sound (B := IntBound e)
    (fun hr h => cellBestWith_sound (fun i => by simp [List.getD_eq_getElem?_getD]) hr h)
    (fun hr i hL hR => intBound_split hr i hL hR) k hr h

/-- Checks that the second-order enclosure of `∫ x in cell c r, e x` lies in `[lo, hi]`. -/
def checkIntegral2F (e : FExpr n) (p terms : ℕ) (tol : ℚ) (k : ℕ) (c r : Fin n → ℚ)
    (lo hi : ℚ) : Bool :=
  enclosedIn lo hi (integrate2F e p terms tol k c r)

theorem checkIntegral2F_sound {e : FExpr n} {p terms : ℕ} {tol : ℚ} {k : ℕ} {c r : Fin n → ℚ}
    {lo hi : ℚ} (hr : ∀ i, 0 ≤ r i) (h : checkIntegral2F e p terms tol k c r lo hi = true) :
    IntegrableOn e.denote (cell c r) volume ∧ (lo : ℝ) ≤ ∫ x in cell c r, e.denote x ∧
      ∫ x in cell c r, e.denote x ≤ (hi : ℝ) :=
  intBound_of_enclosedIn h (integrate2F_sound k hr)

/-! ### Examples -/

/-- `∫₀¹ exp(-x²) ≈ 0.746824`, enclosed in `[0.7467, 0.7469]`. The first-order enclosure at the
same depth is about 70 times wider. -/
theorem integral_gaussian_tight :
    (7467 / 10000 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) ∧
      ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) ≤ 7469 / 10000 := by
  let e : FExpr 1 := .exp (.neg (.pow (.var 0) 2))
  have hc : checkIntegral2F e 40 14 0 7 (fun _ => 1 / 2) (fun _ => 1 / 2) (7467 / 10000)
      (7469 / 10000) = true := by
    decide +kernel
  obtain ⟨_, h₁, h₂⟩ := checkIntegral2F_sound (fun _ => by norm_num) hc
  have hI := integral_cell_one (fun t => Real.exp (-t ^ 2)) (1 / 2) (1 / 2) (by norm_num)
  simp only [e, FExpr.denote] at h₁ h₂
  rw [hI] at h₁ h₂
  norm_num at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

/-- `∫_{[0,1]²} sin(x y) ≈ 0.2398`, enclosed in `[0.239, 0.241]`. -/
theorem integral_sin_xy_tight :
    (239 / 1000 : ℝ) ≤ ∫ x in cell (fun _ : Fin 2 => (1 / 2 : ℚ)) (fun _ => 1 / 2),
        Real.sin (x 0 * x 1) ∧
      ∫ x in cell (fun _ : Fin 2 => (1 / 2 : ℚ)) (fun _ => 1 / 2), Real.sin (x 0 * x 1) ≤
        (241 / 1000 : ℝ) := by
  let e : FExpr 2 := .sin (.mul (.var 0) (.var 1))
  have hc : checkIntegral2F e 40 14 0 10 (fun _ => 1 / 2) (fun _ => 1 / 2) (239 / 1000)
      (241 / 1000) = true := by
    decide +kernel
  obtain ⟨_, h₁, h₂⟩ := checkIntegral2F_sound (fun _ => by norm_num) hc
  norm_num [e, FExpr.denote] at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

end Smooth.Multi
