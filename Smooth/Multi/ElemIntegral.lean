module

public import Smooth.Multi.Elementary
public import Smooth.Multi.SecondOrder

@[expose] public section

/-!
# Elementary Box Integrals (`Smooth.Multi.ElemIntegral`)

Certified enclosures of `∫ x in cell c r, e x` for `e : FExpr n`, which may use division, `sin`,
`cos`, and `exp`. Each leaf cell multiplies its volume by a finite interval enclosure of `e`. The
enclosures are first order, so they tighten in proportion to the cell width.

A finite enclosure also proves integrability, since `e` is measurable. A cell whose enclosure is
unbounded, for example near a division by zero, is split further. If it never becomes bounded, the
check fails.
-/

namespace Smooth.Multi

open MeasureTheory Set Smooth Smooth.SInterval FloatLib.Numerics.Interval

variable {n : ℕ}

theorem FExpr.measurable_denote (e : FExpr n) : Measurable e.denote := by
  induction e with
  | const q => exact measurable_const
  | var i => exact measurable_pi_apply i
  | neg a ih => exact ih.neg
  | add a b iha ihb => exact iha.add ihb
  | sub a b iha ihb => exact iha.sub ihb
  | mul a b iha ihb => exact iha.mul ihb
  | div a b iha ihb => exact iha.div ihb
  | pow a k ih => exact ih.pow_const k
  | sin a ih => exact Real.measurable_sin.comp ih
  | cos a ih => exact Real.measurable_cos.comp ih
  | exp a ih => exact Real.measurable_exp.comp ih

/-- The rational endpoints of a finite interval. -/
def finBounds (p : ℕ) (I : SInterval) : Option (ℚ × ℚ) :=
  match I.lo, I.hi with
  | .finite a, .finite b => some (BinaryGrid.toRat p a, BinaryGrid.toRat p b)
  | _, _ => none

theorem finBounds_sound {p : ℕ} {I : SInterval} {a b : ℚ} (h : finBounds p I = some (a, b))
    {x : ℝ} (hx : SInterval.mem p x I) : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ) := by
  obtain ⟨lo, hi⟩ := I
  unfold finBounds at h
  cases lo <;> cases hi <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rcases hx with ⟨hlo, hhi⟩
  simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff] at hlo hhi
  simpa [BinaryGrid.cast_toRat] using And.intro hlo hhi

/-- One cell's enclosure: volume times a finite enclosure of `e`. -/
def cellIntF (e : FExpr n) (p terms : ℕ) (c r : Fin n → ℚ) : Option (ℚ × ℚ) :=
  (finBounds p (e.eval p terms (cellI p c r))).map fun b => (cellVol r * b.1, cellVol r * b.2)

/-- Integrability and the integral bounds that a certified enclosure gives. -/
def IntBound (e : FExpr n) (c r : Fin n → ℚ) (a b : ℚ) : Prop :=
  IntegrableOn e.denote (cell c r) volume ∧ (a : ℝ) ≤ ∫ x in cell c r, e.denote x ∧
    ∫ x in cell c r, e.denote x ≤ (b : ℝ)

theorem cellIntF_sound {e : FExpr n} {p terms : ℕ} {c r : Fin n → ℚ} (hr : ∀ i, 0 ≤ r i)
    {a b : ℚ} (h : cellIntF e p terms c r = some (a, b)) : IntBound e c r a b := by
  unfold cellIntF at h
  cases hB : finBounds p (e.eval p terms (cellI p c r)) with
  | none => simp [hB] at h
  | some lu =>
      obtain ⟨l, u⟩ := lu
      simp only [hB, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hpt : ∀ x ∈ cell c r, (l : ℝ) ≤ e.denote x ∧ e.denote x ≤ (u : ℝ) := fun x hx =>
        finBounds_sound hB (e.eval_sound fun i => mem_cellI (mem_cell.mp hx) i)
      have hfin : volume (cell c r) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
      have hint : IntegrableOn e.denote (cell c r) volume := by
        refine Measure.integrableOn_of_bounded (M := max |(l : ℝ)| |(u : ℝ)|) hfin
          e.measurable_denote.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
        obtain ⟨h₁, h₂⟩ := hpt x hx
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · linarith [le_max_left |(l : ℝ)| |(u : ℝ)|, neg_abs_le (l : ℝ)]
        · linarith [le_max_right |(l : ℝ)| |(u : ℝ)|, le_abs_self (u : ℝ)]
      have hconst : ∀ q : ℝ, IntegrableOn (fun _ => q) (cell c r) volume :=
        fun q => integrableOn_const hfin
      have hvol : ∀ q : ℝ, ∫ _ in cell c r, q = (cellVol r : ℝ) * q := by
        intro q
        rw [setIntegral_const, measure_cell hr, smul_eq_mul]
      refine ⟨hint, ?_, ?_⟩
      · have h₁ := setIntegral_mono_on (hconst l) hint measurableSet_Icc fun x hx => (hpt x hx).1
        rw [hvol] at h₁
        simpa using h₁
      · have h₂ := setIntegral_mono_on hint (hconst u) measurableSet_Icc fun x hx => (hpt x hx).2
        rw [hvol] at h₂
        simpa using h₂

theorem intBound_split {e : FExpr n} {c r : Fin n → ℚ} (hr : ∀ i, 0 ≤ r i) (i : Fin n)
    {a b a' b' : ℚ} (hL : IntBound e (leftCenter c r i) (halfRadius r i) a b)
    (hR : IntBound e (rightCenter c r i) (halfRadius r i) a' b') :
    IntBound e c r (a + a') (b + b') := by
  have hsplit : ∫ x in cell c r, e.denote x =
      (∫ x in cell (leftCenter c r i) (halfRadius r i), e.denote x) +
        ∫ x in cell (rightCenter c r i) (halfRadius r i), e.denote x := by
    rw [cell_eq_union hr i]
    exact setIntegral_union₀ (measure_halves_inter i) measurableSet_Icc.nullMeasurableSet hL.1
      hR.1
  refine ⟨?_, ?_, ?_⟩
  · rw [cell_eq_union hr i]
    exact hL.1.union hR.1
  · rw [hsplit]
    push_cast
    exact add_le_add hL.2.1 hR.2.1
  · rw [hsplit]
    push_cast
    exact add_le_add hL.2.2 hR.2.2

/-- Whether a cell's enclosure is finite and at most `tol` wide. -/
def narrow (tol : ℚ) : Option (ℚ × ℚ) → Bool
  | some (a, b) => decide (b - a ≤ tol)
  | none => false

/-- Certified enclosure of `∫ x in cell c r, e x`. A cell stops splitting once its enclosure is
finite and at most `tol` wide. `none` means some cell stayed unbounded. -/
def integrateF (e : FExpr n) (p terms : ℕ) (tol : ℚ) :
    ℕ → (Fin n → ℚ) → (Fin n → ℚ) → Option (ℚ × ℚ)
  | 0, c, r => cellIntF e p terms c r
  | k + 1, c, r =>
      let C := cellIntF e p terms c r
      if narrow tol C then C
      else
        match widestAxis r with
        | none => C
        | some i =>
            match integrateF e p terms tol k (leftCenter c r i) (halfRadius r i),
              integrateF e p terms tol k (rightCenter c r i) (halfRadius r i) with
            | some L, some R => some (L.1 + R.1, L.2 + R.2)
            | _, _ => none

theorem integrateF_sound {e : FExpr n} {p terms : ℕ} {tol : ℚ} (k : ℕ) :
    ∀ {c r : Fin n → ℚ}, (∀ i, 0 ≤ r i) → ∀ {a b : ℚ},
      integrateF e p terms tol k c r = some (a, b) → IntBound e c r a b := by
  induction k with
  | zero => exact fun hr _ _ h => cellIntF_sound hr h
  | succ k ih =>
      intro c r hr a b h
      simp only [integrateF] at h
      split_ifs at h
      · exact cellIntF_sound hr h
      · cases hax : widestAxis r with
        | none =>
            simp only [hax] at h
            exact cellIntF_sound hr h
        | some i =>
            simp only [hax] at h
            cases hL : integrateF e p terms tol k (leftCenter c r i) (halfRadius r i) with
            | none => simp [hL] at h
            | some L =>
                cases hR : integrateF e p terms tol k (rightCenter c r i) (halfRadius r i) with
                | none => simp [hL, hR] at h
                | some R =>
                    simp only [hL, hR, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact intBound_split hr i (ih (halfRadius_nonneg hr i) hL)
                      (ih (halfRadius_nonneg hr i) hR)

/-- Checks that the enclosure of `∫ x in cell c r, e x` lies in `[lo, hi]`. -/
def checkIntegralF (e : FExpr n) (p terms : ℕ) (tol : ℚ) (k : ℕ) (c r : Fin n → ℚ)
    (lo hi : ℚ) : Bool :=
  match integrateF e p terms tol k c r with
  | some (a, b) => decide (lo ≤ a) && decide (b ≤ hi)
  | none => false

theorem checkIntegralF_sound {e : FExpr n} {p terms : ℕ} {tol : ℚ} {k : ℕ} {c r : Fin n → ℚ}
    {lo hi : ℚ} (hr : ∀ i, 0 ≤ r i) (h : checkIntegralF e p terms tol k c r lo hi = true) :
    IntegrableOn e.denote (cell c r) volume ∧ (lo : ℝ) ≤ ∫ x in cell c r, e.denote x ∧
      ∫ x in cell c r, e.denote x ≤ (hi : ℝ) := by
  unfold checkIntegralF at h
  cases hI : integrateF e p terms tol k c r with
  | none => simp [hI] at h
  | some ab =>
      obtain ⟨a, b⟩ := ab
      simp only [hI, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hint, h₁, h₂⟩ := integrateF_sound k hr hI
      exact ⟨hint, (Rat.cast_le.mpr h.1).trans h₁, h₂.trans (Rat.cast_le.mpr h.2)⟩

/-! ### Examples -/

/-- A one-dimensional cell integral is an interval integral. -/
theorem integral_cell_one (f : ℝ → ℝ) (c r : ℚ) (hr : 0 ≤ r) :
    ∫ x in cell (fun _ : Fin 1 => c) (fun _ => r), f (x 0) =
      ∫ t in ((c : ℝ) - r)..((c : ℝ) + r), f t := by
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have he := (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
  have hpre : cell (fun _ : Fin 1 => c) (fun _ => r) =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc ((c : ℝ) - r) ((c : ℝ) + r) := by
    ext x
    simp [cell, Pi.le_def, Fin.forall_fin_one, MeasurableEquiv.funUnique]
  have hr' : (c : ℝ) - r ≤ (c : ℝ) + r := by
    have : (0 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [hpre]
  calc _ = ∫ x in (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc ((c : ℝ) - r) ((c : ℝ) + r),
        f (MeasurableEquiv.funUnique (Fin 1) ℝ x) := rfl
    _ = ∫ t in Icc ((c : ℝ) - r) ((c : ℝ) + r), f t := hmp.setIntegral_preimage_emb he f _
    _ = _ := by rw [intervalIntegral.integral_of_le hr', integral_Icc_eq_integral_Ioc]

/-- `∫₀¹ exp(-x²) ≈ 0.7468`, enclosed in `[0.74, 0.75]`. -/
theorem integral_gaussian :
    (74 / 100 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) ∧
      ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) ≤ 75 / 100 := by
  let e : FExpr 1 := .exp (.neg (.pow (.var 0) 2))
  have hc : checkIntegralF e 24 8 0 7 (fun _ => 1 / 2) (fun _ => 1 / 2) (74 / 100) (75 / 100) =
      true := by
    decide +kernel
  obtain ⟨_, h₁, h₂⟩ := checkIntegralF_sound (fun _ => by norm_num) hc
  have hI := integral_cell_one (fun t => Real.exp (-t ^ 2)) (1 / 2) (1 / 2) (by norm_num)
  simp only [e, FExpr.denote] at h₁ h₂
  rw [hI] at h₁ h₂
  norm_num at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

/-- `∫_{[0,1]²} sin(x y) ≈ 0.2398`, enclosed in `[0.22, 0.26]`. -/
theorem integral_sin_xy :
    (22 / 100 : ℝ) ≤ ∫ x in cell (fun _ : Fin 2 => (1 / 2 : ℚ)) (fun _ => 1 / 2),
        Real.sin (x 0 * x 1) ∧
      ∫ x in cell (fun _ : Fin 2 => (1 / 2 : ℚ)) (fun _ => 1 / 2), Real.sin (x 0 * x 1) ≤
        (26 / 100 : ℝ) := by
  let e : FExpr 2 := .sin (.mul (.var 0) (.var 1))
  have hc : checkIntegralF e 24 8 0 10 (fun _ => 1 / 2) (fun _ => 1 / 2) (22 / 100) (26 / 100) =
      true := by
    decide +kernel
  obtain ⟨_, h₁, h₂⟩ := checkIntegralF_sound (fun _ => by norm_num) hc
  norm_num [e, FExpr.denote] at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

end Smooth.Multi
