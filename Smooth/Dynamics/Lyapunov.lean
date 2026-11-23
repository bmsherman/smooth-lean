module

public import Smooth.Lang.Eval

@[expose] public section

/-!
# Lyapunov Certificates (`Smooth.Dynamics.Lyapunov`)

An untrusted tool proposes a function `V`, and Lean checks that it traps and contracts solutions
of an ODE.

- `stays_of_lyapunov`: if `V` does not increase inside a closed set `B` and exceeds `c` on its
  frontier, a solution starting in `B` with `V ≤ c` never leaves `B`.
- `decay_of_lyapunov`: `V̇ + α V ≤ 0` along a solution gives `V(t) ≤ V(0) exp (-α t)`.
- `PExpr`, `posOn`, `posOn_sound`: a kernel-reducible bisection check of polynomial positivity
  on a square, using midpoint-radius rational arithmetic.

`V̇ + α V` vanishes at the equilibrium, so no enclosure can prove it negative there. The flagship
instead factors it as a quadratic form in the state and checks that the form's coefficient
matrix is positive definite on the box, which holds strictly at the equilibrium.
-/

namespace Smooth.Dynamics.Lyapunov

open Set

/-! ### Polynomial positivity on a square -/

/-- Polynomial expressions in two variables. -/
inductive PExpr where
  | const (q : ℚ)
  | x
  | y
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | mul (a b : PExpr)

/-- Real denotation of a polynomial expression. -/
def PExpr.denote : PExpr → ℝ → ℝ → ℝ
  | .const q, _, _ => q
  | .x, u, _ => u
  | .y, _, v => v
  | .add a b, u, v => a.denote u v + b.denote u v
  | .sub a b, u, v => a.denote u v - b.denote u v
  | .mul a b, u, v => a.denote u v * b.denote u v

/-- Midpoint-radius evaluation on the square of radius `r` around `(cx, cy)`. -/
def PExpr.ball (cx cy r : ℚ) : PExpr → ℚ × ℚ
  | .const q => (q, 0)
  | .x => (cx, r)
  | .y => (cy, r)
  | .add a b =>
      let A := a.ball cx cy r
      let B := b.ball cx cy r
      (A.1 + B.1, A.2 + B.2)
  | .sub a b =>
      let A := a.ball cx cy r
      let B := b.ball cx cy r
      (A.1 - B.1, A.2 + B.2)
  | .mul a b =>
      let A := a.ball cx cy r
      let B := b.ball cx cy r
      (A.1 * B.1, |A.1| * B.2 + |B.1| * A.2 + A.2 * B.2)

theorem abs_mul_sub_le {u v a b r s : ℝ} (hu : |u - a| ≤ r) (hv : |v - b| ≤ s) :
    |u * v - a * b| ≤ |a| * s + |b| * r + r * s := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hu
  have hs : 0 ≤ s := (abs_nonneg _).trans hv
  have e : u * v - a * b = (u - a) * b + a * (v - b) + (u - a) * (v - b) := by ring
  rw [e]
  calc |(u - a) * b + a * (v - b) + (u - a) * (v - b)|
      ≤ |(u - a) * b| + |a * (v - b)| + |(u - a) * (v - b)| := abs_add_three _ _ _
    _ = |u - a| * |b| + |a| * |v - b| + |u - a| * |v - b| := by simp only [abs_mul]
    _ ≤ r * |b| + |a| * s + r * s := by gcongr
    _ = |a| * s + |b| * r + r * s := by ring

theorem PExpr.ball_sound (e : PExpr) {cx cy r : ℚ} {u v : ℝ}
    (hu : |u - cx| ≤ r) (hv : |v - cy| ≤ r) :
    |e.denote u v - (e.ball cx cy r).1| ≤ (e.ball cx cy r).2 := by
  induction e with
  | const q => simp [denote, ball]
  | x => simpa [denote, ball] using hu
  | y => simpa [denote, ball] using hv
  | add a b iha ihb =>
      simp only [denote, ball, Rat.cast_add]
      have e : a.denote u v + b.denote u v - ((a.ball cx cy r).1 + (b.ball cx cy r).1) =
          (a.denote u v - (a.ball cx cy r).1) + (b.denote u v - (b.ball cx cy r).1) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add iha ihb)
  | sub a b iha ihb =>
      simp only [denote, ball, Rat.cast_add, Rat.cast_sub]
      have e : a.denote u v - b.denote u v - ((a.ball cx cy r).1 - (b.ball cx cy r).1) =
          (a.denote u v - (a.ball cx cy r).1) - (b.denote u v - (b.ball cx cy r).1) := by ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add iha ihb)
  | mul a b iha ihb =>
      simp only [denote, ball, Rat.cast_add, Rat.cast_mul, Rat.cast_abs]
      exact abs_mul_sub_le iha ihb

/-- Lower bound of an expression on a square. -/
def PExpr.lower (e : PExpr) (cx cy r : ℚ) : ℚ :=
  (e.ball cx cy r).1 - (e.ball cx cy r).2

/-- Checks positivity on a square, splitting into quadrants at most `fuel` times per path. -/
def posOn (e : PExpr) : ℕ → ℚ → ℚ → ℚ → Bool
  | 0, cx, cy, r => decide (0 < e.lower cx cy r)
  | n + 1, cx, cy, r =>
      decide (0 < e.lower cx cy r) ||
        (posOn e n (cx - r / 2) (cy - r / 2) (r / 2) &&
          posOn e n (cx - r / 2) (cy + r / 2) (r / 2) &&
          posOn e n (cx + r / 2) (cy - r / 2) (r / 2) &&
          posOn e n (cx + r / 2) (cy + r / 2) (r / 2))

theorem pos_of_lower {e : PExpr} {cx cy r : ℚ} {u v : ℝ}
    (hu : |u - cx| ≤ r) (hv : |v - cy| ≤ r) (h : 0 < e.lower cx cy r) :
    0 < e.denote u v := by
  have hb := abs_le.mp (e.ball_sound hu hv)
  have hl : (0 : ℝ) < ((e.lower cx cy r : ℚ) : ℝ) := by exact_mod_cast h
  simp only [PExpr.lower, Rat.cast_sub] at hl
  linarith [hb.1]

theorem split_radius {v : ℝ} {c r : ℚ} (h : |v - c| ≤ r) :
    |v - ((c - r / 2 : ℚ) : ℝ)| ≤ ((r / 2 : ℚ) : ℝ) ∨
      |v - ((c + r / 2 : ℚ) : ℝ)| ≤ ((r / 2 : ℚ) : ℝ) := by
  push_cast
  have hb := abs_le.mp h
  have hr : (0 : ℝ) ≤ r := (abs_nonneg _).trans h
  rcases le_total v c with hv | hv
  · exact Or.inl (abs_le.mpr ⟨by linarith [hb.1], by linarith⟩)
  · exact Or.inr (abs_le.mpr ⟨by linarith, by linarith [hb.2]⟩)

theorem posOn_sound {e : PExpr} {n : ℕ} {cx cy r : ℚ} (h : posOn e n cx cy r = true) {u v : ℝ}
    (hu : |u - cx| ≤ r) (hv : |v - cy| ≤ r) : 0 < e.denote u v := by
  induction n generalizing cx cy r with
  | zero => exact pos_of_lower hu hv (by simpa [posOn] using h)
  | succ n ih =>
      simp only [posOn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      · exact pos_of_lower hu hv h
      · rcases split_radius hu with hu' | hu' <;> rcases split_radius hv with hv' | hv'
        · exact ih h₁ hu' hv'
        · exact ih h₂ hu' hv'
        · exact ih h₃ hu' hv'
        · exact ih h₄ hu' hv'

/-! ### Trapping and decay -/

theorem antitone_of_hasDeriv {g g' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t) (hn : ∀ t ∈ Ioo a b, g' t ≤ 0) :
    AntitoneOn g (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hc ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun t ht => by rw [(hd t ht).deriv]; exact hn t ht

/-- A solution cannot cross a frontier on which `W` exceeds its initial level. -/
theorem stays_of_lyapunov {E : Type*} [TopologicalSpace E] {B : Set E} (hB : IsClosed B)
    {z : ℝ → E} {W : E → ℝ} {w : ℝ → ℝ} {T c : ℝ}
    (hz : ContinuousOn z (Icc 0 T)) (hW : ContinuousOn (fun s => W (z s)) (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => W (z s)) (w t) t)
    (hw : ∀ t ∈ Ioo 0 T, z t ∈ B → w t ≤ 0)
    (h0 : z 0 ∈ B) (hc : W (z 0) ≤ c) (hfr : ∀ p ∈ frontier B, c < W p) :
    ∀ t ∈ Icc 0 T, z t ∈ B := by
  intro t₁ ht₁
  by_contra hout
  let A : Set ℝ := {t ∈ Icc 0 T | z t ∉ B}
  have hAne : A.Nonempty := ⟨t₁, ht₁, hout⟩
  have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  let τ := sInf A
  have hτ0 : 0 ≤ τ := le_csInf hAne fun t ht => ht.1.1
  have hτ₁ : τ ≤ t₁ := csInf_le hAbdd ⟨ht₁, hout⟩
  have hτT : τ ≤ T := hτ₁.trans ht₁.2
  have hτmem : τ ∈ Icc 0 T := ⟨hτ0, hτT⟩
  have hbefore : ∀ s ∈ Ico 0 τ, z s ∈ B := by
    intro s hs
    by_contra hsout
    exact absurd (csInf_le hAbdd (show s ∈ A from ⟨⟨hs.1, hs.2.le.trans hτT⟩, hsout⟩))
      (not_le.mpr hs.2)
  have hclosed : IsClosed (Icc 0 T ∩ z ⁻¹' B) := hz.preimage_isClosed_of_isClosed isClosed_Icc hB
  have hinB : ∀ s ∈ Icc 0 τ, z s ∈ B := by
    rcases hτ0.eq_or_lt with h | hpos
    · intro s hs
      have : s = 0 := le_antisymm (hs.2.trans h.symm.le) hs.1
      rwa [this]
    · have hsub : Ico 0 τ ⊆ Icc 0 T ∩ z ⁻¹' B :=
        fun s hs => ⟨⟨hs.1, hs.2.le.trans hτT⟩, hbefore s hs⟩
      have hcl := closure_minimal hsub hclosed
      rw [closure_Ico hpos.ne] at hcl
      exact fun s hs => (hcl hs).2
  have hτB : z τ ∈ B := hinB τ ⟨hτ0, le_rfl⟩
  have hτclosure : τ ∈ closure A := csInf_mem_closure hAne hAbdd
  have hcont : ContinuousWithinAt z A τ := (hz τ hτmem).mono fun t ht => ht.1
  have himage := hcont.mem_closure_image hτclosure
  have hcompl : z τ ∈ closure Bᶜ :=
    closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) himage
  have hfrontier : z τ ∈ frontier B := by
    rw [closure_compl] at hcompl
    exact ⟨subset_closure hτB, hcompl⟩
  have hanti : AntitoneOn (fun s => W (z s)) (Icc 0 τ) :=
    antitone_of_hasDeriv (hW.mono (Icc_subset_Icc_right hτT))
      (fun t ht => hd t ⟨ht.1, ht.2.trans_le hτT⟩)
      (fun t ht => hw t ⟨ht.1, ht.2.trans_le hτT⟩ (hinB t ⟨ht.1.le, ht.2.le⟩))
  have hle : W (z τ) ≤ W (z 0) := hanti ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
  exact absurd (hfr _ hfrontier) (not_lt.mpr (hle.trans hc))

/-- `v' + α v ≤ 0` gives exponential decay. -/
theorem decay_of_lyapunov {v v' : ℝ → ℝ} {α T : ℝ} (hc : ContinuousOn v (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt v (v' t) t) (hn : ∀ t ∈ Ioo 0 T, v' t + α * v t ≤ 0) :
    ∀ t ∈ Icc 0 T, v t ≤ v 0 * Real.exp (-(α * t)) := by
  intro t ht
  have hexp : ∀ s : ℝ, HasDerivAt (fun r => Real.exp (α * r)) (Real.exp (α * s) * α) s := by
    intro s
    simpa using ((hasDerivAt_id s).const_mul α).exp
  have hanti : AntitoneOn (fun s => Real.exp (α * s) * v s) (Icc 0 T) := by
    refine antitone_of_hasDeriv
      (g' := fun s => Real.exp (α * s) * α * v s + Real.exp (α * s) * v' s) ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun s : ℝ => Real.exp (α * s)).continuousOn.mul hc
    · exact fun s hs => (hexp s).mul (hd s hs)
    · intro s hs
      have hpos := Real.exp_pos (α * s)
      have : Real.exp (α * s) * (v' s + α * v s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpos.le (hn s hs)
      nlinarith
  have hle := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  have hpos := Real.exp_pos (α * t)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith [mul_comm (v t) (Real.exp (α * t))]

/-- A `2 × 2` form with positive leading minors is nonnegative. -/
theorem quadForm_nonneg {a b c u v : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    0 ≤ a * u ^ 2 + 2 * b * u * v + c * v ^ 2 := by
  have h : a * (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) =
      (a * u + b * v) ^ 2 + (a * c - b ^ 2) * v ^ 2 := by ring
  have hn : 0 ≤ a * (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) := by
    rw [h]
    positivity
  exact nonneg_of_mul_nonneg_right hn ha

/-! ### Flagship: attraction region of the reversed Van der Pol oscillator

The system is `x' = -y`, `y' = x + (x² - 1) y`. The candidate
`V = 3/2 x² - x y + y²` solves the Lyapunov equation of the linearization. -/

/-- The Lyapunov candidate. -/
noncomputable def vdpV (p : ℝ × ℝ) : ℝ := 3 / 2 * p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2

/-- The state-dependent leading coefficient of `-(V̇ + V / 40)`. -/
def vdpLeading : PExpr :=
  .sub (.add (.const (77 / 80)) (.mul .x .y)) (.mul (.const 2) (.mul .y .y))

/-- The determinant of the coefficient matrix of `-(V̇ + V / 40)`. -/
def vdpDet : PExpr :=
  .sub (.mul vdpLeading (.const (39 / 40))) (.const (1 / 6400))

theorem vdpDet_pos : posOn vdpDet 10 0 0 (14 / 25) = true := by
  decide +kernel

theorem vdp_decrease {a b : ℝ} (ha : |a| ≤ 14 / 25) (hb : |b| ≤ 14 / 25) :
    (3 * a - b) * (-b) + (-a + 2 * b) * (a + (a ^ 2 - 1) * b) + 1 / 40 * vdpV (a, b) ≤ 0 := by
  have hdet : 0 < vdpDet.denote a b :=
    posOn_sound vdpDet_pos (by simpa using ha) (by simpa using hb)
  have hdet' : 0 < (77 / 80 + a * b - 2 * (b * b)) * (39 / 40) - 1 / 6400 := by
    simpa [vdpDet, vdpLeading, PExpr.denote] using hdet
  have hA : 0 < 77 / 80 + a * b - 2 * (b * b) := by linarith
  have hq := quadForm_nonneg (u := a) (v := b) (b := 1 / 80) (c := 39 / 40) hA
    (by nlinarith [hdet'])
  have e : (3 * a - b) * (-b) + (-a + 2 * b) * (a + (a ^ 2 - 1) * b) + 1 / 40 * vdpV (a, b) =
      -((77 / 80 + a * b - 2 * (b * b)) * a ^ 2 + 2 * (1 / 80) * a * b + 39 / 40 * b ^ 2) := by
    simp only [vdpV]
    ring
  rw [e]
  linarith

theorem vdpV_nonneg (a b : ℝ) : 0 ≤ vdpV (a, b) := by
  simp only [vdpV]
  nlinarith [sq_nonneg (a - b / 3), sq_nonneg b]

theorem vdp_box_of_level {a b : ℝ} (h : vdpV (a, b) ≤ 1 / 4) :
    |a| ≤ 14 / 25 ∧ |b| ≤ 14 / 25 := by
  simp only [vdpV] at h
  have ha : a ^ 2 ≤ (14 / 25) ^ 2 := by nlinarith [sq_nonneg (b - a / 2)]
  have hb : b ^ 2 ≤ (14 / 25) ^ 2 := by nlinarith [sq_nonneg (a - b / 3)]
  exact ⟨abs_le_of_sq_le_sq ha (by norm_num), abs_le_of_sq_le_sq hb (by norm_num)⟩

/-- The certified box. -/
noncomputable def vdpBox : Set (ℝ × ℝ) := Icc (-(14 / 25)) (14 / 25) ×ˢ Icc (-(14 / 25)) (14 / 25)

theorem vdpV_gt_on_frontier : ∀ p ∈ frontier vdpBox, 1 / 4 < vdpV p := by
  rintro ⟨a, b⟩ hp
  simp only [vdpBox] at hp
  rw [frontier_prod_eq, frontier_Icc (by norm_num), closure_Icc] at hp
  simp only [vdpV]
  rcases hp with ⟨-, h⟩ | ⟨h, -⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl <;> nlinarith [sq_nonneg (a - 14 / 75), sq_nonneg (a + 14 / 75)]
  · simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl <;> nlinarith [sq_nonneg (b - 7 / 25), sq_nonneg (b + 7 / 25)]

/-- Every solution of the reversed Van der Pol oscillator that starts in `V ≤ 1/4` stays in the
box `|x|, |y| ≤ 14/25`, and `V` decays at rate at least `1/40`. -/
theorem reversedVanDerPol_certified {x y : ℝ → ℝ} {T : ℝ}
    (hxc : ContinuousOn x (Icc 0 T)) (hyc : ContinuousOn y (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (-y t) t)
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (x t + (x t ^ 2 - 1) * y t) t)
    (h0 : vdpV (x 0, y 0) ≤ 1 / 4) :
    ∀ t ∈ Icc 0 T, |x t| ≤ 14 / 25 ∧ |y t| ≤ 14 / 25 ∧
      vdpV (x t, y t) ≤ vdpV (x 0, y 0) * Real.exp (-(1 / 40 * t)) := by
  let w : ℝ → ℝ := fun t =>
    (3 * x t - y t) * (-y t) + (-x t + 2 * y t) * (x t + (x t ^ 2 - 1) * y t)
  have hVc : ContinuousOn (fun s => vdpV (x s, y s)) (Icc 0 T) := by
    simp only [vdpV]
    fun_prop
  have hVd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => vdpV (x s, y s)) (w t) t := by
    intro t ht
    have h := (((((hx t ht).mul (hx t ht)).const_mul (3 / 2 : ℝ)).sub
      ((hx t ht).mul (hy t ht))).add ((hy t ht).mul (hy t ht)))
    refine (h.congr_deriv (by simp only [w]; ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun s => by simp [vdpV]; ring
  have h0box := vdp_box_of_level h0
  have hstay := stays_of_lyapunov (B := vdpBox) (z := fun s => (x s, y s)) (W := vdpV) (c := 1 / 4)
    (isClosed_Icc.prod isClosed_Icc) (hxc.prodMk hyc) hVc hVd
    (fun t _ hm => by
      have hm' : |x t| ≤ 14 / 25 ∧ |y t| ≤ 14 / 25 := ⟨abs_le.mpr hm.1, abs_le.mpr hm.2⟩
      have := vdp_decrease hm'.1 hm'.2
      have hV := vdpV_nonneg (x t) (y t)
      simp only [w]
      linarith)
    ⟨abs_le.mp h0box.1, abs_le.mp h0box.2⟩ h0 vdpV_gt_on_frontier
  intro t ht
  have hm := hstay t ht
  refine ⟨abs_le.mpr hm.1, abs_le.mpr hm.2, ?_⟩
  exact decay_of_lyapunov hVc hVd (fun s hs => by
    have hs' := hstay s ⟨hs.1.le, hs.2.le⟩
    exact vdp_decrease (abs_le.mpr hs'.1) (abs_le.mpr hs'.2)) t ht

end Smooth.Dynamics.Lyapunov
