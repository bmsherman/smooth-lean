module

public import Smooth.Multi.Box
public import Smooth.Multi.SecondOrder
public import Smooth.Multi.ElemIntegral
public import Smooth.Multi.ElemSecond
public import Smooth.Dynamics.Flow
public import Smooth.Dynamics.LyapunovN

@[expose] public section

/-!
# Multivariate & Dynamics Kernel Tests (`Smooth.Tests.MultiDynamics`)

Extracted `decide +kernel` examples from `Smooth.Multi.{Box,SecondOrder,ElemIntegral,ElemSecond}`
and `Smooth.Dynamics.{Flow,LyapunovN}`.
-/

namespace Smooth.Multi

open MeasureTheory Set

/-- `∀ x ∈ [-1, 1]³, x² + y² + z² - x y - y z + 1/2 > 0`. -/
example (x : Fin 3 → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    0 < x 0 * x 0 + x 1 * x 1 + x 2 * x 2 - x 0 * x 1 - x 1 * x 2 + 1 / 2 := by
  let e : MExpr 3 :=
    .add (.sub (.sub (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.mul (.var 2) (.var 2))) (.mul (.var 0) (.var 1))) (.mul (.var 1) (.var 2)))
      (.const (1 / 2))
  have hc : posBox e 16 (fun _ => 0) (fun _ => 1) = true := by decide +kernel
  have h := posBox_sound hc (x := x) (fun i => by simpa using hx i)
  simpa [e, MExpr.denote] using h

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

namespace Smooth.Dynamics.Flow

open Set Smooth.Multi

/-- The harmonic oscillator `x' = y`, `y' = -x`. -/
def oscillator : Fin 2 → MExpr 2 := ![.var 1, .sub (.const 0) (.var 0)]

theorem field_oscillator (x : Fin 2 → ℝ) : field oscillator x = ![x 1, -x 0] := by
  ext i
  fin_cases i <;> simp [field, oscillator, MExpr.denote]

/-- From `(1, 0)`, the solution of `x' = y`, `y' = -x` exists on `[0, 1]` and ends within `10⁻⁴`
of `(cos 1, -sin 1)`. -/
theorem oscillator_certified :
    ∃ y : ℝ → Fin 2 → ℝ, y 0 = ![1, 0] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y ![y t 1, -y t 0] (Icc 0 1) t) ∧
      (5402 / 10000 ≤ y 1 0 ∧ y 1 0 ≤ 5404 / 10000) ∧
      (-8416 / 10000 ≤ y 1 1 ∧ y 1 1 ≤ -8414 / 10000) := by
  have hc : odeCheck oscillator (1 / 32) 4 40 24 31 [(1, 0), (0, 0)]
      (fun _ => -2) (fun _ => 2)
      ![5402 / 10000, -8416 / 10000] ![5404 / 10000, -8414 / 10000] = true := by
    decide +kernel
  have hx : InBox (cOf (n := 2) [(1, 0), (0, 0)]) (rOf [(1, 0), (0, 0)]) ![1, 0] := by
    intro i
    fin_cases i <;> simp [cOf, rOf]
  obtain ⟨y, hy0, hy, _, hE⟩ := ode_certified hc hx
  have ht : (((31 + 1 : ℕ) : ℝ) * ((1 / 32 : ℚ) : ℝ)) = 1 := by norm_num
  rw [ht] at hy hE
  refine ⟨y, hy0, fun t ht' => ?_, ?_, ?_⟩
  · simpa only [field_oscillator] using hy t ht'
  · have := hE 0
    norm_num at this ⊢
    exact this
  · have := hE 1
    norm_num at this ⊢
    exact this

end Smooth.Dynamics.Flow

namespace Smooth.Dynamics.LyapunovN

open Set Smooth.Multi

def lorenzV : MExpr 3 :=
  .add (.add (.mul (.const (1 / 10)) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))
    (.mul (.var 2) (.var 2))

/-- The Lorenz field with `σ = 10`, `ρ = 1/2`, `β = 8/3`. -/
def lorenzF : Fin 3 → MExpr 3 := ![
  .mul (.const 10) (.sub (.var 1) (.var 0)),
  .sub (.mul (.var 0) (.sub (.const (1 / 2)) (.var 2))) (.var 1),
  .sub (.mul (.var 0) (.var 1)) (.mul (.const (8 / 3)) (.var 2))]

/-- The Lorenz box radii. -/
def lorenzBox : Fin 3 → ℚ := ![3, 1, 1]

theorem lorenz_check : lyapunovCheck lorenzV lorenzF (1 / 4) (4 / 5) lorenzBox 6 = true := by
  decide +kernel

/-- Every Lorenz solution with `σ = 10`, `ρ = 1/2`, `β = 8/3` that starts in
`x² / 10 + y² + z² ≤ 4/5` stays in `|x| ≤ 3`, `|y|, |z| ≤ 1`, and that energy decays at rate at
least `1/4`. -/
theorem lorenz_certified {z : ℝ → Fin 3 → ℝ} {T : ℝ}
    (hc : ∀ i, ContinuousOn (fun t => z t i) (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => z s 0) (10 * (z t 1 - z t 0)) t)
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => z s 1) (z t 0 * (1 / 2 - z t 2) - z t 1) t)
    (hz : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => z s 2) (z t 0 * z t 1 - 8 / 3 * z t 2) t)
    (h0 : 1 / 10 * (z 0 0 * z 0 0) + z 0 1 * z 0 1 + z 0 2 * z 0 2 ≤ 4 / 5) :
    ∀ t ∈ Icc 0 T, |z t 0| ≤ 3 ∧ |z t 1| ≤ 1 ∧ |z t 2| ≤ 1 ∧
      1 / 10 * (z t 0 * z t 0) + z t 1 * z t 1 + z t 2 * z t 2 ≤
        (1 / 10 * (z 0 0 * z 0 0) + z 0 1 * z 0 1 + z 0 2 * z 0 2) * Real.exp (-(1 / 4 * t)) := by
  have hV : ∀ p : Fin 3 → ℝ, lorenzV.denote p = 1 / 10 * (p 0 * p 0) + p 1 * p 1 + p 2 * p 2 := by
    intro p
    simp [lorenzV, MExpr.denote]
  have hd : ∀ t ∈ Ioo 0 T, ∀ i,
      HasDerivAt (fun s => z s i) ((lorenzF i).denote (z t)) t := by
    intro t ht i
    fin_cases i
    · simpa [lorenzF, MExpr.denote] using hx t ht
    · simpa [lorenzF, MExpr.denote] using hy t ht
    · simpa [lorenzF, MExpr.denote] using hz t ht
  have hbox0 : InBox (fun _ => 0) lorenzBox (z 0) := by
    intro i
    fin_cases i
    · have : z 0 0 ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith [mul_self_nonneg (z 0 1), mul_self_nonneg (z 0 2)]
      simpa [lorenzBox] using abs_le_of_sq_le_sq this (by norm_num)
    · have : z 0 1 ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [mul_self_nonneg (z 0 0), mul_self_nonneg (z 0 2)]
      simpa [lorenzBox] using abs_le_of_sq_le_sq this (by norm_num)
    · have : z 0 2 ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [mul_self_nonneg (z 0 0), mul_self_nonneg (z 0 1)]
      simpa [lorenzBox] using abs_le_of_sq_le_sq this (by norm_num)
  have hlevel : lorenzV.denote (z 0) ≤ ((4 / 5 : ℚ) : ℝ) := by
    rw [hV]
    norm_num
    norm_num at h0
    linarith
  intro t ht
  obtain ⟨hb, hdec⟩ := lyapunov_certified lorenz_check hc hd hbox0 hlevel t ht
  have h₀ := hb 0
  have h₁ := hb 1
  have h₂ := hb 2
  simp [lorenzBox] at h₀ h₁ h₂
  refine ⟨h₀, h₁, h₂, ?_⟩
  rw [hV, hV] at hdec
  simpa using hdec

/-- The reversed Van der Pol candidate. -/
def vdpV : MExpr 2 :=
  .add (.sub (.mul (.const (3 / 2)) (.mul (.var 0) (.var 0))) (.mul (.var 0) (.var 1)))
    (.mul (.var 1) (.var 1))

/-- The reversed Van der Pol field. -/
def vdpF : Fin 2 → MExpr 2 := ![
  .sub (.const 0) (.var 1),
  .add (.var 0) (.mul (.sub (.mul (.var 0) (.var 0)) (.const 1)) (.var 1))]

theorem vdp_check : lyapunovCheck vdpV vdpF (1 / 40) (1 / 4) ![14 / 25, 14 / 25] 8 = true := by
  decide +kernel

/-- Every solution of the reversed Van der Pol oscillator that starts in
`3/2 x² - x y + y² ≤ 1/4` stays in `|x|, |y| ≤ 14/25`, and that energy decays at rate at least
`1/40`. -/
theorem reversedVanDerPol_certified {z : ℝ → Fin 2 → ℝ} {T : ℝ}
    (hc : ∀ i, ContinuousOn (fun t => z t i) (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => z s 0) (-z t 1) t)
    (hy : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => z s 1) (z t 0 + (z t 0 * z t 0 - 1) * z t 1) t)
    (h0 : 3 / 2 * (z 0 0 * z 0 0) - z 0 0 * z 0 1 + z 0 1 * z 0 1 ≤ 1 / 4) :
    ∀ t ∈ Icc 0 T, |z t 0| ≤ 14 / 25 ∧ |z t 1| ≤ 14 / 25 ∧
      3 / 2 * (z t 0 * z t 0) - z t 0 * z t 1 + z t 1 * z t 1 ≤
        (3 / 2 * (z 0 0 * z 0 0) - z 0 0 * z 0 1 + z 0 1 * z 0 1) *
          Real.exp (-(1 / 40 * t)) := by
  have hV : ∀ p : Fin 2 → ℝ,
      vdpV.denote p = 3 / 2 * (p 0 * p 0) - p 0 * p 1 + p 1 * p 1 := by
    intro p
    simp [vdpV, MExpr.denote]
  have hd : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s => z s i) ((vdpF i).denote (z t)) t := by
    intro t ht i
    fin_cases i
    · simpa [vdpF, MExpr.denote] using hx t ht
    · simpa [vdpF, MExpr.denote] using hy t ht
  have hbox0 : InBox (fun _ => 0) ![14 / 25, 14 / 25] (z 0) := by
    intro i
    fin_cases i
    · have : z 0 0 ^ 2 ≤ (14 / 25 : ℝ) ^ 2 := by nlinarith [sq_nonneg (z 0 1 - z 0 0 / 2)]
      simpa using abs_le_of_sq_le_sq this (by norm_num)
    · have : z 0 1 ^ 2 ≤ (14 / 25 : ℝ) ^ 2 := by nlinarith [sq_nonneg (z 0 0 - z 0 1 / 3)]
      simpa using abs_le_of_sq_le_sq this (by norm_num)
  have hlevel : vdpV.denote (z 0) ≤ ((1 / 4 : ℚ) : ℝ) := by
    rw [hV]
    norm_num
    norm_num at h0
    linarith
  intro t ht
  obtain ⟨hb, hdec⟩ := lyapunov_certified vdp_check hc hd hbox0 hlevel t ht
  have h₀ := hb 0
  have h₁ := hb 1
  simp at h₀ h₁
  refine ⟨by simpa using h₀, by simpa using h₁, ?_⟩
  rw [hV, hV] at hdec
  simpa using hdec

/-- Diagonal dominance rejects this form, since `6/5 > 1` in its first row. Exact `LDLᵀ` accepts
it, since its determinant is `2 - 36/25 > 0`. -/
theorem ldl_accepts :
    quadOn (MExpr.normalize (.add (.add (.mul (.var 0) (.var 0))
      (.mul (.const (12 / 5)) (.mul (.var 0) (.var 1))))
      (.mul (.const 2) (.mul (.var 1) (.var 1)))) : MExpr 2) 0 ![1, 1] = true := by
  decide +kernel

/-- The indefinite form `x² + 3 x y + y²` is rejected. -/
theorem ldl_rejects_indefinite :
    quadOn (MExpr.normalize (.add (.add (.mul (.var 0) (.var 0))
      (.mul (.const 3) (.mul (.var 0) (.var 1))))
      (.mul (.var 1) (.var 1))) : MExpr 2) 6 ![1, 1] = false := by
  decide +kernel

end Smooth.Dynamics.LyapunovN
