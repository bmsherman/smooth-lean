module

public import Smooth.Tactic.Ode
public meta import Smooth.Tactic.Ode
public import Smooth.Dynamics.Lift
meta import Smooth.Tactic.AxiomCheck
import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Elementary ODE Flagships (`Smooth.Examples.ElementaryOde`)

Examples of ODEs with `sin`, `exp`, and division, proved by adding those terms as polynomial state
variables. The lifting theorems are in `Smooth.Dynamics.Lift`.
-/

namespace Smooth.Examples.ElementaryOde

open Set Smooth.Dynamics.Elementary

/-! ### Flagships -/

/-- A damped pendulum `θ'' = -sin θ - θ' / 2`, kicked from rest at the bottom. -/
theorem damped_pendulum :
    ∃ θ ω : ℝ → ℝ, θ 0 = 0 ∧ ω 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt θ (ω t) (Icc 0 1) t ∧
        HasDerivWithinAt ω (-Real.sin (θ t) - ω t / 2) (Icc 0 1) t) ∧
      (666 / 1000 ≤ θ 1 ∧ θ 1 ≤ 667 / 1000) ∧ (290 / 1000 ≤ ω 1 ∧ ω 1 ≤ 291 / 1000) := by
  have hsys : ∃ y : ℝ → Fin 4 → ℝ, y 0 = ![0, 1, 0, 1] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y
        ![y t 1, -y t 2 - y t 1 / 2, y t 3 * y t 1, -y t 2 * y t 1] (Icc 0 1) t) ∧
      (666 / 1000 ≤ y 1 0 ∧ y 1 0 ≤ 667 / 1000) ∧ (290 / 1000 ≤ y 1 1 ∧ y 1 1 ≤ 291 / 1000) := by
    smooth_ode
  obtain ⟨y, hy0, hd, hθ₁, hω₁⟩ := hsys
  have hc := fun (i : Fin 4) t (ht : t ∈ Icc (0 : ℝ) 1) => hasDerivWithinAt_pi.mp (hd t ht) i
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => y s 0) (y t 1) (Icc 0 1) t :=
    fun t ht => by simpa using hc 0 t ht
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => y s 1) (-y t 2 - y t 1 / 2) (Icc 0 1) t :=
    fun t ht => by simpa using hc 1 t ht
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => y s 2) (y t 3 * y t 1) (Icc 0 1) t :=
    fun t ht => by simpa using hc 2 t ht
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => y s 3) (-y t 2 * y t 1) (Icc 0 1) t :=
    fun t ht => by simpa using hc 3 t ht
  have hlift := sincos_lift h0 h2 h3 (by simp [hy0]) (by simp [hy0])
  refine ⟨fun t => y t 0, fun t => y t 1, by simp [hy0], by simp [hy0], fun t ht => ⟨h0 t ht, ?_⟩,
    hθ₁, hω₁⟩
  have h := h1 t ht
  rwa [(hlift t ht).1] at h

/-- `x' = exp (-x)`, `x 0 = 0`, whose exact solution has `x 1 = log 2 ≈ 0.6931`. -/
theorem exp_growth :
    ∃ x : ℝ → ℝ, x 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (Real.exp (-x t)) (Icc 0 1) t) ∧
      (693 / 1000 ≤ x 1 ∧ x 1 ≤ 694 / 1000) := by
  have hsys : ∃ y : ℝ → Fin 2 → ℝ, y 0 = ![0, 1] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y ![y t 1, -(y t 1 * y t 1)] (Icc 0 1) t) ∧
      (693 / 1000 ≤ y 1 0 ∧ y 1 0 ≤ 694 / 1000) := by
    smooth_ode
  obtain ⟨y, hy0, hd, hE⟩ := hsys
  have hc := fun (i : Fin 2) t (ht : t ∈ Icc (0 : ℝ) 1) => hasDerivWithinAt_pi.mp (hd t ht) i
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => y s 0) (y t 1) (Icc 0 1) t :=
    fun t ht => by simpa using hc 0 t ht
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => y s 1) (y t 1 * -y t 1) (Icc 0 1) t :=
    fun t ht => by simpa using hc 1 t ht
  have hlift := exp_lift (x := fun s => -y s 0) (w := fun s => -y s 1) (u := fun s => y s 1)
    (fun t ht => (h0 t ht).fun_neg) h1 (by simp [hy0])
  refine ⟨fun t => y t 0, by simp [hy0], fun t ht => ?_, hE⟩
  have h := h0 t ht
  rwa [hlift t ht] at h

/-- `x' = 1 / (1 + x)`, `x 0 = 0`, whose exact solution has `x 1 = √3 - 1 ≈ 0.7321`. -/
theorem reciprocal_growth :
    ∃ x : ℝ → ℝ, x 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (1 / (1 + x t)) (Icc 0 1) t) ∧
      (732 / 1000 ≤ x 1 ∧ x 1 ≤ 733 / 1000) := by
  have hsys : ∃ y : ℝ → Fin 2 → ℝ, y 0 = ![0, 1] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y
        ![y t 1, -(y t 1 * y t 1) * y t 1] (Icc 0 1) t) ∧
      (732 / 1000 ≤ y 1 0 ∧ y 1 0 ≤ 733 / 1000) := by
    smooth_ode
  obtain ⟨y, hy0, hd, hE⟩ := hsys
  have hc := fun (i : Fin 2) t (ht : t ∈ Icc (0 : ℝ) 1) => hasDerivWithinAt_pi.mp (hd t ht) i
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => y s 0) (y t 1) (Icc 0 1) t :=
    fun t ht => by simpa using hc 0 t ht
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => y s 1) (-(y t 1 * y t 1) * y t 1) (Icc 0 1) t :=
    fun t ht => by simpa using hc 1 t ht
  have hwc : ContinuousOn (fun s => y s 1) (Icc 0 1) := fun t ht => (h1 t ht).continuousWithinAt
  have hlift := inv_lift (g := fun s => 1 + y s 0) (w := fun s => y s 1) (v := fun s => y s 1)
    (fun t ht => (h0 t ht).const_add 1) h1 hwc (by simp [hy0])
  refine ⟨fun t => y t 0, by simp [hy0], fun t ht => ?_, hE⟩
  have h := h0 t ht
  have hne : 1 + y t 0 ≠ 0 := fun hz => by
    have := hlift t ht
    simp only [hz, mul_zero] at this
    exact zero_ne_one this
  have e : y t 1 = 1 / (1 + y t 0) := by
    rw [eq_div_iff hne]
    exact hlift t ht
  rwa [e] at h

end Smooth.Examples.ElementaryOde

#assert_standard_axioms
  Smooth.Examples.ElementaryOde.damped_pendulum
  Smooth.Examples.ElementaryOde.exp_growth
  Smooth.Examples.ElementaryOde.reciprocal_growth
