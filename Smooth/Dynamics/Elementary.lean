module

public import Smooth.Tactic.Ode
public meta import Smooth.Tactic.Ode
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# Elementary ODEs by Polynomial Embedding (`Smooth.Dynamics.Elementary`)

An ODE with `sin`, `cos`, `exp`, or division becomes polynomial after adding each such term as a
state variable. For example, `s = sin θ` and `c = cos θ` satisfy `s' = c θ'` and `c' = -s θ'`.
The polynomial integrator then applies unchanged.

The lifting theorems prove that the added variables really equal the functions they stand for:

- `sincos_lift`: `s = sin θ` and `c = cos θ`;
- `exp_lift`: `u = exp x`;
- `inv_lift`: `v * g = 1`, so `v = 1 / g` and `g` never vanishes.
-/

namespace Smooth.Dynamics.Elementary

open Set

/-- A within-`Icc` derivative is a right derivative before the endpoint. -/
theorem right_of_Icc {f : ℝ → ℝ} {f' : ℝ} {T t : ℝ} (h : HasDerivWithinAt f f' (Icc 0 T) t)
    (ht : t ∈ Ico 0 T) : HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) fun _ hx => ⟨ht.1.trans hx.1, hx.2⟩)

/-- Added variables with the `sin` and `cos` equations equal `sin θ` and `cos θ`. -/
theorem sincos_lift {θ w s c : ℝ → ℝ} {T : ℝ}
    (hθ : ∀ t ∈ Icc 0 T, HasDerivWithinAt θ (w t) (Icc 0 T) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivWithinAt s (c t * w t) (Icc 0 T) t)
    (hc : ∀ t ∈ Icc 0 T, HasDerivWithinAt c (-s t * w t) (Icc 0 T) t)
    (h0s : s 0 = Real.sin (θ 0)) (h0c : c 0 = Real.cos (θ 0)) :
    ∀ t ∈ Icc 0 T, s t = Real.sin (θ t) ∧ c t = Real.cos (θ t) := by
  let D : ℝ → ℝ := fun t => (s t - Real.sin (θ t)) ^ 2 + (c t - Real.cos (θ t)) ^ 2
  have hD : ∀ t ∈ Icc 0 T, HasDerivWithinAt D 0 (Icc 0 T) t := by
    intro t ht
    have a := (hs t ht).sub (hθ t ht).sin
    have b := (hc t ht).sub (hθ t ht).cos
    have h := (a.fun_pow 2).add (b.fun_pow 2)
    convert h using 1
    simp only [Pi.sub_apply]
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht => (hD t ht).continuousWithinAt)
    (fun t ht => right_of_Icc (hD t ⟨ht.1, ht.2.le⟩) ht)
  intro t ht
  have hDt : D t = 0 := by
    rw [hconst t ht]
    simp [D, h0s, h0c]
  have h₁ : (s t - Real.sin (θ t)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (s t - Real.sin (θ t)), sq_nonneg (c t - Real.cos (θ t))]
  have h₂ : (c t - Real.cos (θ t)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (s t - Real.sin (θ t)), sq_nonneg (c t - Real.cos (θ t))]
  exact ⟨sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h₁),
    sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h₂)⟩

/-- An added variable with the `exp` equation equals `exp x`. -/
theorem exp_lift {x w u : ℝ → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (w t) (Icc 0 T) t)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (u t * w t) (Icc 0 T) t)
    (h0 : u 0 = Real.exp (x 0)) : ∀ t ∈ Icc 0 T, u t = Real.exp (x t) := by
  let D : ℝ → ℝ := fun t => u t * Real.exp (-x t)
  have hD : ∀ t ∈ Icc 0 T, HasDerivWithinAt D 0 (Icc 0 T) t := by
    intro t ht
    have h := (hu t ht).mul (hx t ht).neg.exp
    convert h using 1
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht => (hD t ht).continuousWithinAt)
    (fun t ht => right_of_Icc (hD t ⟨ht.1, ht.2.le⟩) ht)
  intro t ht
  have hDt : u t * Real.exp (-x t) = 1 := by
    have h := hconst t ht
    simp only [D, h0] at h
    rw [h, ← Real.exp_add]
    simp
  rw [Real.exp_neg] at hDt
  field_simp at hDt
  exact hDt

/-- An added variable with the reciprocal equation satisfies `v * g = 1`. -/
theorem inv_lift {g w v : ℝ → ℝ} {T : ℝ}
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (w t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (-(v t * v t) * w t) (Icc 0 T) t)
    (hw : ContinuousOn w (Icc 0 T)) (h0 : v 0 * g 0 = 1) :
    ∀ t ∈ Icc 0 T, v t * g t = 1 := by
  have hvc : ContinuousOn v (Icc 0 T) := fun t ht => (hv t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 T) := fun t ht => (hg t ht).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hvc.mul hw)
  let q : ℝ → ℝ := fun t => 1 - v t * g t
  let q' : ℝ → ℝ := fun t => -(v t * w t) * q t
  have hq : ∀ t ∈ Icc 0 T, HasDerivWithinAt q (q' t) (Icc 0 T) t := by
    intro t ht
    have h := ((hv t ht).mul (hg t ht)).const_sub 1
    convert h using 1
    simp only [q', q]
    ring
  have hbound := norm_le_gronwallBound_of_norm_deriv_right_le (f := q) (f' := q') (δ := 0)
    (K := K) (ε := 0) (a := 0) (b := T)
    (fun t ht => (hq t ht).continuousWithinAt)
    (fun t ht => right_of_Icc (hq t ⟨ht.1, ht.2.le⟩) ht)
    (by simp [q, h0])
    (fun t ht => by
      have hk : ‖v t‖ * ‖w t‖ ≤ K := by
        simpa [Pi.mul_apply, norm_mul] using hK t ⟨ht.1, ht.2.le⟩
      simp only [q', norm_mul, norm_neg, add_zero]
      exact mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  intro t ht
  have h := hbound t ht
  rw [gronwallBound_ε0_δ0] at h
  have hz : q t = 0 := norm_le_zero_iff.mp h
  simp only [q] at hz
  linarith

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

end Smooth.Dynamics.Elementary

#print axioms Smooth.Dynamics.Elementary.damped_pendulum
#print axioms Smooth.Dynamics.Elementary.exp_growth
#print axioms Smooth.Dynamics.Elementary.reciprocal_growth
