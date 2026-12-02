module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

public section

/-!
# Lyapunov Trapping and Decay (`Smooth.Dynamics.Lyapunov`)

Generic facts used by the automatic checker in `Smooth.Dynamics.LyapunovN`.

- `stays_of_lyapunov`: if `V` does not increase inside a closed set `B` and exceeds `c` on its
  frontier, a solution starting in `B` with `V ≤ c` never leaves `B`.
- `decay_of_lyapunov`: `V̇ + α V ≤ 0` along a solution gives `V(t) ≤ V(0) exp (-α t)`.
-/

namespace Smooth.Dynamics.Lyapunov

open Set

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

end Smooth.Dynamics.Lyapunov
