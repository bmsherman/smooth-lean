module

public import Smooth.Dynamics.Lift
public import Smooth.Dynamics.Lohner
public import Smooth.Multi.ElemIntegral

@[expose] public section

/-!
# Lifted Validated Runs (`Smooth.Dynamics.LiftOde`)

`lift_ode` combines a checkpointed Lohner run of a lifted polynomial system with `Lift.lift_sound`.
`smooth_ode` uses it for fields with `sin`, `cos`, `exp`, and division. `fbound` gives rational
bounds on the start values of the added variables.
-/

namespace Smooth.Dynamics.Lift

open Set Smooth.Multi Smooth.Dynamics.Flow Smooth.Dynamics.Lohner

variable {n : ℕ}

/-- A polynomial as an elementary expression. -/
def toF : MExpr n → FExpr n
  | .const q => .const q
  | .var i => .var i
  | .add a b => .add (toF a) (toF b)
  | .sub a b => .sub (toF a) (toF b)
  | .mul a b => .mul (toF a) (toF b)

@[simp] theorem denote_toF (e : MExpr n) (x : Fin n → ℝ) : (toF e).denote x = e.denote x := by
  induction e <;> simp_all [toF, FExpr.denote, MExpr.denote]

/-- Substitutes elementary expressions for the coordinates of a polynomial. `smooth_ode` uses it
to write a nested added variable, such as `sin (exp x)`, in terms of the original coordinates. -/
def substF (σ : Fin n → FExpr n) : MExpr n → FExpr n
  | .const q => .const q
  | .var i => σ i
  | .add a b => .add (substF σ a) (substF σ b)
  | .sub a b => .sub (substF σ a) (substF σ b)
  | .mul a b => .mul (substF σ a) (substF σ b)

@[simp] theorem denote_substF (σ : Fin n → FExpr n) (e : MExpr n) (x : Fin n → ℝ) :
    (substF σ e).denote x = e.denote fun i => (σ i).denote x := by
  induction e <;> simp_all [substF, FExpr.denote, MExpr.denote]

/-- Bounds on an elementary expression over a box, from a finite interval enclosure. -/
theorem fbound {e : FExpr n} {p terms : ℕ} {c r : Fin n → ℚ} {l u : ℚ}
    (h : finBounds p (e.eval p terms (cellI p c r)) = some (l, u)) {x : Fin n → ℝ}
    (hx : InBox c r x) : (l : ℝ) ≤ e.denote x ∧ e.denote x ≤ (u : ℝ) :=
  finBounds_sound h (e.eval_sound fun i => mem_cellI hx i)

/-- A validated run of a lifted system, with the lifted identities at every time. -/
theorem lift_ode {F : Fin n → MExpr n} {atoms : List (Atom n)} {h : ℚ}
    {p prec fuel N K : ℕ} {c r lo hi tlo thi : Fin n → ℚ} {T : LSt} {rest : List LSt}
    (x₀ : Fin n → ℝ) (hok : liftOk F atoms = true) (hh : 0 ≤ h) (hK : rest.length + 1 = K)
    (hx : ∀ i, |x₀ i - (c i : ℝ)| ≤ (r i : ℝ))
    (hc : lodeCheck F h p prec fuel lo hi N (boxL c r) T rest tlo thi = true)
    (hinit : ∀ a ∈ atoms, Holds a x₀) :
    ∃ z : ℝ → Fin n → ℝ, z 0 = x₀ ∧
      IsSolOn (field F) z 0 ((K : ℝ) * (((N + 1 : ℕ) : ℝ) * h)) ∧
      (∀ t ∈ Icc (0 : ℝ) ((K : ℝ) * (((N + 1 : ℕ) : ℝ) * h)), Within lo hi (z t)) ∧
      Within tlo thi (z ((K : ℝ) * (((N + 1 : ℕ) : ℝ) * h))) ∧
      ∀ a ∈ atoms, ∀ t ∈ Icc (0 : ℝ) ((K : ℝ) * (((N + 1 : ℕ) : ℝ) * h)), Holds a (z t) := by
  subst hK
  obtain ⟨z, hz0, hz, hW, hE⟩ := lode_certified hh hc (mem_boxL hx)
  refine ⟨z, hz0, by exact_mod_cast hz, by exact_mod_cast hW, by exact_mod_cast hE,
    fun a ha t ht => ?_⟩
  have hz' : IsSolOn (field F) z 0 (((rest.length + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * h)) := hz
  exact lift_sound hok hz' ha (hz0 ▸ hinit a ha) t (by exact_mod_cast ht)

/-- A coordinate with derivative `1` that starts at `0` is the time. `smooth_ode` adds such a
coordinate for a field that mentions `t`. -/
theorem time_of_sol {F : Fin n → MExpr n} {z : ℝ → Fin n → ℝ} {T : ℝ}
    (hz : IsSolOn (field F) z 0 T) {k : Fin n} (hk : F k = .const 1) (h0 : z 0 k = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, z t k = t := by
  have hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => z s k - s) 0 (Icc 0 T) t := by
    intro t ht
    have h := (hasDerivWithinAt_pi.mp (hz t ht) k).fun_sub (hasDerivWithinAt_id t (Icc 0 T))
    simpa [field, hk, MExpr.denote] using h
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => Elementary.right_of_Icc (hd t ⟨ht.1, ht.2.le⟩) ht)
  intro t ht
  have := hconst t ht
  simp only [h0, sub_zero] at this
  linarith

theorem inv_of_holds {a : Atom n} {x : Fin n → ℝ} (ha : a.kind = .inv) (h : Holds a x) :
    x a.k = (a.g.denote x)⁻¹ := by
  unfold Holds at h
  simp only [ha] at h
  exact eq_inv_of_mul_eq_one_left h

end Smooth.Dynamics.Lift
