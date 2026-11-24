module

public import Smooth.Dynamics.LyapunovN
public import Smooth.Dynamics.Flow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# Lifting Elementary ODEs (`Smooth.Dynamics.Lift`)

An ODE with `sin`, `cos`, `exp`, or division becomes polynomial after adding each such term as a
state variable. For example, `s = sin θ` and `c = cos θ` satisfy `s' = c θ'` and `c' = -s θ'`.
The polynomial integrator then applies unchanged.

The lifting theorems prove that the added variables really equal the functions they stand for:

- `sincos_lift`: `s = sin θ` and `c = cos θ`;
- `exp_lift`: `u = exp x`;
- `inv_lift`: `v * g = 1`, so `v = 1 / g` and `g` never vanishes.

`Lift.lift_sound` packages these for a whole polynomial system. A kernel-decidable check confirms
that each added row has the required form, and the theorem then transfers the identities from the
start to every time. An argument may use other added variables, so terms can nest.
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

end Smooth.Dynamics.Elementary

namespace Smooth.Dynamics.Lift

open Set Smooth.Multi Smooth.Dynamics.Flow Smooth.Dynamics.LyapunovN Smooth.Dynamics.Elementary

variable {n : ℕ}

/-! ### Structural checks -/

/-- Structural equality of expressions. -/
def beqE : MExpr n → MExpr n → Bool
  | .const p, .const q => decide (p = q)
  | .var i, .var j => decide (i = j)
  | .add a b, .add c d => beqE a c && beqE b d
  | .sub a b, .sub c d => beqE a c && beqE b d
  | .mul a b, .mul c d => beqE a c && beqE b d
  | _, _ => false

theorem eq_of_beqE : ∀ {a b : MExpr n}, beqE a b = true → a = b
  | .const p, .const q, h => by simp only [beqE, decide_eq_true_eq] at h; rw [h]
  | .var i, .var j, h => by simp only [beqE, decide_eq_true_eq] at h; rw [h]
  | .add a b, .add c d, h => by
      simp only [beqE, Bool.and_eq_true] at h; rw [eq_of_beqE h.1, eq_of_beqE h.2]
  | .sub a b, .sub c d, h => by
      simp only [beqE, Bool.and_eq_true] at h; rw [eq_of_beqE h.1, eq_of_beqE h.2]
  | .mul a b, .mul c d, h => by
      simp only [beqE, Bool.and_eq_true] at h; rw [eq_of_beqE h.1, eq_of_beqE h.2]
  | .const _, .var _, h | .const _, .add _ _, h | .const _, .sub _ _, h | .const _, .mul _ _, h
  | .var _, .const _, h | .var _, .add _ _, h | .var _, .sub _ _, h | .var _, .mul _ _, h
  | .add _ _, .const _, h | .add _ _, .var _, h | .add _ _, .sub _ _, h | .add _ _, .mul _ _, h
  | .sub _ _, .const _, h | .sub _ _, .var _, h | .sub _ _, .add _ _, h | .sub _ _, .mul _ _, h
  | .mul _ _, .const _, h | .mul _ _, .var _, h | .mul _ _, .add _ _, h | .mul _ _, .sub _ _, h =>
      by simp [beqE] at h

/-- Whether `e` mentions coordinate `i`. -/
def usesVar (i : Fin n) : MExpr n → Bool
  | .const _ => false
  | .var j => decide (j = i)
  | .add a b | .sub a b | .mul a b => usesVar i a || usesVar i b

theorem diff_eq_zero {i : Fin n} {e : MExpr n} (he : usesVar i e = false) (x : Fin n → ℝ) :
    (e.diff i).denote x = 0 := by
  induction e with
  | const q => simp [MExpr.diff, MExpr.denote]
  | var j =>
      simp only [usesVar, decide_eq_false_iff_not] at he
      simp [MExpr.diff, MExpr.denote, he]
  | add a b iha ihb =>
      simp only [usesVar, Bool.or_eq_false_iff] at he
      simp [MExpr.diff, MExpr.denote, iha he.1, ihb he.2]
  | sub a b iha ihb =>
      simp only [usesVar, Bool.or_eq_false_iff] at he
      simp [MExpr.diff, MExpr.denote, iha he.1, ihb he.2]
  | mul a b iha ihb =>
      simp only [usesVar, Bool.or_eq_false_iff] at he
      simp [MExpr.diff, MExpr.denote, iha he.1, ihb he.2]

/-- The rows of `F` that `e` uses, with zeros elsewhere. Two fields that agree on the coordinates
of `e` give the same restriction, so rows built from a partial field pass the check. -/
def mask (e : MExpr n) (F : Fin n → MExpr n) (i : Fin n) : MExpr n :=
  if usesVar i e then F i else .const 0

/-! ### Atoms -/

/-- The kind of an added variable. -/
inductive Kind where
  /-- `x k = sin g` and `x k2 = cos g`. -/
  | sincos
  /-- `x k = exp g`. -/
  | exp
  /-- `x k * g = 1`. -/
  | inv

/-- An added variable at index `k` (and `k2` for `cos`), standing for a function of `g`. -/
structure Atom (n : ℕ) where
  kind : Kind
  g : MExpr n
  k : Fin n
  k2 : Fin n

/-- The identity an atom stands for. -/
def Holds (a : Atom n) (x : Fin n → ℝ) : Prop :=
  match a.kind with
  | .sincos => x a.k = Real.sin (a.g.denote x) ∧ x a.k2 = Real.cos (a.g.denote x)
  | .exp => x a.k = Real.exp (a.g.denote x)
  | .inv => x a.k * a.g.denote x = 1

/-- The rows an atom requires in the field `F`. The argument `g` may use added coordinates too, so
atoms can nest: `sin (exp x)` adds `e = exp x`, then `sin e` and `cos e`. -/
def rows (F : Fin n → MExpr n) (a : Atom n) : MExpr n × MExpr n :=
  let w := (vdot a.g (mask a.g F)).normalize
  match a.kind with
  | .sincos => (.mul (.var a.k2) w, .mul (.sub (.const 0) (.var a.k)) w)
  | .exp => (.mul (.var a.k) w, .const 0)
  | .inv => (.mul (.sub (.const 0) (.mul (.var a.k) (.var a.k))) w, .const 0)

/-- Checks one atom's rows in the field `F`. -/
def atomOk (F : Fin n → MExpr n) (a : Atom n) : Bool :=
  beqE (F a.k) (rows F a).1 &&
    match a.kind with
    | .sincos => beqE (F a.k2) (rows F a).2
    | _ => true

/-- Checks every atom's rows in the field `F`. -/
def liftOk (F : Fin n → MExpr n) (atoms : List (Atom n)) : Bool :=
  atoms.all (atomOk F)

/-! ### Soundness -/

/-- The chain rule for a polynomial along a curve, within a set. -/
theorem hasDerivWithinAt_comp (e : MExpr n) {z : ℝ → Fin n → ℝ} {z' : Fin n → ℝ} {s : Set ℝ}
    {t : ℝ} (hz : ∀ i, HasDerivWithinAt (fun u => z u i) (z' i) s t) :
    HasDerivWithinAt (fun u => e.denote (z u)) (∑ i, (e.diff i).denote (z t) * z' i) s t := by
  induction e with
  | const q => simpa [MExpr.denote, MExpr.diff] using hasDerivWithinAt_const t s (q : ℝ)
  | var j => simpa only [MExpr.denote, MExpr.diff, MExpr.sum_indicator] using hz j
  | add a b iha ihb =>
      refine (iha.add ihb).congr_deriv ?_
      simp only [MExpr.denote, MExpr.diff, add_mul, Finset.sum_add_distrib]
  | sub a b iha ihb =>
      refine (iha.sub ihb).congr_deriv ?_
      simp only [MExpr.denote, MExpr.diff, sub_mul, Finset.sum_sub_distrib]
  | mul a b iha ihb =>
      refine (iha.mul ihb).congr_deriv ?_
      simp only [MExpr.denote, MExpr.diff, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
        (Finset.sum_congr rfl fun i _ => by ring)

theorem lift_sound {F : Fin n → MExpr n} {atoms : List (Atom n)}
    (hok : liftOk F atoms = true) {z : ℝ → Fin n → ℝ} {T : ℝ} (hz : IsSolOn (field F) z 0 T)
    {a : Atom n} (ha : a ∈ atoms) (h0 : Holds a (z 0)) : ∀ t ∈ Icc 0 T, Holds a (z t) := by
  simp only [liftOk, List.all_eq_true] at hok
  have hA := hok a ha
  simp only [atomOk, Bool.and_eq_true] at hA
  obtain ⟨hFk, hFk2⟩ := hA
  have hcomp : ∀ i, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => z s i) ((F i).denote (z t)) (Icc 0 T) t :=
    fun i t ht => hasDerivWithinAt_pi.mp (hz t ht) i
  let w : ℝ → ℝ := fun t => (vdot a.g (mask a.g F)).denote (z t)
  have hθ : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => a.g.denote (z s)) (w t) (Icc 0 T) t := by
    intro t ht
    refine (hasDerivWithinAt_comp a.g fun i => hcomp i t ht).congr_deriv ?_
    simp only [w, denote_vdot]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hi : usesVar i a.g
    · rw [diff_eq_zero hi, zero_mul, zero_mul]
    · simp only [mask, hi, ↓reduceIte]
  have hk' : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => z s a.k)
      ((rows F a).1.denote (z t)) (Icc 0 T) t := by
    intro t ht
    have h := hcomp a.k t ht
    rwa [eq_of_beqE hFk] at h
  have hwc : ContinuousOn w (Icc 0 T) :=
    (contDiff_denote _).continuous.comp_continuousOn hz.continuousOn
  unfold Holds at h0 ⊢
  cases hkind : a.kind with
  | sincos =>
      simp only [hkind] at h0 hFk2 ⊢
      have hk2' : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => z s a.k2)
          ((rows F a).2.denote (z t)) (Icc 0 T) t := by
        intro t ht
        have h := hcomp a.k2 t ht
        rwa [eq_of_beqE hFk2] at h
      simp only [rows, hkind, MExpr.denote, MExpr.denote_normalize] at hk' hk2'
      refine sincos_lift (w := w) hθ (fun t ht => ?_) (fun t ht => ?_) h0.1 h0.2
      · exact (hk' t ht).congr_deriv rfl
      · refine (hk2' t ht).congr_deriv ?_
        simp [w]
  | exp =>
      simp only [hkind] at h0 ⊢
      simp only [rows, hkind, MExpr.denote, MExpr.denote_normalize] at hk'
      exact exp_lift (w := w) hθ (fun t ht => (hk' t ht).congr_deriv rfl) h0
  | inv =>
      simp only [hkind] at h0 ⊢
      simp only [rows, hkind, MExpr.denote, MExpr.denote_normalize] at hk'
      exact inv_lift (w := w) hθ (fun t ht => (hk' t ht).congr_deriv (by simp [w])) hwc h0

end Smooth.Dynamics.Lift
