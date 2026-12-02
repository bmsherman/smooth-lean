module

public import Smooth.Core.Jet
public import Smooth.Interval.Elementary
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-!
# Verified Elementary Functions on Nested Taylor Jets (`Carrier`)

Implements arbitrary-order, arbitrary-nesting-depth Taylor jet evaluation and Mathlib soundness
proofs for:
- `pi`
- `exp`, `log`, `sqrt`
- `sin`, `cos`, `tan`, `atan`, `asin`, `acos`
- `sinh`, `cosh`, `tanh`

All ODE recurrences run in `O(d²)` per jet axis via `Jet.build` or via the exact
`derivJet` / `integrateJet` combinators.
-/

namespace Smooth.Carrier

open Smooth

private theorem contDiffAt_deriv_of_succ {k : Nat} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f t) : ContDiffAt ℝ k (deriv f) t :=
  hf.derivWithin le_rfl

private theorem eventually_diff_of_succ {k : Nat} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f t) : ∀ᶠ τ in nhds t, DifferentiableAt ℝ f τ := by
  have h1 : ContDiffAt ℝ (1 : Nat) f t := hf.of_le (by exact_mod_cast Nat.succ_pos k)
  filter_upwards [h1.eventually (by simp)] with τ hτ
  exact hτ.differentiableAt (by simp)

/-! ### Truncation, Differentiation, and Integration of Jets -/

/-- Truncate a degree `m + 1` jet down to degree `m`. -/
def trunc {ds : Shape} {m : Nat} (a : Carrier ((m + 1) :: ds)) : Carrier (m :: ds) :=
  Jet.ofFn a.smooth fun k => a.get ⟨k.1, by omega⟩

theorem soundAt_trunc {p : Nat} {ds : Shape} {m : Nat} {a : Carrier ((m + 1) :: ds)}
    {x₀ : DomPoint ((m + 1) :: ds)} {f : DomPoint ((m + 1) :: ds) → ℝ}
    (ha : SoundAt p ((m + 1) :: ds) a x₀ f) :
    SoundAt p (m :: ds) (trunc a) x₀ f := by
  rcases x₀ with ⟨t₀, y₀⟩
  refine ⟨by simpa [trunc] using ha.1, fun hsm => ?_⟩
  have hsa : a.smooth = true := by simpa [trunc] using hsm
  obtain ⟨hcont, hcd, hcoeff⟩ := ha.2 hsa
  refine ⟨hcont, ?_, fun k => by simpa [trunc] using hcoeff ⟨k.1, by omega⟩⟩
  filter_upwards [hcd] with y hy
  exact hy.of_le (by exact_mod_cast Nat.le_succ m)

/-- Termwise derivative of a degree `m + 1` jet, yielding a degree `m` jet for `deriv f`. -/
def derivJet (p : Nat) {ds : Shape} {m : Nat} (a : Carrier ((m + 1) :: ds)) : Carrier (m :: ds) :=
  Jet.ofFn a.smooth fun k =>
    scaleInterval p ds (SInterval.ofInt p ((k.1 + 1 : Nat) : Int)) (a.get ⟨k.1 + 1, by omega⟩)

theorem soundAt_derivJet_get {p : Nat} {ds : Shape} {m : Nat} {a : Carrier ((m + 1) :: ds)}
    {t₀ : ℝ} {y₀ : DomPoint ds} {f : ℝ × DomPoint ds → ℝ}
    (ha : SoundAt p ((m + 1) :: ds) a (t₀, y₀) f) (hsa : a.smooth = true) (k : Fin (m + 1)) :
    SoundAt p ds ((derivJet p a).get k) y₀
      (fun y => taylorCoeff k.1 (fun τ => deriv (fun σ => f (σ, y)) τ) t₀) := by
  obtain ⟨_, _, hcoeff⟩ := ha.2 hsa
  simp only [derivJet, Jet.get_ofFn]
  have hsc := soundAt_scaleInterval (r := ((k.1 + 1 : Nat) : ℝ))
    (by simpa using SInterval.mem_ofInt p ((k.1 + 1 : Nat) : Int))
    (hcoeff ⟨k.1 + 1, by omega⟩)
  have heq : (fun y => ((k.1 + 1 : Nat) : ℝ) * taylorCoeff (k.1 + 1) (fun τ => f (τ, y)) t₀) =
      (fun y => taylorCoeff k.1 (fun τ => deriv (fun σ => f (σ, y)) τ) t₀) := by
    funext y
    rw [taylorCoeff_succ]
    have hne : ((k.1 + 1 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.1)
    exact mul_div_cancel₀ _ hne
  rwa [heq] at hsc

theorem soundAt_derivJet {p : Nat} {ds : Shape} {m : Nat} {a : Carrier ((m + 1) :: ds)}
    {t₀ : ℝ} {y₀ : DomPoint ds} {f : ℝ × DomPoint ds → ℝ}
    (ha : SoundAt p ((m + 1) :: ds) a (t₀, y₀) f) (hsa : a.smooth = true)
    (hcont_d : ContinuousAt (fun q : ℝ × DomPoint ds => deriv (fun τ => f (τ, q.2)) q.1) (t₀, y₀)) :
    SoundAt p (m :: ds) (derivJet p a) (t₀, y₀)
      (fun q => deriv (fun τ => f (τ, q.2)) q.1) := by
  obtain ⟨_, hcd, _⟩ := ha.2 hsa
  have hk_sound := soundAt_derivJet_get ha hsa
  refine ⟨by simpa using hk_sound ⟨0, Nat.zero_lt_succ m⟩, fun _ => ?_⟩
  refine ⟨hcont_d, ?_, hk_sound⟩
  filter_upwards [hcd] with y hy
  exact contDiffAt_deriv_of_succ hy

/-- Termwise integration of a degree `m` jet `dh` for `deriv h` with constant term `v0` for `h`,
    producing a degree `m + 1` jet for `h`. -/
def integrateJet (p : Nat) {ds : Shape} {m : Nat}
    (v0 : Carrier ds) (dh : Carrier (m :: ds)) : Carrier ((m + 1) :: ds) :=
  Jet.ofFn dh.smooth fun k =>
    if hk : k.1 = 0 then v0
    else scaleRat p ds (1 / (k.1 : ℚ)) (dh.get ⟨k.1 - 1, by omega⟩)

theorem soundAt_integrateJet_of_coeffs {p : Nat} {ds : Shape} {m : Nat}
    {v0 : Carrier ds} {dh : Carrier (m :: ds)}
    {t₀ : ℝ} {y₀ : DomPoint ds} {h : ℝ × DomPoint ds → ℝ}
    (hv0 : SoundAt p ds v0 y₀ (fun y => h (t₀, y)))
    (hcoeff_dh : dh.smooth = true → ∀ k : Fin (m + 1),
      SoundAt p ds (dh.get k) y₀ (fun y => taylorCoeff k.1 (fun τ => deriv (fun σ => h (σ, y)) τ) t₀))
    (hcont : dh.smooth = true → ContinuousAt h (t₀, y₀))
    (hcd : dh.smooth = true → ∀ᶠ y in nhds y₀, ContDiffAt ℝ (m + 1) (fun τ => h (τ, y)) t₀) :
    SoundAt p ((m + 1) :: ds) (integrateJet p v0 dh) (t₀, y₀) h := by
  refine ⟨by simpa [integrateJet] using hv0, fun hsm => ?_⟩
  have hsdh : dh.smooth = true := by simpa [integrateJet] using hsm
  refine ⟨hcont hsdh, hcd hsdh, fun k => ?_⟩
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
      simp only [integrateJet, Jet.get_ofFn, ↓reduceDIte, taylorCoeff_zero]
      exact hv0
  | succ j =>
      simp only [integrateJet, Jet.get_ofFn, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      have hsc := soundAt_scaleRat (p := p) (1 / ((j + 1 : Nat) : ℚ)) (hcoeff_dh hsdh ⟨j, by omega⟩)
      have heq : (fun y => ((1 / ((j + 1 : Nat) : ℚ) : ℚ) : ℝ) *
          taylorCoeff j (fun τ => deriv (fun σ => h (σ, y)) τ) t₀) =
          (fun y => taylorCoeff (j + 1) (fun τ => h (τ, y)) t₀) := by
        funext y
        rw [taylorCoeff_succ]
        push_cast
        ring
      rwa [heq] at hsc

theorem soundAt_integrateJet {p : Nat} {ds : Shape} {m : Nat}
    {v0 : Carrier ds} {dh : Carrier (m :: ds)}
    {t₀ : ℝ} {y₀ : DomPoint ds} {h : ℝ × DomPoint ds → ℝ}
    (hv0 : SoundAt p ds v0 y₀ (fun y => h (t₀, y)))
    (hdh : SoundAt p (m :: ds) dh (t₀, y₀) (fun q => deriv (fun τ => h (τ, q.2)) q.1))
    (hcont : dh.smooth = true → ContinuousAt h (t₀, y₀))
    (hcd : dh.smooth = true → ∀ᶠ y in nhds y₀, ContDiffAt ℝ (m + 1) (fun τ => h (τ, y)) t₀) :
    SoundAt p ((m + 1) :: ds) (integrateJet p v0 dh) (t₀, y₀) h :=
  soundAt_integrateJet_of_coeffs hv0 (fun hsdh => (hdh.2 hsdh).2.2) hcont hcd

/-! ### Univariate Taylor ODE Identities -/

/-- General Taylor-coefficient recurrence for first-order ODEs `h' = f' * g`. -/
theorem taylorCoeff_ode_succ {k : Nat} {f g h : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f t) (hg : ContDiffAt ℝ k g t)
    (hode : deriv h =ᶠ[nhds t] fun τ => deriv f τ * g τ) :
    taylorCoeff (k + 1) h t =
      (1 / ((k + 1 : Nat) : ℝ)) *
        ∑ j ∈ Finset.range (k + 1),
          ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) f t * taylorCoeff (k - j) g t := by
  rw [taylorCoeff_succ, taylorCoeff_congr hode,
    taylorCoeff_mul (contDiffAt_deriv_of_succ hf) hg, div_eq_inv_mul, one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h1 : taylorCoeff j (deriv f) t = ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) f t := by
    rw [taylorCoeff_succ]
    exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))).symm
  rw [h1]

/-- General Taylor-coefficient recurrence for implicit division ODEs `h' * g = f'`. -/
theorem taylorCoeff_divOde_succ {k : Nat} {f g h : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ k g t) (hh : ContDiffAt ℝ (k + 1) h t)
    (hg0 : g t ≠ 0) (hode : (fun τ => deriv h τ * g τ) =ᶠ[nhds t] deriv f) :
    taylorCoeff (k + 1) h t =
      (g t)⁻¹ * (taylorCoeff (k + 1) f t -
        (1 / ((k + 1 : Nat) : ℝ)) *
          ∑ j ∈ Finset.range k,
            ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) h t * taylorCoeff (k - j) g t) := by
  have hmul : taylorCoeff k (deriv f) t =
      ∑ j ∈ Finset.range (k + 1),
        taylorCoeff j (deriv h) t * taylorCoeff (k - j) g t := by
    rw [← taylorCoeff_congr hode, taylorCoeff_mul (contDiffAt_deriv_of_succ hh) hg]
  rw [Finset.sum_range_succ] at hmul
  simp only [Nat.sub_self, taylorCoeff_zero] at hmul
  have h1 : ∀ m, taylorCoeff m (deriv h) t =
      ((m + 1 : Nat) : ℝ) * taylorCoeff (m + 1) h t := fun m => by
    rw [taylorCoeff_succ]
    exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))).symm
  have h2 : taylorCoeff k (deriv f) t = ((k + 1 : Nat) : ℝ) * taylorCoeff (k + 1) f t := by
    rw [taylorCoeff_succ]
    exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))).symm
  rw [h2, h1 k] at hmul
  have hsum : ∑ j ∈ Finset.range k, taylorCoeff j (deriv h) t * taylorCoeff (k - j) g t =
      ∑ j ∈ Finset.range k,
        ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) h t * taylorCoeff (k - j) g t := by
    apply Finset.sum_congr rfl; intro j _; rw [h1 j]
  rw [hsum] at hmul
  have hk1 : ((k + 1 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hg0, hk1]
  linarith

private theorem taylorCoeff_exp_succ {k : Nat} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f t) :
    taylorCoeff (k + 1) (fun τ => Real.exp (f τ)) t =
      (1 / ((k + 1 : Nat) : ℝ)) *
        ∑ j ∈ Finset.range (k + 1),
          ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) f t *
            taylorCoeff (k - j) (fun τ => Real.exp (f τ)) t :=
  taylorCoeff_ode_succ hf
    (Real.contDiff_exp.contDiffAt.comp t (hf.of_le (by exact_mod_cast Nat.le_succ k)))
    (by filter_upwards [eventually_diff_of_succ hf] with τ hτ; rw [hτ.hasDerivAt.exp.deriv, mul_comm])

private theorem taylorCoeff_sin_succ {k : Nat} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f t) :
    taylorCoeff (k + 1) (fun τ => Real.sin (f τ)) t =
      (1 / ((k + 1 : Nat) : ℝ)) *
        ∑ j ∈ Finset.range (k + 1),
          ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) f t *
            taylorCoeff (k - j) (fun τ => Real.cos (f τ)) t :=
  taylorCoeff_ode_succ hf
    (Real.contDiff_cos.contDiffAt.comp t (hf.of_le (by exact_mod_cast Nat.le_succ k)))
    (by filter_upwards [eventually_diff_of_succ hf] with τ hτ; rw [hτ.hasDerivAt.sin.deriv, mul_comm])

private theorem taylorCoeff_cos_succ {k : Nat} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f t) :
    taylorCoeff (k + 1) (fun τ => Real.cos (f τ)) t =
      -((1 / ((k + 1 : Nat) : ℝ)) *
        ∑ j ∈ Finset.range (k + 1),
          ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) f t *
            taylorCoeff (k - j) (fun τ => Real.sin (f τ)) t) := by
  have h := taylorCoeff_ode_succ (h := fun τ => -Real.cos (f τ)) (g := fun τ => Real.sin (f τ)) hf
    (Real.contDiff_sin.contDiffAt.comp t (hf.of_le (by exact_mod_cast Nat.le_succ k)))
    (by
      filter_upwards [eventually_diff_of_succ hf] with τ hτ
      have hd : HasDerivAt (fun σ => -Real.cos (f σ)) (-(-(Real.sin (f τ) * deriv f τ))) τ := by
        simpa [Pi.neg_def, neg_mul] using hτ.hasDerivAt.cos.neg
      rw [hd.deriv]; ring)
  rw [taylorCoeff_neg] at h
  linarith

private theorem taylorCoeff_sinh_succ {k : Nat} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f t) :
    taylorCoeff (k + 1) (fun τ => Real.sinh (f τ)) t =
      (1 / ((k + 1 : Nat) : ℝ)) *
        ∑ j ∈ Finset.range (k + 1),
          ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) f t *
            taylorCoeff (k - j) (fun τ => Real.cosh (f τ)) t :=
  taylorCoeff_ode_succ hf
    (Real.contDiff_cosh.contDiffAt.comp t (hf.of_le (by exact_mod_cast Nat.le_succ k)))
    (by filter_upwards [eventually_diff_of_succ hf] with τ hτ; rw [hτ.hasDerivAt.sinh.deriv, mul_comm])

private theorem taylorCoeff_cosh_succ {k : Nat} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f t) :
    taylorCoeff (k + 1) (fun τ => Real.cosh (f τ)) t =
      (1 / ((k + 1 : Nat) : ℝ)) *
        ∑ j ∈ Finset.range (k + 1),
          ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) f t *
            taylorCoeff (k - j) (fun τ => Real.sinh (f τ)) t :=
  taylorCoeff_ode_succ hf
    (Real.contDiff_sinh.contDiffAt.comp t (hf.of_le (by exact_mod_cast Nat.le_succ k)))
    (by filter_upwards [eventually_diff_of_succ hf] with τ hτ; rw [hτ.hasDerivAt.cosh.deriv, mul_comm])

private theorem taylorCoeff_sqrt_succ {k : Nat} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f t) (hpos : 0 < f t) :
    taylorCoeff (k + 1) (fun τ => Real.sqrt (f τ)) t =
      (2 * Real.sqrt (f t))⁻¹ *
        (taylorCoeff (k + 1) f t -
          ∑ j ∈ Finset.range k,
            taylorCoeff (j + 1) (fun τ => Real.sqrt (f τ)) t *
              taylorCoeff (k - j) (fun τ => Real.sqrt (f τ)) t) := by
  have hsq : ContDiffAt ℝ (k + 1) (fun τ => Real.sqrt (f τ)) t :=
    hf.sqrt (ne_of_gt hpos)
  have hev : (fun τ => Real.sqrt (f τ) * Real.sqrt (f τ)) =ᶠ[nhds t] f := by
    filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hpos] with τ hτ
    exact Real.mul_self_sqrt hτ.le
  have hmul : taylorCoeff (k + 1) f t =
      ∑ i ∈ Finset.range (k + 2),
        taylorCoeff i (fun τ => Real.sqrt (f τ)) t *
          taylorCoeff (k + 1 - i) (fun τ => Real.sqrt (f τ)) t := by
    rw [← taylorCoeff_congr hev, taylorCoeff_mul hsq hsq]
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hmul
  simp only [taylorCoeff_zero, Nat.sub_zero, Nat.sub_self] at hmul
  have hsub : ∀ j ∈ Finset.range k, k + 1 - (j + 1) = k - j := fun j _ => by omega
  have hmid : ∑ j ∈ Finset.range k,
      taylorCoeff (j + 1) (fun τ => Real.sqrt (f τ)) t *
        taylorCoeff (k + 1 - (j + 1)) (fun τ => Real.sqrt (f τ)) t =
      ∑ j ∈ Finset.range k,
        taylorCoeff (j + 1) (fun τ => Real.sqrt (f τ)) t *
          taylorCoeff (k - j) (fun τ => Real.sqrt (f τ)) t := by
    apply Finset.sum_congr rfl; intro j hj; rw [hsub j hj]
  rw [hmid] at hmul
  have h2r : 2 * Real.sqrt (f t) ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hpos))
  have hsolve : 2 * Real.sqrt (f t) * taylorCoeff (k + 1) (fun τ => Real.sqrt (f τ)) t =
      taylorCoeff (k + 1) f t -
        ∑ j ∈ Finset.range k,
          taylorCoeff (j + 1) (fun τ => Real.sqrt (f τ)) t *
            taylorCoeff (k - j) (fun τ => Real.sqrt (f τ)) t := by
    linarith
  calc taylorCoeff (k + 1) (fun τ => Real.sqrt (f τ)) t
      = (2 * Real.sqrt (f t))⁻¹ *
          (2 * Real.sqrt (f t) * taylorCoeff (k + 1) (fun τ => Real.sqrt (f τ)) t) := by
          rw [← mul_assoc, inv_mul_cancel₀ h2r, one_mul]
    _ = _ := by rw [hsolve]

/-! ### Elementary Operations on `Carrier s` -/

/-- Constant `π` on `Carrier s`. -/
def pi (p terms : Nat) (s : Shape) : Carrier s :=
  ofSInterval s (SInterval.pi p terms)

theorem soundAt_pi (p terms : Nat) (s : Shape) (x₀ : DomPoint s) :
    SoundAt p s (pi p terms s) x₀ (fun _ => Real.pi) :=
  soundAt_ofSInterval (SInterval.mem_pi p terms) x₀

/-- Exponential `exp` on `Carrier s` (`O(d²)` ODE recurrence). -/
def exp (p terms : Nat) : (s : Shape) → Carrier s → Carrier s
  | [], I => SInterval.exp p terms I
  | d :: ds, a =>
      let e0 := exp p terms ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
      if !a.smooth then
        Jet.ofFn false fun k => if k.1 = 0 then e0 else realLine ds
      else
        Jet.build true fun k hk prev hsz =>
          match k with
          | 0 => e0
          | m + 1 =>
              let s := sumRange ds (m + 1) fun j hj =>
                let uTerm := scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                  (a.get ⟨j + 1, by omega⟩)
                mul p ds uTerm (prev[m - j]'(by omega))
              scaleRat p ds (1 / (m + 1 : ℚ)) s

theorem soundAt_exp {p terms : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (exp p terms s a) x₀ (fun x => Real.exp (f x)) := by
  induction s with
  | nil =>
      cases x₀
      simpa [SoundAt, exp] using SInterval.mem_exp ha
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      unfold exp
      dsimp only
      by_cases hsa : a.smooth = true
      · simp only [hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hconta, hcda, hca⟩ := ha.2 hsa
        have he0 := ih ha.1
        have hcoeff : ∀ (k : Fin (d + 1)),
            SoundAt p ds
              ((Jet.build true fun k hk prev hsz =>
                match k with
                | 0 => exp p terms ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
                | m + 1 =>
                    scaleRat p ds (1 / (m + 1 : ℚ))
                      (sumRange ds (m + 1) fun j hj =>
                        mul p ds (scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                          (a.get ⟨j + 1, by omega⟩)) (prev[m - j]'(by omega)))).get k)
              y₀ (fun y => taylorCoeff k.1 (fun τ => Real.exp (f (τ, y))) t₀) := by
          intro ⟨k, hk⟩
          induction k using Nat.strong_induction_on with
          | ind k ihk =>
              obtain ⟨prev, hp, hprev, hval⟩ := Jet.get_build true
                (fun k hk prev hsz =>
                  match k with
                  | 0 => exp p terms ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
                  | m + 1 =>
                      scaleRat p ds (1 / (m + 1 : ℚ))
                        (sumRange ds (m + 1) fun j hj =>
                          mul p ds (scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                            (a.get ⟨j + 1, by omega⟩)) (prev[m - j]'(by omega))))
                ⟨k, hk⟩
              rw [hval]
              cases k with
              | zero => simpa using he0
              | succ m =>
                  dsimp only
                  have hmk : m + 1 < d + 1 := hk
                  have hp' : prev.size = m + 1 := hp
                  have hterms := soundAt_sumRange (p := p) (s := ds) (n := m + 1) (x₀ := y₀)
                    (fun j hj => mul p ds (scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                      (a.get ⟨j + 1, by omega⟩)) (prev[m - j]'(by omega)))
                    (fun j y => ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) (fun τ => f (τ, y)) t₀ *
                      taylorCoeff (m - j) (fun τ => Real.exp (f (τ, y))) t₀)
                    (fun j hj => by
                      have hprev_eq := hprev ⟨m - j, by omega⟩ (by change m - j < m + 1; omega)
                      rw [hprev_eq]
                      exact soundAt_mul
                        (soundAt_scaleInterval (by simpa using SInterval.mem_ofInt p ((j + 1 : Nat) : Int))
                          (hca ⟨j + 1, by omega⟩))
                        (ihk (m - j) (by omega) (by omega)))
                  have hsc := soundAt_scaleRat (p := p) (1 / (m + 1 : ℚ)) hterms
                  refine soundAt_congr ?_ hsc
                  filter_upwards [hcda] with y hya
                  have hle : ((m + 1 : Nat) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
                    exact_mod_cast Nat.lt_succ_iff.mp hk
                  have hrec := taylorCoeff_exp_succ (hya.of_le hle)
                  simpa [Nat.cast_add, Nat.cast_one] using hrec.symm
        refine ⟨by simpa using hcoeff ⟨0, Nat.zero_lt_succ d⟩, fun _ => ?_⟩
        refine ⟨Real.continuous_exp.continuousAt.comp hconta, ?_, hcoeff⟩
        filter_upwards [hcda] with y hya
        exact Real.contDiff_exp.contDiffAt.comp t₀ hya
      · simp only [hsa, Bool.not_false, ↓reduceIte]
        refine ⟨by simpa using ih ha.1, fun h => by simp at h⟩

/-- Shared `O(d²)` coupled ODE jet builder for `(u, v)` with `u' = f' * v` and
    `v' = ± f' * u` (negated when `negSecond = true`, i.e. `(sin, cos)` vs `(sinh, cosh)`). -/
def coupledOdeJet (p : Nat) (negSecond : Bool) {d : Nat} {ds : Shape}
    (a : Carrier (d :: ds)) (pair0 : Carrier ds × Carrier ds) :
    Carrier (d :: ds) × Carrier (d :: ds) :=
  if !a.smooth then
    (Jet.ofFn false fun k => if k.1 = 0 then pair0.1 else realLine ds,
     Jet.ofFn false fun k => if k.1 = 0 then pair0.2 else realLine ds)
  else
    let pairJet : Jet (Carrier ds × Carrier ds) d :=
      Jet.build true fun k hk prev hsz =>
        match k with
        | 0 => pair0
        | m + 1 =>
            let s1 := sumRange ds (m + 1) fun j hj =>
              let uTerm := scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                (a.get ⟨j + 1, by omega⟩)
              mul p ds uTerm (prev[m - j]'(by omega)).2
            let s2 := sumRange ds (m + 1) fun j hj =>
              let uTerm := scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                (a.get ⟨j + 1, by omega⟩)
              mul p ds uTerm (prev[m - j]'(by omega)).1
            let c1 := scaleRat p ds (1 / (m + 1 : ℚ)) s1
            let c2 := scaleRat p ds (1 / (m + 1 : ℚ)) s2
            (c1, if negSecond then neg ds c2 else c2)
    (Jet.ofFn true fun k => (pairJet.get k).1,
     Jet.ofFn true fun k => (pairJet.get k).2)

private theorem soundAt_coupledOdeJet {p : Nat} {negSecond : Bool} {d : Nat} {ds : Shape}
    {a : Carrier (d :: ds)} {pair0 : Carrier ds × Carrier ds}
    {t₀ : ℝ} {y₀ : DomPoint ds} {f : ℝ × DomPoint ds → ℝ} {U V : ℝ → ℝ}
    (ha : SoundAt p (d :: ds) a (t₀, y₀) f)
    (hp0 : SoundAt p ds pair0.1 y₀ (fun y => U (f (t₀, y))) ∧
           SoundAt p ds pair0.2 y₀ (fun y => V (f (t₀, y))))
    (hUcont : Continuous U) (hVcont : Continuous V)
    (hUcd : ∀ n : Nat, ∀ x : ℝ, ContDiffAt ℝ n U x)
    (hVcd : ∀ n : Nat, ∀ x : ℝ, ContDiffAt ℝ n V x)
    (hUrec : ∀ (m : Nat) (g : ℝ → ℝ), ContDiffAt ℝ (m + 1) g t₀ →
      taylorCoeff (m + 1) (fun τ => U (g τ)) t₀ =
        (1 / ((m + 1 : Nat) : ℝ)) *
          ∑ j ∈ Finset.range (m + 1),
            ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) g t₀ *
              taylorCoeff (m - j) (fun τ => V (g τ)) t₀)
    (hVrec : ∀ (m : Nat) (g : ℝ → ℝ), ContDiffAt ℝ (m + 1) g t₀ →
      taylorCoeff (m + 1) (fun τ => V (g τ)) t₀ =
        (if negSecond then -1 else 1) * ((1 / ((m + 1 : Nat) : ℝ)) *
          ∑ j ∈ Finset.range (m + 1),
            ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) g t₀ *
              taylorCoeff (m - j) (fun τ => U (g τ)) t₀)) :
    SoundAt p (d :: ds) (coupledOdeJet p negSecond a pair0).1 (t₀, y₀) (fun x => U (f x)) ∧
    SoundAt p (d :: ds) (coupledOdeJet p negSecond a pair0).2 (t₀, y₀) (fun x => V (f x)) := by
  unfold coupledOdeJet
  by_cases hsa : a.smooth = true
  · simp only [hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hconta, hcda, hca⟩ := ha.2 hsa
    obtain ⟨hs0, hc0⟩ := hp0
    let step : (k : Nat) → (hk : k ≤ d) → (prev : Array (Carrier ds × Carrier ds)) →
        prev.size = k → Carrier ds × Carrier ds :=
      fun k hk prev hsz =>
        match k with
        | 0 => pair0
        | m + 1 =>
            let s1 := sumRange ds (m + 1) fun j hj =>
              let uTerm := scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                (a.get ⟨j + 1, by omega⟩)
              mul p ds uTerm (prev[m - j]'(by omega)).2
            let s2 := sumRange ds (m + 1) fun j hj =>
              let uTerm := scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                (a.get ⟨j + 1, by omega⟩)
              mul p ds uTerm (prev[m - j]'(by omega)).1
            let c1 := scaleRat p ds (1 / (m + 1 : ℚ)) s1
            let c2 := scaleRat p ds (1 / (m + 1 : ℚ)) s2
            (c1, if negSecond then neg ds c2 else c2)
    have hcoeff : ∀ (k : Fin (d + 1)),
        SoundAt p ds ((Jet.build true step).get k).1 y₀
          (fun y => taylorCoeff k.1 (fun τ => U (f (τ, y))) t₀) ∧
        SoundAt p ds ((Jet.build true step).get k).2 y₀
          (fun y => taylorCoeff k.1 (fun τ => V (f (τ, y))) t₀) := by
      intro ⟨k, hk⟩
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
          obtain ⟨prev, hp, hprev, hval⟩ := Jet.get_build true step ⟨k, hk⟩
          rw [hval]
          cases k with
          | zero => exact ⟨by simpa [step] using hs0, by simpa [step] using hc0⟩
          | succ m =>
              dsimp only [step]
              have hmk : m + 1 < d + 1 := hk
              have hp' : prev.size = m + 1 := hp
              constructor
              · have hterms := soundAt_sumRange (p := p) (s := ds) (n := m + 1) (x₀ := y₀)
                  (fun j hj => mul p ds (scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                    (a.get ⟨j + 1, by omega⟩)) (prev[m - j]'(by omega)).2)
                  (fun j y => ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) (fun τ => f (τ, y)) t₀ *
                    taylorCoeff (m - j) (fun τ => V (f (τ, y))) t₀)
                  (fun j hj => by
                    have hprev_eq := hprev ⟨m - j, by omega⟩ (by change m - j < m + 1; omega)
                    rw [hprev_eq]
                    exact soundAt_mul
                      (soundAt_scaleInterval (by simpa using SInterval.mem_ofInt p ((j + 1 : Nat) : Int))
                        (hca ⟨j + 1, by omega⟩))
                      (ihk (m - j) (by omega) (by omega)).2)
                have hsc := soundAt_scaleRat (p := p) (1 / (m + 1 : ℚ)) hterms
                refine soundAt_congr ?_ hsc
                filter_upwards [hcda] with y hya
                have hle : ((m + 1 : Nat) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
                  exact_mod_cast Nat.lt_succ_iff.mp hk
                simpa [Nat.cast_add, Nat.cast_one] using (hUrec m _ (hya.of_le hle)).symm
              · have hterms := soundAt_sumRange (p := p) (s := ds) (n := m + 1) (x₀ := y₀)
                  (fun j hj => mul p ds (scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                    (a.get ⟨j + 1, by omega⟩)) (prev[m - j]'(by omega)).1)
                  (fun j y => ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) (fun τ => f (τ, y)) t₀ *
                    taylorCoeff (m - j) (fun τ => U (f (τ, y))) t₀)
                  (fun j hj => by
                    have hprev_eq := hprev ⟨m - j, by omega⟩ (by change m - j < m + 1; omega)
                    rw [hprev_eq]
                    exact soundAt_mul
                      (soundAt_scaleInterval (by simpa using SInterval.mem_ofInt p ((j + 1 : Nat) : Int))
                        (hca ⟨j + 1, by omega⟩))
                      (ihk (m - j) (by omega) (by omega)).1)
                have hsc0 := soundAt_scaleRat (p := p) (1 / (m + 1 : ℚ)) hterms
                cases negSecond with
                | false =>
                    refine soundAt_congr ?_ hsc0
                    filter_upwards [hcda] with y hya
                    have hle : ((m + 1 : Nat) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
                      exact_mod_cast Nat.lt_succ_iff.mp hk
                    simpa [Nat.cast_add, Nat.cast_one] using (hVrec m _ (hya.of_le hle)).symm
                | true =>
                    refine soundAt_congr ?_ (soundAt_neg hsc0)
                    filter_upwards [hcda] with y hya
                    have hle : ((m + 1 : Nat) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
                      exact_mod_cast Nat.lt_succ_iff.mp hk
                    simpa [Nat.cast_add, Nat.cast_one] using (hVrec m _ (hya.of_le hle)).symm
    constructor
    · refine ⟨by simpa [step] using (hcoeff ⟨0, Nat.zero_lt_succ d⟩).1, fun _ => ?_⟩
      refine ⟨hUcont.continuousAt.comp hconta, ?_, fun k => by simpa [step] using (hcoeff k).1⟩
      filter_upwards [hcda] with y hya
      exact (hUcd d (f (t₀, y))).comp t₀ hya
    · refine ⟨by simpa [step] using (hcoeff ⟨0, Nat.zero_lt_succ d⟩).2, fun _ => ?_⟩
      refine ⟨hVcont.continuousAt.comp hconta, ?_, fun k => by simpa [step] using (hcoeff k).2⟩
      filter_upwards [hcda] with y hya
      exact (hVcd d (f (t₀, y))).comp t₀ hya
  · simp only [hsa, Bool.not_false, ↓reduceIte]
    exact ⟨⟨by simpa using hp0.1, fun h => by simp at h⟩,
           ⟨by simpa using hp0.2, fun h => by simp at h⟩⟩

/-- Simultaneous `(sin, cos)` on `Carrier s` (`O(d²)` coupled ODE recurrence). -/
def sinCos (p terms : Nat) : (s : Shape) → Carrier s → Carrier s × Carrier s
  | [], I => (SInterval.sin p terms I, SInterval.cos p terms I)
  | d :: ds, a =>
      coupledOdeJet p true a (sinCos p terms ds (a.get ⟨0, Nat.zero_lt_succ d⟩))

def sin (p terms : Nat) (s : Shape) (a : Carrier s) : Carrier s := (sinCos p terms s a).1
def cos (p terms : Nat) (s : Shape) (a : Carrier s) : Carrier s := (sinCos p terms s a).2

theorem soundAt_sinCos {p terms : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (sinCos p terms s a).1 x₀ (fun x => Real.sin (f x)) ∧
    SoundAt p s (sinCos p terms s a).2 x₀ (fun x => Real.cos (f x)) := by
  induction s with
  | nil =>
      cases x₀
      exact ⟨by simpa [SoundAt, sinCos] using SInterval.mem_sin ha,
             by simpa [SoundAt, sinCos] using SInterval.mem_cos ha⟩
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      exact soundAt_coupledOdeJet ha (ih ha.1)
        Real.continuous_sin Real.continuous_cos
        (fun _ _ => Real.contDiff_sin.contDiffAt) (fun _ _ => Real.contDiff_cos.contDiffAt)
        (fun _ _ hg => taylorCoeff_sin_succ hg)
        (fun _ _ hg => by simpa using taylorCoeff_cos_succ hg)

theorem soundAt_sin {p terms : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (sin p terms s a) x₀ (fun x => Real.sin (f x)) :=
  (soundAt_sinCos ha).1

theorem soundAt_cos {p terms : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (cos p terms s a) x₀ (fun x => Real.cos (f x)) :=
  (soundAt_sinCos ha).2

/-- Tangent `tan = sin / cos` on `Carrier s`. Delegates scalar intervals directly to `SInterval.tan`. -/
def tan (p terms : Nat) : (s : Shape) → Carrier s → Carrier s
  | [], I => SInterval.tan p terms I
  | d :: ds, a =>
      let sc := sinCos p terms (d :: ds) a
      div p (d :: ds) sc.1 sc.2

theorem soundAt_tan {p terms : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (tan p terms s a) x₀ (fun x => Real.tan (f x)) := by
  cases s with
  | nil =>
      cases x₀
      simpa [SoundAt, tan] using SInterval.mem_tan ha
  | cons d ds =>
      unfold tan
      dsimp only
      have h := soundAt_div (soundAt_sinCos (terms := terms) ha).1 (soundAt_sinCos (terms := terms) ha).2
      have heq : (fun x => Real.sin (f x) / Real.cos (f x)) = (fun x => Real.tan (f x)) := by
        funext x; exact (Real.tan_eq_sin_div_cos (f x)).symm
      rwa [heq] at h

/-- Simultaneous `(sinh, cosh)` on `Carrier s`. -/
def sinhCosh (p terms : Nat) : (s : Shape) → Carrier s → Carrier s × Carrier s
  | [], I => (SInterval.sinh p terms I, SInterval.cosh p terms I)
  | d :: ds, a =>
      coupledOdeJet p false a (sinhCosh p terms ds (a.get ⟨0, Nat.zero_lt_succ d⟩))

def sinh (p terms : Nat) (s : Shape) (a : Carrier s) : Carrier s := (sinhCosh p terms s a).1
def cosh (p terms : Nat) (s : Shape) (a : Carrier s) : Carrier s := (sinhCosh p terms s a).2

theorem soundAt_sinhCosh {p terms : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (sinhCosh p terms s a).1 x₀ (fun x => Real.sinh (f x)) ∧
    SoundAt p s (sinhCosh p terms s a).2 x₀ (fun x => Real.cosh (f x)) := by
  induction s with
  | nil =>
      cases x₀
      exact ⟨by simpa [SoundAt, sinhCosh] using SInterval.mem_sinh ha,
             by simpa [SoundAt, sinhCosh] using SInterval.mem_cosh ha⟩
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      exact soundAt_coupledOdeJet ha (ih ha.1)
        Real.continuous_sinh Real.continuous_cosh
        (fun _ _ => Real.contDiff_sinh.contDiffAt) (fun _ _ => Real.contDiff_cosh.contDiffAt)
        (fun _ _ hg => taylorCoeff_sinh_succ hg)
        (fun _ _ hg => by simpa using taylorCoeff_cosh_succ hg)

theorem soundAt_sinh {p terms : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (sinh p terms s a) x₀ (fun x => Real.sinh (f x)) :=
  (soundAt_sinhCosh ha).1

theorem soundAt_cosh {p terms : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (cosh p terms s a) x₀ (fun x => Real.cosh (f x)) :=
  (soundAt_sinhCosh ha).2

/-- Hyperbolic tangent `tanh = sinh / cosh` on `Carrier s`. Delegates scalar intervals directly to `SInterval.tanh`. -/
def tanh (p terms : Nat) : (s : Shape) → Carrier s → Carrier s
  | [], I => SInterval.tanh p terms I
  | d :: ds, a =>
      let sc := sinhCosh p terms (d :: ds) a
      div p (d :: ds) sc.1 sc.2

theorem soundAt_tanh {p terms : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (tanh p terms s a) x₀ (fun x => Real.tanh (f x)) := by
  cases s with
  | nil =>
      cases x₀
      simpa [SoundAt, tanh] using SInterval.mem_tanh ha
  | cons d ds =>
      unfold tanh
      dsimp only
      have h := soundAt_div (soundAt_sinhCosh (terms := terms) ha).1 (soundAt_sinhCosh (terms := terms) ha).2
      have heq : (fun x => Real.sinh (f x) / Real.cosh (f x)) = (fun x => Real.tanh (f x)) := by
        funext x; exact (Real.tanh_eq_sinh_div_cosh (f x)).symm
      rwa [heq] at h

/-- Square root `sqrt` on `Carrier s` (`O(d²)` algebraic recurrence when strictly positive). -/
def sqrt (p : Nat) : (s : Shape) → Carrier s → Carrier s
  | [], I => SInterval.sqrt p I
  | d :: ds, a =>
      let v0 := valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
      let r0 := sqrt p ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
      let ok := a.smooth && v0.isPos
      if !ok then
        Jet.ofFn false fun k => if k.1 = 0 then r0 else realLine ds
      else
        let inv2r0 := recip p ds (scaleInterval p ds (SInterval.ofInt p 2) r0)
        Jet.build true fun k hk prev hsz =>
          match k with
          | 0 => r0
          | m + 1 =>
              let s := sumRange ds m fun j hj =>
                mul p ds (prev[j + 1]'(by omega)) (prev[m - j]'(by omega))
              mul p ds inv2r0 (sub ds (a.get ⟨m + 1, by omega⟩) s)

theorem soundAt_sqrt {p : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (sqrt p s a) x₀ (fun x => Real.sqrt (f x)) := by
  induction s with
  | nil =>
      cases x₀
      simpa [SoundAt, sqrt] using SInterval.mem_sqrt ha
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      unfold sqrt
      dsimp only
      set v0 := valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
      set ok := a.smooth && v0.isPos
      by_cases hok : ok = true
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨hsa, hpos0⟩ : a.smooth = true ∧ v0.isPos = true := by
          simpa [ok, Bool.and_eq_true] using hok
        obtain ⟨hconta, hcda, hca⟩ := ha.2 hsa
        have hgt0 : 0 < f (t₀, y₀) := SInterval.pos_of_isPos hpos0 (mem_valInterval ha.1)
        have hpos_ev : ∀ᶠ y in nhds y₀, 0 < f (t₀, y) := by
          have hcont_y : ContinuousAt (fun y => f (t₀, y)) y₀ :=
            hconta.comp (continuousAt_const.prodMk continuousAt_id)
          exact continuousAt_const.eventually_lt hcont_y hgt0
        have hr0 := ih ha.1
        have hinv2r0 : SoundAt p ds
            (recip p ds (scaleInterval p ds (SInterval.ofInt p 2) (sqrt p ds (a.get ⟨0, Nat.zero_lt_succ d⟩))))
            y₀ (fun y => (2 * Real.sqrt (f (t₀, y)))⁻¹) :=
          soundAt_recip (soundAt_scaleInterval (by simpa using SInterval.mem_ofInt p 2) hr0)
        have hcoeff : ∀ (k : Fin (d + 1)),
            SoundAt p ds
              ((Jet.build true fun k hk prev hsz =>
                match k with
                | 0 => sqrt p ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
                | m + 1 =>
                    mul p ds
                      (recip p ds (scaleInterval p ds (SInterval.ofInt p 2)
                        (sqrt p ds (a.get ⟨0, Nat.zero_lt_succ d⟩))))
                      (sub ds (a.get ⟨m + 1, by omega⟩)
                        (sumRange ds m fun j hj =>
                          mul p ds (prev[j + 1]'(by omega)) (prev[m - j]'(by omega))))).get k)
              y₀ (fun y => taylorCoeff k.1 (fun τ => Real.sqrt (f (τ, y))) t₀) := by
          intro ⟨k, hk⟩
          induction k using Nat.strong_induction_on with
          | ind k ihk =>
              obtain ⟨prev, hp, hprev, hval⟩ := Jet.get_build true
                (fun k hk prev hsz =>
                  match k with
                  | 0 => sqrt p ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
                  | m + 1 =>
                      mul p ds
                        (recip p ds (scaleInterval p ds (SInterval.ofInt p 2)
                          (sqrt p ds (a.get ⟨0, Nat.zero_lt_succ d⟩))))
                        (sub ds (a.get ⟨m + 1, by omega⟩)
                          (sumRange ds m fun j hj =>
                            mul p ds (prev[j + 1]'(by omega)) (prev[m - j]'(by omega)))))
                ⟨k, hk⟩
              rw [hval]
              cases k with
              | zero => simpa using hr0
              | succ m =>
                  dsimp only
                  have hmk : m + 1 < d + 1 := hk
                  have hp' : prev.size = m + 1 := hp
                  have hterms := soundAt_sumRange (p := p) (s := ds) (n := m) (x₀ := y₀)
                    (fun j hj => mul p ds (prev[j + 1]'(by omega)) (prev[m - j]'(by omega)))
                    (fun j y => taylorCoeff (j + 1) (fun τ => Real.sqrt (f (τ, y))) t₀ *
                      taylorCoeff (m - j) (fun τ => Real.sqrt (f (τ, y))) t₀)
                    (fun j hj => by
                      have hp1 := hprev ⟨j + 1, by omega⟩ (by change j + 1 < m + 1; omega)
                      have hp2 := hprev ⟨m - j, by omega⟩ (by change m - j < m + 1; omega)
                      rw [hp1, hp2]
                      exact soundAt_mul (ihk (j + 1) (by omega) (by omega))
                        (ihk (m - j) (by omega) (by omega)))
                  have hprod := soundAt_mul hinv2r0 (soundAt_sub (hca ⟨m + 1, by omega⟩) hterms)
                  refine soundAt_congr ?_ hprod
                  filter_upwards [hcda, hpos_ev] with y hya hypos
                  have hle : ((m + 1 : Nat) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
                    exact_mod_cast Nat.lt_succ_iff.mp hk
                  exact (taylorCoeff_sqrt_succ (hya.of_le hle) hypos).symm
        refine ⟨by simpa using hcoeff ⟨0, Nat.zero_lt_succ d⟩, fun _ => ?_⟩
        refine ⟨Real.continuous_sqrt.continuousAt.comp hconta, ?_, hcoeff⟩
        filter_upwards [hcda, hpos_ev] with y hya hypos
        exact hya.sqrt (ne_of_gt hypos)
      · simp only [hok, Bool.not_false, ↓reduceIte]
        refine ⟨by simpa using ih ha.1, fun h => by simp at h⟩

/-- Shared `O(d²)` jet solver for implicit division ODEs `h' * g = f'`,
    given value jet `h0`, numerator jet `a` (`f`), and denominator jet `denom` (`g`). -/
def solveDivOdeJet (p : Nat) {d : Nat} {ds : Shape}
    (h0 : Carrier ds) (a denom : Carrier (d :: ds)) : Carrier (d :: ds) :=
  let inv0 := recip p ds (denom.get ⟨0, Nat.zero_lt_succ d⟩)
  Jet.build true fun k hk prev hsz =>
    match k with
    | 0 => h0
    | m + 1 =>
        let s := sumRange ds m fun j hj =>
          let lTerm := scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
            (prev[j + 1]'(by omega))
          mul p ds lTerm (denom.get ⟨m - j, by omega⟩)
        mul p ds inv0 (sub ds (a.get ⟨m + 1, by omega⟩) (scaleRat p ds (1 / (m + 1 : ℚ)) s))

private theorem soundAt_solveDivOdeJet {p : Nat} {d : Nat} {ds : Shape}
    {h0 : Carrier ds} {a denom : Carrier (d :: ds)}
    {t₀ : ℝ} {y₀ : DomPoint ds} {f g h : ℝ × DomPoint ds → ℝ}
    (ha : SoundAt p (d :: ds) a (t₀, y₀) f) (hsa : a.smooth = true)
    (hden : SoundAt p (d :: ds) denom (t₀, y₀) g) (hsden : denom.smooth = true)
    (hh0 : SoundAt p ds h0 y₀ (fun y => h (t₀, y)))
    (hcont : ContinuousAt h (t₀, y₀))
    (hcd : ∀ᶠ y in nhds y₀, ContDiffAt ℝ d (fun τ => h (τ, y)) t₀)
    (hrec : ∀ m, m + 1 < d + 1 → ∀ᶠ y in nhds y₀,
      taylorCoeff (m + 1) (fun τ => h (τ, y)) t₀ =
        (g (t₀, y))⁻¹ * (taylorCoeff (m + 1) (fun τ => f (τ, y)) t₀ -
          (1 / ((m + 1 : Nat) : ℝ)) *
            ∑ j ∈ Finset.range m,
              ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) (fun τ => h (τ, y)) t₀ *
                taylorCoeff (m - j) (fun τ => g (τ, y)) t₀)) :
    SoundAt p (d :: ds) (solveDivOdeJet p h0 a denom) (t₀, y₀) h := by
  unfold solveDivOdeJet
  obtain ⟨_, _, hca⟩ := ha.2 hsa
  obtain ⟨_, _, hcden⟩ := hden.2 hsden
  have hinv0 := soundAt_recip hden.1
  let step : (k : Nat) → (hk : k ≤ d) → (prev : Array (Carrier ds)) →
      prev.size = k → Carrier ds :=
    fun k hk prev hsz =>
      match k with
      | 0 => h0
      | m + 1 =>
          let s := sumRange ds m fun j hj =>
            let lTerm := scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
              (prev[j + 1]'(by omega))
            mul p ds lTerm (denom.get ⟨m - j, by omega⟩)
          mul p ds (recip p ds (denom.get ⟨0, Nat.zero_lt_succ d⟩))
            (sub ds (a.get ⟨m + 1, by omega⟩) (scaleRat p ds (1 / (m + 1 : ℚ)) s))
  have hcoeff : ∀ (k : Fin (d + 1)),
      SoundAt p ds ((Jet.build true step).get k) y₀
        (fun y => taylorCoeff k.1 (fun τ => h (τ, y)) t₀) := by
    intro ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
        obtain ⟨prev, hp, hprev, hval⟩ := Jet.get_build true step ⟨k, hk⟩
        rw [hval]
        cases k with
        | zero => simpa [step] using hh0
        | succ m =>
            dsimp only [step]
            have hmk : m + 1 < d + 1 := hk
            have hp' : prev.size = m + 1 := hp
            have hterms := soundAt_sumRange (p := p) (s := ds) (n := m) (x₀ := y₀)
              (fun j hj => mul p ds (scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                (prev[j + 1]'(by omega))) (denom.get ⟨m - j, by omega⟩))
              (fun j y => ((j + 1 : Nat) : ℝ) * taylorCoeff (j + 1) (fun τ => h (τ, y)) t₀ *
                taylorCoeff (m - j) (fun τ => g (τ, y)) t₀)
              (fun j hj => by
                have hp1 := hprev ⟨j + 1, by omega⟩ (by change j + 1 < m + 1; omega)
                rw [hp1]
                exact soundAt_mul
                  (soundAt_scaleInterval (by simpa using SInterval.mem_ofInt p ((j + 1 : Nat) : Int))
                    (ihk (j + 1) (by omega) (by omega)))
                  (hcden ⟨m - j, by omega⟩))
            have hprod := soundAt_mul hinv0
              (soundAt_sub (hca ⟨m + 1, by omega⟩) (soundAt_scaleRat (p := p) (1 / (m + 1 : ℚ)) hterms))
            refine soundAt_congr ?_ hprod
            filter_upwards [hrec m hk] with y hy
            simpa [Nat.cast_add, Nat.cast_one] using hy.symm
  exact ⟨by simpa [step] using hcoeff ⟨0, Nat.zero_lt_succ d⟩, fun _ => ⟨hcont, hcd, hcoeff⟩⟩

/-- Logarithm `log` on `Carrier s` using `solveDivOdeJet` with `g = f`. -/
def log (p terms : Nat) : (s : Shape) → Carrier s → Carrier s
  | [], I => SInterval.log p terms I
  | d :: ds, a =>
      let v0 := valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
      let l0 := log p terms ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
      let ok := a.smooth && v0.isPos
      if !ok then
        Jet.ofFn false fun k => if k.1 = 0 then l0 else realLine ds
      else
        solveDivOdeJet p l0 a a

theorem soundAt_log {p terms : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (log p terms s a) x₀ (fun x => Real.log (f x)) := by
  induction s with
  | nil =>
      cases x₀
      simpa [SoundAt, log] using SInterval.mem_log ha
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      unfold log
      dsimp only
      set v0 := valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
      set ok := a.smooth && v0.isPos
      by_cases hok : ok = true
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨hsa, hpos0⟩ : a.smooth = true ∧ v0.isPos = true := by
          simpa [ok, Bool.and_eq_true] using hok
        obtain ⟨hconta, hcda, _⟩ := ha.2 hsa
        have hgt0 : 0 < f (t₀, y₀) := SInterval.pos_of_isPos hpos0 (mem_valInterval ha.1)
        have hpos_ev : ∀ᶠ y in nhds y₀, 0 < f (t₀, y) := by
          have hcont_y : ContinuousAt (fun y => f (t₀, y)) y₀ :=
            hconta.comp (continuousAt_const.prodMk continuousAt_id)
          exact continuousAt_const.eventually_lt hcont_y hgt0
        exact soundAt_solveDivOdeJet ha hsa ha hsa (ih ha.1)
          ((Real.continuousAt_log (ne_of_gt hgt0)).comp hconta)
          (by filter_upwards [hcda, hpos_ev] with y hya hypos
              exact (Real.contDiffAt_log.mpr (ne_of_gt hypos)).comp t₀ hya)
          (fun m hm => by
            filter_upwards [hcda, hpos_ev] with y hya hypos
            have hle : ((m + 1 : Nat) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
              exact_mod_cast Nat.lt_succ_iff.mp hm
            have hfm' : ContDiffAt ℝ ((m : WithTop ℕ∞) + 1) (fun τ => f (τ, y)) t₀ := by
              simpa [Nat.cast_add, Nat.cast_one] using hya.of_le hle
            have hlog_cd : ContDiffAt ℝ ((m : WithTop ℕ∞) + 1) (fun τ => Real.log (f (τ, y))) t₀ := by
              have h1 : ContDiffAt ℝ ((m : WithTop ℕ∞) + 1) Real.log (f (t₀, y)) :=
                Real.contDiffAt_log.mpr (ne_of_gt hypos)
              simpa [Function.comp_def] using h1.comp t₀ hfm'
            exact taylorCoeff_divOde_succ (hfm'.of_le (by exact_mod_cast Nat.le_succ m))
              hlog_cd (ne_of_gt hypos)
              (by filter_upwards [eventually_diff_of_succ hfm', hfm'.continuousAt.eventually_ne (ne_of_gt hypos)] with τ hτ hτne
                  rw [hτ.hasDerivAt.log hτne |>.deriv, div_mul_cancel₀ _ hτne]))
      · simp only [hok, Bool.not_false, ↓reduceIte]
        refine ⟨by simpa using ih ha.1, fun h => by simp at h⟩

/-- Arctangent `atan` on `Carrier s` using `solveDivOdeJet` with `g = 1 + f^2`. -/
def atan (p terms : Nat) : (s : Shape) → Carrier s → Carrier s
  | [], I => SInterval.atan p terms I
  | d :: ds, a =>
      let t0 := atan p terms ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
      if !a.smooth then
        Jet.ofFn false fun k => if k.1 = 0 then t0 else realLine ds
      else
        let denom := add (d :: ds) (one p (d :: ds)) (pow p (d :: ds) a 2)
        solveDivOdeJet p t0 a denom

theorem soundAt_atan {p terms : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (atan p terms s a) x₀ (fun x => Real.arctan (f x)) := by
  induction s with
  | nil =>
      cases x₀
      simpa [SoundAt, atan] using SInterval.mem_atan ha
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      unfold atan
      dsimp only
      by_cases hsa : a.smooth = true
      · simp only [hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hconta, hcda, _⟩ := ha.2 hsa
        set denom := add (d :: ds) (one p (d :: ds)) (pow p (d :: ds) a 2)
        have hdenom : SoundAt p (d :: ds) denom (t₀, y₀) (fun x => 1 + (f x) ^ 2) :=
          soundAt_add (soundAt_one p (d :: ds) (t₀, y₀)) (soundAt_pow ha 2)
        have hdenom_sm : denom.smooth = true := by
          simp [denom, add, one, ofSInterval, pow, square, hsa]
        exact soundAt_solveDivOdeJet ha hsa hdenom hdenom_sm (ih ha.1)
          (Real.continuous_arctan.continuousAt.comp hconta)
          (by filter_upwards [hcda] with y hya
              exact Real.contDiff_arctan.contDiffAt.comp t₀ hya)
          (fun m hm => by
            filter_upwards [hcda] with y hya
            have hle : ((m + 1 : Nat) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
              exact_mod_cast Nat.lt_succ_iff.mp hm
            have hfm' : ContDiffAt ℝ ((m : WithTop ℕ∞) + 1) (fun τ => f (τ, y)) t₀ := by
              simpa [Nat.cast_add, Nat.cast_one] using hya.of_le hle
            have hfk : ContDiffAt ℝ m (fun τ => f (τ, y)) t₀ :=
              hfm'.of_le (by exact_mod_cast Nat.le_succ m)
            exact taylorCoeff_divOde_succ (contDiffAt_const.add (hfk.pow 2))
              (Real.contDiff_arctan.contDiffAt.comp t₀ hfm') (by positivity)
              (by filter_upwards [eventually_diff_of_succ hfm'] with τ hτ
                  have hd : HasDerivAt (fun σ => Real.arctan (f (σ, y)))
                      (1 / (1 + (f (τ, y)) ^ 2) * deriv (fun σ => f (σ, y)) τ) τ := by
                    simpa [Function.comp_def] using
                      (Real.hasDerivAt_arctan (f (τ, y))).comp τ hτ.hasDerivAt
                  rw [hd.deriv]
                  have hpos' : 1 + (f (τ, y)) ^ 2 ≠ 0 := by positivity
                  field_simp [hpos']))
      · simp only [hsa, Bool.not_false, ↓reduceIte]
        refine ⟨by simpa using ih ha.1, fun h => by simp at h⟩

/-! ### `positivePow` (`x ^ a = exp (a * log x)` for `x > 0`) -/

private def HasSmoothImp : (s : Shape) → Carrier s → Carrier s → Prop
  | [], _, _ => True
  | d :: ds, x, c =>
      (c.smooth = true → x.smooth = true) ∧
      HasSmoothImp ds (x.get ⟨0, Nat.zero_lt_succ d⟩) (c.get ⟨0, Nat.zero_lt_succ d⟩)

private theorem hasSmoothImp_log {p terms : Nat} {s : Shape} (x : Carrier s) :
    HasSmoothImp s x (log p terms s x) := by
  induction s with
  | nil => trivial
  | cons d ds ih =>
      unfold log
      dsimp only
      set v0 := valInterval ds (x.get ⟨0, Nat.zero_lt_succ d⟩)
      by_cases hok : (x.smooth && v0.isPos) = true
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun _ => (Bool.and_eq_true_iff.1 hok).1, ?_⟩
        let step : (k : Nat) → (hk : k ≤ d) → (prev : Array (Carrier ds)) →
            prev.size = k → Carrier ds :=
          fun k hk prev hsz =>
            match k with
            | 0 => log p terms ds (x.get ⟨0, Nat.zero_lt_succ d⟩)
            | m + 1 =>
                mul p ds (recip p ds (x.get ⟨0, Nat.zero_lt_succ d⟩))
                  (sub ds (x.get ⟨m + 1, by omega⟩)
                    (scaleRat p ds (1 / (m + 1 : ℚ))
                      (sumRange ds m fun j hj =>
                        mul p ds
                          (scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                            (prev[j + 1]'(by omega)))
                          (x.get ⟨m - j, by omega⟩))))
        obtain ⟨_, _, _, hval⟩ := Jet.get_build true step ⟨0, Nat.zero_lt_succ d⟩
        change HasSmoothImp ds (x.get ⟨0, Nat.zero_lt_succ d⟩)
          ((Jet.build true step).get ⟨0, Nat.zero_lt_succ d⟩)
        rw [hval]
        exact ih (x.get ⟨0, Nat.zero_lt_succ d⟩)
      · simp only [hok, Bool.not_false, ↓reduceIte]
        refine ⟨fun h => by simp at h, ?_⟩
        simpa using ih (x.get ⟨0, Nat.zero_lt_succ d⟩)

private theorem hasSmoothImp_mul_right {p : Nat} {s : Shape} {x a b : Carrier s}
    (hb : HasSmoothImp s x b) : HasSmoothImp s x (mul p s a b) := by
  induction s with
  | nil => trivial
  | cons d ds ih =>
      unfold mul
      dsimp only
      by_cases hsm : (a.smooth && b.smooth) = true
      · simp only [hsm, ↓reduceIte]
        have ⟨_, hsb⟩ : a.smooth = true ∧ b.smooth = true := by simpa [Bool.and_eq_true] using hsm
        exact ⟨fun _ => hb.1 hsb, by simpa [Jet.get_ofFn, sumRange] using ih hb.2⟩
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h => by simp [Jet.smooth_ofFn] at h, by simpa [Jet.get_ofFn] using ih hb.2⟩

private theorem hasSmoothImp_exp {p terms : Nat} {s : Shape} {x u : Carrier s}
    (hu : HasSmoothImp s x u) : HasSmoothImp s x (exp p terms s u) := by
  induction s with
  | nil => trivial
  | cons d ds ih =>
      unfold exp
      dsimp only
      by_cases hsm : u.smooth = true
      · simp only [hsm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun _ => hu.1 hsm, ?_⟩
        let step : (k : Nat) → (hk : k ≤ d) → (prev : Array (Carrier ds)) →
            prev.size = k → Carrier ds :=
          fun k hk prev hsz =>
            match k with
            | 0 => exp p terms ds (u.get ⟨0, Nat.zero_lt_succ d⟩)
            | m + 1 =>
                scaleRat p ds (1 / (m + 1 : ℚ))
                  (sumRange ds (m + 1) fun j hj =>
                    mul p ds
                      (scaleInterval p ds (SInterval.ofInt p ((j + 1 : Nat) : Int))
                        (u.get ⟨j + 1, by omega⟩))
                      (prev[m - j]'(by omega)))
        obtain ⟨_, _, _, hval⟩ := Jet.get_build true step ⟨0, Nat.zero_lt_succ d⟩
        change HasSmoothImp ds (x.get ⟨0, Nat.zero_lt_succ d⟩)
          ((Jet.build true step).get ⟨0, Nat.zero_lt_succ d⟩)
        rw [hval]
        exact ih hu.2
      · simp only [hsm, Bool.not_false, ↓reduceIte]
        refine ⟨fun h => by simp at h, ?_⟩
        simpa using ih hu.2

private theorem soundAt_rpow_of_hasSmoothImp {p : Nat} {s : Shape} {x c : Carrier s}
    {x₀ : DomPoint s} {f g : DomPoint s → ℝ}
    (hx : SoundAt p s x x₀ f)
    (himp : HasSmoothImp s x c)
    (hpos : 0 < f x₀)
    (hc : SoundAt p s c x₀ (fun z => Real.exp (g z * Real.log (f z)))) :
    SoundAt p s c x₀ (fun z => (f z) ^ (g z)) := by
  induction s with
  | nil =>
      cases x₀
      have heq : Real.exp (g () * Real.log (f ())) = (f ()) ^ (g ()) := by
        rw [Real.rpow_def_of_pos hpos, mul_comm]
      simpa [SoundAt, heq] using hc
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      by_cases hsm : c.smooth = true
      · have hxsm : x.smooth = true := himp.1 hsm
        have hcont : ContinuousAt f (t₀, y₀) := (hx.2 hxsm).1
        have hpos_ev : ∀ᶠ z in nhds (t₀, y₀), 0 < f z :=
          continuousAt_const.eventually_lt hcont hpos
        have hev : (fun z => Real.exp (g z * Real.log (f z))) =ᶠ[nhds (t₀, y₀)]
            (fun z => (f z) ^ (g z)) := by
          filter_upwards [hpos_ev] with z hz
          rw [Real.rpow_def_of_pos hz, mul_comm]
        exact soundAt_congr hev hc
      · refine ⟨ih hx.1 himp.2 hpos hc.1, fun h => by simp [hsm] at h⟩

/-- Verified real power `x ^ a = exp (a * log x)` on `Carrier s` with explicit Taylor depth
    `terms` when `valInterval s x` is strictly positive; falls back to `Carrier.realLine s`
    otherwise. -/
def positivePowWithTerms (p terms : Nat) (s : Shape) (x a : Carrier s) : Carrier s :=
  if (valInterval s x).isPos then
    exp p terms s (mul p s a (log p terms s x))
  else
    realLine s

theorem soundAt_positivePowWithTerms {p terms : Nat} {s : Shape} {x a : Carrier s} {x₀ : DomPoint s}
    {f g : DomPoint s → ℝ}
    (hx : SoundAt p s x x₀ f) (ha : SoundAt p s a x₀ g) :
    SoundAt p s (positivePowWithTerms p terms s x a) x₀ (fun z => (f z) ^ (g z)) := by
  unfold positivePowWithTerms
  by_cases hpos : (valInterval s x).isPos = true
  · simp only [hpos, ↓reduceIte]
    have hfx : 0 < f x₀ := SInterval.pos_of_isPos hpos (mem_valInterval hx)
    have hexp := soundAt_exp (terms := terms)
      (soundAt_mul ha (soundAt_log (terms := terms) hx))
    have himp : HasSmoothImp s x
        (exp p terms s (mul p s a (log p terms s x))) :=
      hasSmoothImp_exp (hasSmoothImp_mul_right (hasSmoothImp_log x))
    exact soundAt_rpow_of_hasSmoothImp hx himp hfx hexp
  · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
    exact soundAt_realLine p s x₀ _

/-- Verified real power `x ^ a = exp (a * log x)` on `Carrier s` using `defaultTerms p`
    when `valInterval s x` is strictly positive; falls back to `Carrier.realLine s` otherwise. -/
def positivePow (p : Nat) (s : Shape) (x a : Carrier s) : Carrier s :=
  positivePowWithTerms p (SInterval.defaultTerms p) s x a

theorem soundAt_positivePow {p : Nat} {s : Shape} {x a : Carrier s} {x₀ : DomPoint s}
    {f g : DomPoint s → ℝ}
    (hx : SoundAt p s x x₀ f) (ha : SoundAt p s a x₀ g) :
    SoundAt p s (positivePow p s x a) x₀ (fun z => (f z) ^ (g z)) :=
  soundAt_positivePowWithTerms hx ha

end Smooth.Carrier
