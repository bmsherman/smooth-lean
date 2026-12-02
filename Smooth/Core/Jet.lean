module

public import Smooth.Interval.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Nested Verified Taylor Jets (`Carrier`)

A differentiation shape `s : Shape` (`List Nat`) records a stack of nested differentiation axes
with Taylor orders `d₁, d₂, ..., dᵣ`:

- `s = []`      : plain extended interval `SInterval`
- `s = d :: ds` : truncated Taylor polynomial of degree `d` over `Carrier ds`,
                  carrying a `smooth : Bool` certificate flag.

Soundness `SoundAt p s c x₀ f` is formulated locally at a germ `x₀ : DomPoint s` (using Mathlib's
neighborhood filter `𝓝 x₀`):
- The value component (`k = 0`) is ALWAYS sound at `x₀`.
- Whenever `c.smooth = true`, `f` is certified `ContinuousAt f x₀`, `ContDiffAt ℝ d` along the
  outermost axis for all `y` in a neighborhood of `y₀`, and every normalized Taylor coefficient
  `taylorCoeff k (fun τ => f (τ, y)) t₀` is enclosed by `c.get k` at `y₀`.

Box soundness over any set `B : Set (DomPoint s)` is simply `∀ x ∈ B, SoundAt p s c x f`.
-/

namespace Smooth

/-- A stack of nested differentiation orders (`[]` = scalar, `[d]` = order-`d` 1D jet,
    `[d₁, d₂]` = nested bivariate jet, etc.). -/
abbrev Shape := List Nat

/-- A truncated Taylor jet of degree `d` with coefficients in `α` and a smoothness certificate. -/
structure Jet (α : Type) (d : Nat) where
  coeffs : Array α
  size_eq : coeffs.size = d + 1
  smooth : Bool

namespace Jet

variable {α : Type} {d : Nat}

/-- Read the `k`-th Taylor coefficient (`0 ≤ k ≤ d`). -/
def get (j : Jet α d) (k : Fin (d + 1)) : α :=
  j.coeffs[k.1]'(by rw [j.size_eq]; exact k.2)

/-- Build a jet from a coefficient function `Fin (d + 1) → α`. -/
def ofFn (smooth : Bool) (f : Fin (d + 1) → α) : Jet α d :=
  ⟨Array.ofFn f, by simp, smooth⟩

@[simp] theorem get_ofFn (smooth : Bool) (f : Fin (d + 1) → α) (k : Fin (d + 1)) :
    (ofFn smooth f).get k = f k := by
  simp [ofFn, get]

@[simp] theorem smooth_ofFn (smooth : Bool) (f : Fin (d + 1) → α) :
    (ofFn smooth f).smooth = smooth := rfl

/-- Build a jet iteratively from order `0` up to `d`, letting step `k` read already-computed
    lower-order coefficients in `O(1)` time (avoiding exponential recomputation in ODEs).
    Uses structural countdown recursion on `rem` for fast kernel reduction. -/
def build (smooth : Bool) (step : (k : Nat) → (hk : k ≤ d) →
    (prev : Array α) → prev.size = k → α) : Jet α d :=
  let rec go : (rem k : Nat) → (hsum : k + rem = d + 1) →
      (acc : Array α) → acc.size = k → { a : Array α // a.size = d + 1 }
    | 0, k, hsum, acc, hsz => ⟨acc, by omega⟩
    | rem + 1, k, hsum, acc, hsz =>
        let val := step k (by omega) acc hsz
        go rem (k + 1) (by omega) (acc.push val) (by simp [hsz])
  let res := go (d + 1) 0 (by omega) (Array.mkEmpty (d + 1)) (by simp)
  ⟨res.1, res.2, smooth⟩

@[simp] theorem smooth_build (smooth : Bool)
    (step : (k : Nat) → (hk : k ≤ d) → (prev : Array α) → prev.size = k → α) :
    (build smooth step).smooth = smooth := rfl

private theorem build_go_get (step : (k : Nat) → (hk : k ≤ d) →
    (prev : Array α) → prev.size = k → α) :
    ∀ (rem k : Nat) (hsum : k + rem = d + 1) (acc : Array α) (hsz : acc.size = k)
      (i : Nat) (hi : i < k),
      (build.go step rem k hsum acc hsz).1[i]'(by rw [(build.go step rem k hsum acc hsz).2]; omega) =
        acc[i]'(by omega)
  | 0, _, _, _, _, _, _ => rfl
  | rem + 1, k, hsum, acc, hsz, i, hi => by
      have ih := build_go_get step rem (k + 1) (by omega)
        (acc.push (step k (by omega) acc hsz)) (by simp [hsz]) i (by omega)
      exact ih.trans (Array.getElem_push_lt (by omega))

private theorem build_go_step (step : (k : Nat) → (hk : k ≤ d) →
    (prev : Array α) → prev.size = k → α)
    (rem k : Nat) (hsum : k + (rem + 1) = d + 1) (acc : Array α) (hsz : acc.size = k) :
    ∃ (prev : Array α) (hp : prev.size = k),
      (∀ (j : Nat) (hj : j < k),
        prev[j]'(by omega) =
          (build.go step (rem + 1) k hsum acc hsz).1[j]'(by rw [(build.go step (rem + 1) k hsum acc hsz).2]; omega)) ∧
      (build.go step (rem + 1) k hsum acc hsz).1[k]'(by rw [(build.go step (rem + 1) k hsum acc hsz).2]; omega) =
        step k (by omega) prev hp := by
  refine ⟨acc, hsz, ?_, ?_⟩
  · intro j hj
    exact (build_go_get step (rem + 1) k hsum acc hsz j hj).symm
  · have hget := build_go_get step rem (k + 1) (by omega)
      (acc.push (step k (by omega) acc hsz)) (by simp [hsz]) k (Nat.lt_succ_self k)
    refine hget.trans ?_
    subst hsz
    exact Array.getElem_push_eq

private theorem get_build_aux
    (step : (k : Nat) → (hk : k ≤ d) → (prev : Array α) → prev.size = k → α)
    (k : Fin (d + 1)) :
    ∀ (rem m : Nat) (hsum : m + rem = d + 1) (_hm : m ≤ k.1) (acc : Array α) (hsz : acc.size = m),
      ∃ (prev : Array α) (hp : prev.size = k.1),
        (∀ (j : Nat) (hj : j < k.1),
          prev[j]'(by omega) =
            (build.go step rem m hsum acc hsz).1[j]'(by rw [(build.go step rem m hsum acc hsz).2]; omega)) ∧
        (build.go step rem m hsum acc hsz).1[k.1]'(by rw [(build.go step rem m hsum acc hsz).2]; omega) =
          step k.1 (Nat.lt_succ_iff.mp k.2) prev hp
  | 0, m, hsum, hm, _, _ => by omega
  | rem + 1, m, hsum, hm, acc, hsz => by
      by_cases heq : m = k.1
      · subst heq
        exact build_go_step step rem k.1 hsum acc hsz
      · exact get_build_aux step k rem (m + 1) (by omega) (by omega)
          (acc.push (step m (by omega) acc hsz)) (by simp [hsz])

/-- Induction principle for `Jet.build`: at every index `k`, `(build smooth step).get k`
    equals `step k _ prev _` where `prev` agrees with all earlier entries of the built jet. -/
theorem get_build (smooth : Bool)
    (step : (k : Nat) → (hk : k ≤ d) → (prev : Array α) → prev.size = k → α)
    (k : Fin (d + 1)) :
    ∃ (prev : Array α) (hp : prev.size = k.1),
      (∀ (j : Fin (d + 1)) (hj : j.1 < k.1), prev[j.1]'(by omega) = (build smooth step).get j) ∧
      (build smooth step).get k = step k.1 (Nat.lt_succ_iff.mp k.2) prev hp := by
  obtain ⟨prev, hp, hprev, hval⟩ :=
    get_build_aux step k (d + 1) 0 (by omega) (Nat.zero_le _) (Array.mkEmpty (d + 1)) (by simp)
  exact ⟨prev, hp, fun j hj => hprev j.1 hj, hval⟩

end Jet

/-! ### Nested Differentiation Carriers and Domain Spaces -/

/-- Computable carrier for differentiation shape `s`. -/
def Carrier : Shape → Type
  | [] => SInterval
  | d :: ds => Jet (Carrier ds) d

/-- Classical real parameter point for differentiation shape `s`. -/
def DomPoint : Shape → Type
  | [] => Unit
  | _ :: ds => ℝ × DomPoint ds

/-- Canonical `NormedAddCommGroup` structure on `DomPoint s` (whose induced topology agrees
    definitionally with the product topology on `ℝ × DomPoint ds`). -/
noncomputable instance instNormedAddCommGroupDomPoint : (s : Shape) → NormedAddCommGroup (DomPoint s)
  | [] => inferInstanceAs (NormedAddCommGroup Unit)
  | _ :: ds => @Prod.normedAddCommGroup ℝ (DomPoint ds) _ (instNormedAddCommGroupDomPoint ds)

/-- Canonical `NormedSpace ℝ` structure on `DomPoint s`. -/
noncomputable instance instNormedSpaceDomPoint : (s : Shape) → NormedSpace ℝ (DomPoint s)
  | [] => inferInstanceAs (NormedSpace ℝ Unit)
  | _ :: ds =>
      letI := instNormedAddCommGroupDomPoint ds
      letI := instNormedSpaceDomPoint ds
      inferInstanceAs (NormedSpace ℝ (ℝ × DomPoint ds))

/-! ### Normalized Univariate Taylor Coefficient Lemmas -/

/-- Normalized `k`-th Taylor coefficient `f^(k)(t) / k!`. -/
noncomputable def taylorCoeff (k : Nat) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv k f t / (k.factorial : ℝ)

@[simp] theorem taylorCoeff_zero (f : ℝ → ℝ) (t : ℝ) :
    taylorCoeff 0 f t = f t := by
  simp [taylorCoeff]

theorem taylorCoeff_one (f : ℝ → ℝ) (t : ℝ) :
    taylorCoeff 1 f t = deriv f t := by
  simp [taylorCoeff, iteratedDeriv_one]

theorem taylorCoeff_const (k : Nat) (c t : ℝ) :
    taylorCoeff k (fun _ => c) t = if k = 0 then c else 0 := by
  cases k with
  | zero => simp [taylorCoeff]
  | succ k => simp [taylorCoeff, iteratedDeriv_const]

theorem taylorCoeff_add_const_id (k : Nat) (c t : ℝ) :
    taylorCoeff k (fun τ => c + τ) t =
      if k = 0 then c + t else if k = 1 then 1 else 0 := by
  cases k with
  | zero => simp [taylorCoeff]
  | succ k =>
    cases k with
    | zero => simp [taylorCoeff, iteratedDeriv_one]
    | succ k =>
        simp only [taylorCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.reduceEqDiff]
        have h : iteratedDeriv (k + 2) (fun τ : ℝ => c + τ) t = 0 := by
          rw [iteratedDeriv_const_add (by omega), iteratedDeriv_fun_id]
          simp
        rw [h, zero_div]

theorem taylorCoeff_congr {k : Nat} {f g : ℝ → ℝ} {t : ℝ} (h : f =ᶠ[nhds t] g) :
    taylorCoeff k f t = taylorCoeff k g t := by
  simp only [taylorCoeff, h.iteratedDeriv_eq]

theorem taylorCoeff_add {k : Nat} {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ k f t) (hg : ContDiffAt ℝ k g t) :
    taylorCoeff k (fun τ => f τ + g τ) t = taylorCoeff k f t + taylorCoeff k g t := by
  simp only [taylorCoeff, ← add_div]
  congr 1
  exact iteratedDeriv_fun_add hf hg

theorem taylorCoeff_sub {k : Nat} {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ k f t) (hg : ContDiffAt ℝ k g t) :
    taylorCoeff k (fun τ => f τ - g τ) t = taylorCoeff k f t - taylorCoeff k g t := by
  simp only [taylorCoeff, ← sub_div]
  congr 1
  exact iteratedDeriv_fun_sub hf hg

theorem taylorCoeff_neg (k : Nat) (f : ℝ → ℝ) (t : ℝ) :
    taylorCoeff k (fun τ => -f τ) t = -taylorCoeff k f t := by
  simp only [taylorCoeff, ← neg_div]
  congr 1
  exact iteratedDeriv_fun_neg k f t

theorem taylorCoeff_const_mul (k : Nat) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    taylorCoeff k (fun τ => c * f τ) t = c * taylorCoeff k f t := by
  simp only [taylorCoeff, iteratedDeriv_const_mul_field, mul_div_assoc]

theorem taylorCoeff_mul {k : Nat} {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ k f t) (hg : ContDiffAt ℝ k g t) :
    taylorCoeff k (fun τ => f τ * g τ) t =
      ∑ i ∈ Finset.range (k + 1), taylorCoeff i f t * taylorCoeff (k - i) g t := by
  unfold taylorCoeff
  rw [iteratedDeriv_fun_mul hf hg, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hfi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfki : ((k - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← div_eq_mul_inv]
  field_simp [hfi, hfki, hfk]
  linear_combination (iteratedDeriv i f t * iteratedDeriv (k - i) g t) * hchoose

/-- Key ODE identity for Taylor coefficients: `taylorCoeff (k+1) f t = taylorCoeff k (deriv f) t / (k+1)`. -/
theorem taylorCoeff_succ (k : Nat) (f : ℝ → ℝ) (t : ℝ) :
    taylorCoeff (k + 1) f t = taylorCoeff k (deriv f) t / ((k + 1 : Nat) : ℝ) := by
  unfold taylorCoeff
  rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, div_div, mul_comm]

/-- Reciprocal Taylor coefficient recurrence: for `k ≥ 1`, if `f t ≠ 0` and `ContDiffAt ℝ k f t`,
    `taylorCoeff k (fun τ => (f τ)⁻¹) t = -(f t)⁻¹ * ∑_{j=0}^{k-1} taylorCoeff (j+1) f t * taylorCoeff (k-(j+1)) f⁻¹ t`. -/
theorem taylorCoeff_inv_succ {k : Nat} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f t) (hne : f t ≠ 0) :
    taylorCoeff (k + 1) (fun τ => (f τ)⁻¹) t =
      -(f t)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        taylorCoeff (j + 1) f t * taylorCoeff (k - j) (fun τ => (f τ)⁻¹) t := by
  have hinv : ContDiffAt ℝ (k + 1) (fun τ => (f τ)⁻¹) t := hf.inv hne
  have hev : (fun τ => f τ * (f τ)⁻¹) =ᶠ[nhds t] (fun _ => (1 : ℝ)) := by
    filter_upwards [hf.continuousAt.eventually_ne hne] with τ hτ
    exact mul_inv_cancel₀ hτ
  have hzero : taylorCoeff (k + 1) (fun τ => f τ * (f τ)⁻¹) t = 0 := by
    rw [taylorCoeff_congr hev, taylorCoeff_const]
    simp
  rw [taylorCoeff_mul hf hinv] at hzero
  rw [Finset.sum_range_succ'] at hzero
  simp only [taylorCoeff_zero, Nat.sub_zero] at hzero
  have hsub : ∀ j ∈ Finset.range (k + 1), k + 1 - (j + 1) = k - j := fun j _ => by omega
  have hsum : ∑ j ∈ Finset.range (k + 1),
      taylorCoeff (j + 1) f t * taylorCoeff (k + 1 - (j + 1)) (fun τ => (f τ)⁻¹) t =
      ∑ j ∈ Finset.range (k + 1),
        taylorCoeff (j + 1) f t * taylorCoeff (k - j) (fun τ => (f τ)⁻¹) t := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsub j hj]
  rw [hsum] at hzero
  have h1 : f t * taylorCoeff (k + 1) (fun τ => (f τ)⁻¹) t =
      -(∑ j ∈ Finset.range (k + 1),
        taylorCoeff (j + 1) f t * taylorCoeff (k - j) (fun τ => (f τ)⁻¹) t) := by
    linarith
  calc taylorCoeff (k + 1) (fun τ => (f τ)⁻¹) t
      = (f t)⁻¹ * (f t * taylorCoeff (k + 1) (fun τ => (f τ)⁻¹) t) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = -(f t)⁻¹ * ∑ j ∈ Finset.range (k + 1),
          taylorCoeff (j + 1) f t * taylorCoeff (k - j) (fun τ => (f τ)⁻¹) t := by
          rw [h1]; ring

/-! ### Germ-Based Soundness Predicate (`SoundAt` and `SoundOn`) -/

/-- Local germ soundness of `c : Carrier s` for `f : DomPoint s → ℝ` at `x₀ : DomPoint s`. -/
def SoundAt (p : Nat) : (s : Shape) → Carrier s → DomPoint s → (DomPoint s → ℝ) → Prop
  | [], I, (), f => SInterval.mem p (f ()) I
  | d :: ds, j, (t₀, y₀), f =>
      SoundAt p ds (j.get ⟨0, Nat.zero_lt_succ d⟩) y₀ (fun y => f (t₀, y)) ∧
      (j.smooth = true →
        ContinuousAt f (t₀, y₀) ∧
        (∀ᶠ y in nhds y₀, ContDiffAt ℝ d (fun τ => f (τ, y)) t₀) ∧
        ∀ (k : Fin (d + 1)),
          SoundAt p ds (j.get k) y₀ (fun y => taylorCoeff k.1 (fun τ => f (τ, y)) t₀))

/-- Soundness of `c : Carrier s` for `f` on any subset `B : Set (DomPoint s)`. -/
def SoundOn (p : Nat) (s : Shape) (c : Carrier s) (B : Set (DomPoint s)) (f : DomPoint s → ℝ) : Prop :=
  ∀ x ∈ B, SoundAt p s c x f

/-- Helper: if `f =ᶠ[nhds (t₀, y₀)] g`, then for all `y` near `y₀`, `f (·, y) =ᶠ[nhds t₀] g (·, y)`. -/
private theorem eventuallyEq_prod_slice {α : Type*} [TopologicalSpace α]
    {t₀ : ℝ} {y₀ : α} {f g : ℝ × α → ℝ} (h : f =ᶠ[nhds (t₀, y₀)] g) :
    ∀ᶠ y in nhds y₀, (fun τ => f (τ, y)) =ᶠ[nhds t₀] (fun τ => g (τ, y)) := by
  rw [nhds_prod_eq, Filter.EventuallyEq, Filter.eventually_prod_iff] at h
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := h
  filter_upwards [hQ] with y hy
  filter_upwards [hP] with τ hτ
  exact hPQ hτ hy

/-- `SoundAt` is invariant under local equality on a neighborhood `nhds x₀`. -/
theorem soundAt_congr {p : Nat} {s : Shape} {c : Carrier s} {x₀ : DomPoint s}
    {f g : DomPoint s → ℝ} (hfg : f =ᶠ[nhds x₀] g) (hf : SoundAt p s c x₀ f) :
    SoundAt p s c x₀ g := by
  induction s with
  | nil =>
      cases x₀
      have heq : f () = g () := hfg.self_of_nhds
      simpa [SoundAt, heq] using hf
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      have hslice0 : (fun y => f (t₀, y)) =ᶠ[nhds y₀] (fun y => g (t₀, y)) := by
        filter_upwards [eventuallyEq_prod_slice hfg] with y hy
        exact hy.self_of_nhds
      refine ⟨ih hslice0 hf.1, fun hsm => ?_⟩
      obtain ⟨hcont, hcd, hcoeff⟩ := hf.2 hsm
      have hslice := eventuallyEq_prod_slice hfg
      refine ⟨hcont.congr hfg, ?_, fun k => ?_⟩
      · filter_upwards [hcd, hslice] with y hycd hyeq
        exact hycd.congr_of_eventuallyEq hyeq.symm
      · have hkeq : (fun y => taylorCoeff k.1 (fun τ => f (τ, y)) t₀) =ᶠ[nhds y₀]
            (fun y => taylorCoeff k.1 (fun τ => g (τ, y)) t₀) := by
          filter_upwards [hslice] with y hyeq
          exact taylorCoeff_congr hyeq
        exact ih hkeq (hcoeff k)

/-! ### Operations on `Carrier s` -/

/-- Boolean conjunction `p 0 && p 1 && ... && p (n - 1)`. -/
def allUpTo (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allUpTo p n

theorem allUpTo_eq_true {p : Nat → Bool} {n : Nat} :
    allUpTo p n = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => simp [allUpTo]
  | succ n ih =>
      simp only [allUpTo, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hn, hlt⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact hlt i h
        · exact hn
      · intro h
        exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

namespace Carrier

/-- Extract the underlying value enclosure `SInterval` (0-th coefficient at every level). -/
def valInterval : (s : Shape) → Carrier s → SInterval
  | [], I => I
  | d :: ds, j => valInterval ds (j.get ⟨0, Nat.zero_lt_succ d⟩)

theorem mem_valInterval {p : Nat} {s : Shape} {c : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (hc : SoundAt p s c x₀ f) :
    SInterval.mem p (f x₀) (valInterval s c) := by
  induction s with
  | nil => exact hc
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      exact ih hc.1

/-- Wrap a scalar `SInterval` into a non-smooth `Carrier s` (`smooth = false` at every level). -/
def nonsmooth : (s : Shape) → SInterval → Carrier s
  | [], I => I
  | _ :: ds, I => Jet.ofFn false fun _ => nonsmooth ds I

theorem valInterval_nonsmooth (s : Shape) (I : SInterval) :
    valInterval s (nonsmooth s I) = I := by
  induction s with
  | nil => rfl
  | cons _ ds ih =>
      simp only [valInterval, nonsmooth, Jet.get_ofFn]
      exact ih

theorem nonsmooth_smooth (d : Nat) (ds : Shape) (I : SInterval) :
    (nonsmooth (d :: ds) I).smooth = false := rfl

theorem nonsmooth_get0_smooth (m d : Nat) (ds : Shape) (I : SInterval) :
    ((nonsmooth (m :: d :: ds) I).get ⟨0, Nat.zero_lt_succ m⟩).smooth = false := by
  have h : (nonsmooth (m :: d :: ds) I).get ⟨0, Nat.zero_lt_succ m⟩ = nonsmooth (d :: ds) I :=
    Jet.get_ofFn false (fun _ => nonsmooth (d :: ds) I) ⟨0, Nat.zero_lt_succ m⟩
  rw [h]
  rfl

/-- Outermost smoothness flag of a `Carrier s` (`true` for scalar `s = []`). -/
def isSmooth : (s : Shape) → Carrier s → Bool
  | [], _ => true
  | _ :: _, j => j.smooth

/-- Check whether every jet level of `Carrier s` carries `smooth = true`. -/
def isFullySmooth : (s : Shape) → Carrier s → Bool
  | [], _ => true
  | [_], j => j.smooth
  | d :: d' :: ds, j =>
      j.smooth && allUpTo (fun k =>
        if hk : k < d + 1 then isFullySmooth (d' :: ds) (j.get ⟨k, hk⟩) else true) (d + 1)

theorem isSmooth_of_isFullySmooth {s : Shape} {c : Carrier s}
    (h : isFullySmooth s c = true) : isSmooth s c = true := by
  cases s with
  | nil => rfl
  | cons d ds =>
      cases ds with
      | nil => exact h
      | cons d' ds' =>
          simp only [isFullySmooth, Bool.and_eq_true] at h
          exact h.1

theorem isFullySmooth_iff {d : Nat} {ds : Shape} (j : Carrier (d :: ds)) :
    isFullySmooth (d :: ds) j = true ↔
      j.smooth = true ∧ ∀ k : Fin (d + 1), isFullySmooth ds (j.get k) = true := by
  cases ds with
  | nil => simp [isFullySmooth]
  | cons d' ds' =>
      simp only [isFullySmooth, Bool.and_eq_true, allUpTo_eq_true]
      constructor
      · rintro ⟨hsm, hsub⟩
        exact ⟨hsm, fun k => by simpa [k.2] using hsub k.1 k.2⟩
      · rintro ⟨hsm, hsub⟩
        exact ⟨hsm, fun k hk => by simpa [hk] using hsub ⟨k, hk⟩⟩

theorem isFullySmooth_nonsmooth (d : Nat) (ds : Shape) (I : SInterval) :
    isFullySmooth (d :: ds) (nonsmooth (d :: ds) I) = false := by
  cases ds <;> simp [isFullySmooth, nonsmooth, Jet.ofFn]

/-- Constant `SInterval` lifted across all axes of `s` (derivatives = 0). -/
def ofSInterval : (s : Shape) → SInterval → Carrier s
  | [], I => I
  | _d :: ds, I =>
      let v0 := ofSInterval ds I
      let z := ofSInterval ds SInterval.zero
      Jet.ofFn true fun k => if k.1 = 0 then v0 else z

/-- Exact zero carrier of shape `s`. -/
def zero (s : Shape) : Carrier s := ofSInterval s SInterval.zero

/-- Exact one carrier of shape `s` at precision `p`. -/
def one (p : Nat) (s : Shape) : Carrier s := ofSInterval s (SInterval.ofInt p 1)

/-- Exact rational constant carrier of shape `s` at precision `p`. -/
def ofRat (p : Nat) (s : Shape) (q : ℚ) : Carrier s := ofSInterval s (SInterval.ofRat p q)

/-- Unbounded real-line carrier (non-smooth). -/
def realLine : (s : Shape) → Carrier s
  | [] => SInterval.realLine
  | d :: ds =>
      let r := realLine ds
      ⟨Array.replicate (d + 1) r, Array.size_replicate, false⟩

/-- Lift a `Carrier ds` to a constant jet in `Carrier (d :: ds)`. -/
def lift {ds : Shape} (d : Nat) (x : Carrier ds) : Carrier (d :: ds) :=
  let z := zero ds
  Jet.ofFn true fun k => if k.1 = 0 then x else z

/-- Variable jet `x(y) + t` at `t = 0` (for differentiating `f` at `x(y)`). -/
def varAt {ds : Shape} (p : Nat) (d : Nat) (x : Carrier ds) : Carrier (d :: ds) :=
  let o := one p ds
  let z := zero ds
  Jet.ofFn true fun k =>
    if k.1 = 0 then x
    else if k.1 = 1 then o
    else z

/-- Variable jet `t` on an interval `I` (for evaluating `f` over a box `I`, e.g., Taylor quadrature). -/
def varBox {ds : Shape} (p : Nat) (d : Nat) (I : SInterval) : Carrier (d :: ds) :=
  let v0 := ofSInterval ds I
  let o := one p ds
  let z := zero ds
  Jet.ofFn true fun k =>
    if k.1 = 0 then v0
    else if k.1 = 1 then o
    else z

/-- Negation on `Carrier s`. -/
def neg : (s : Shape) → Carrier s → Carrier s
  | [], I => SInterval.neg I
  | _ :: ds, j => Jet.ofFn j.smooth fun k => neg ds (j.get k)

/-- Addition on `Carrier s`. -/
def add : (s : Shape) → Carrier s → Carrier s → Carrier s
  | [], I, J => SInterval.add I J
  | _ :: ds, a, b => Jet.ofFn (a.smooth && b.smooth) fun k => add ds (a.get k) (b.get k)

/-- Subtraction on `Carrier s`. -/
def sub : (s : Shape) → Carrier s → Carrier s → Carrier s
  | [], I, J => SInterval.sub I J
  | _ :: ds, a, b => Jet.ofFn (a.smooth && b.smooth) fun k => sub ds (a.get k) (b.get k)

/-- Multiply a carrier by a scalar `SInterval` at precision `p`. -/
def scaleInterval (p : Nat) : (s : Shape) → SInterval → Carrier s → Carrier s
  | [], c, I => SInterval.mul p c I
  | _ :: ds, c, a => Jet.ofFn a.smooth fun k => scaleInterval p ds c (a.get k)

/-- Multiply a carrier by a rational scalar `q` at precision `p`. -/
def scaleRat (p : Nat) (s : Shape) (q : ℚ) (a : Carrier s) : Carrier s :=
  scaleInterval p s (SInterval.ofRat p q) a

/-- Sum of `n` carriers given by `f : (i : Nat) → i < n → Carrier s`. -/
def sumRange (s : Shape) : (n : Nat) → ((i : Nat) → i < n → Carrier s) → Carrier s
  | 0, _ => zero s
  | 1, f => f 0 Nat.zero_lt_one
  | n + 2, f =>
      add s (sumRange s (n + 1) (fun i hi => f i (Nat.lt_succ_of_lt hi))) (f (n + 1) (Nat.lt_succ_self (n + 1)))

/-- Multiplication on `Carrier s` via Cauchy product of Taylor jets.
    Short-circuits when either input is non-smooth. -/
def mul (p : Nat) : (s : Shape) → Carrier s → Carrier s → Carrier s
  | [], I, J => SInterval.mul p I J
  | d :: ds, a, b =>
      if a.smooth && b.smooth then
        Jet.ofFn true fun k =>
          sumRange ds (k.1 + 1) fun i hi =>
            mul p ds (a.get ⟨i, by omega⟩) (b.get ⟨k.1 - i, by omega⟩)
      else
        let v0 := mul p ds (a.get ⟨0, Nat.zero_lt_succ d⟩) (b.get ⟨0, Nat.zero_lt_succ d⟩)
        let rl := realLine ds
        Jet.ofFn false fun k => if k.1 = 0 then v0 else rl

/-- Exact squaring `a ^ 2` on `Carrier s`: uses `SInterval.pow _ 2` (`BinaryGrid.square`) at
    the scalar base (so `a ^ 2 ≥ 0` even when `0 ∈ a`) and symmetry for higher Taylor orders. -/
def square (p : Nat) : (s : Shape) → Carrier s → Carrier s
  | [], I => SInterval.pow p I 2
  | d :: ds, a =>
      let v0 := square p ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
      if a.smooth then
        Jet.ofFn true fun k =>
          if k.1 = 0 then v0
          else if k.1 % 2 = 0 then
            let half := k.1 / 2
            let cross := scaleInterval p ds (SInterval.ofInt p 2)
              (sumRange ds half fun i hi =>
                mul p ds (a.get ⟨i, by omega⟩) (a.get ⟨k.1 - i, by omega⟩))
            add ds cross (square p ds (a.get ⟨half, by omega⟩))
          else
            let pairs := (k.1 + 1) / 2
            scaleInterval p ds (SInterval.ofInt p 2)
              (sumRange ds pairs fun i hi =>
                mul p ds (a.get ⟨i, by omega⟩) (a.get ⟨k.1 - i, by omega⟩))
      else
        let rl := realLine ds
        Jet.ofFn false fun k => if k.1 = 0 then v0 else rl

/-- Reciprocal `1 / a` on `Carrier s` via the exact jet recurrence
    `r[0] = 1 / a[0]`, `r[k] = -r[0] * ∑_{j=0}^{k-1} a[j+1] * r[k-(j+1)]`. -/
def recip (p : Nat) : (s : Shape) → Carrier s → Carrier s
  | [], I => SInterval.recip p I
  | d :: ds, a =>
      let v0 := valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
      let ok := a.smooth && (v0.isPos || v0.isNeg)
      if !ok then
        Jet.ofFn false fun k =>
          if k.1 = 0 then recip p ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
          else realLine ds
      else
        let r0 := recip p ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
        Jet.build true fun k hk prev hsz =>
          match k with
          | 0 => r0
          | m + 1 =>
              let s := sumRange ds (m + 1) fun j hj =>
                let aTerm := a.get ⟨j + 1, by omega⟩
                let rTerm := prev[m - j]'(by omega)
                mul p ds aTerm rTerm
              neg ds (mul p ds r0 s)

/-- Division `a / b` on `Carrier s`. -/
def div (p : Nat) : (s : Shape) → Carrier s → Carrier s → Carrier s
  | [], I, J => SInterval.div p I J
  | d :: ds, a, b => mul p (d :: ds) a (recip p (d :: ds) b)

def powGo (p : Nat) (s : Shape) : Nat → Carrier s → Nat → Carrier s → Carrier s
  | 0, _, _, acc => acc
  | fuel + 1, base, n, acc =>
      if n == 0 then acc
      else
        let acc' := if n % 2 == 1 then mul p s acc base else acc
        let n' := n / 2
        if n' == 0 then acc'
        else powGo p s fuel (square p s base) n' acc'

/-- Natural power `a ^ n` on `Carrier s` via binary exponentiation using `square`. -/
def pow (p : Nat) : (s : Shape) → Carrier s → Nat → Carrier s
  | [], I, n => SInterval.pow p I n
  | d :: ds, _a, 0 => one p (d :: ds)
  | _d :: _ds, a, 1 => a
  | d :: ds, a, 2 => square p (d :: ds) a
  | d :: ds, a, n + 3 => powGo p (d :: ds) (n + 3) a (n + 3) (one p (d :: ds))

/-- Maximum of two carriers:
    - Both smooth and strictly separated (`vb.hi < va.lo` or `va.hi < vb.lo`): returns the winning jet with full smoothness!
    - Otherwise (kink straddled or non-smooth input): sound value enclosure with `smooth = false`
      and `realLine` for higher derivatives. -/
def max : (s : Shape) → Carrier s → Carrier s → Carrier s
  | [], I, J => SInterval.max I J
  | d :: ds, a, b =>
      if a.smooth && b.smooth then
        let va := valInterval (d :: ds) a
        let vb := valInterval (d :: ds) b
        if vb.hi.blt va.lo then a
        else if va.hi.blt vb.lo then b
        else
          let v0 := max ds (a.get ⟨0, Nat.zero_lt_succ d⟩) (b.get ⟨0, Nat.zero_lt_succ d⟩)
          let rl := realLine ds
          Jet.ofFn false fun k => if k.1 = 0 then v0 else rl
      else
        let v0 := max ds (a.get ⟨0, Nat.zero_lt_succ d⟩) (b.get ⟨0, Nat.zero_lt_succ d⟩)
        let rl := realLine ds
        Jet.ofFn false fun k => if k.1 = 0 then v0 else rl

/-- Minimum of two carriers. -/
def min : (s : Shape) → Carrier s → Carrier s → Carrier s
  | [], I, J => SInterval.min I J
  | d :: ds, a, b =>
      if a.smooth && b.smooth then
        let va := valInterval (d :: ds) a
        let vb := valInterval (d :: ds) b
        if va.hi.blt vb.lo then a
        else if vb.hi.blt va.lo then b
        else
          let v0 := min ds (a.get ⟨0, Nat.zero_lt_succ d⟩) (b.get ⟨0, Nat.zero_lt_succ d⟩)
          let rl := realLine ds
          Jet.ofFn false fun k => if k.1 = 0 then v0 else rl
      else
        let v0 := min ds (a.get ⟨0, Nat.zero_lt_succ d⟩) (b.get ⟨0, Nat.zero_lt_succ d⟩)
        let rl := realLine ds
        Jet.ofFn false fun k => if k.1 = 0 then v0 else rl

/-- Absolute value on `Carrier s`. -/
def abs : (s : Shape) → Carrier s → Carrier s
  | [], I => SInterval.abs I
  | d :: ds, a =>
      let va := valInterval (d :: ds) a
      if a.smooth && va.isPos then a
      else if a.smooth && va.isNeg then neg (d :: ds) a
      else
        Jet.ofFn false fun k =>
          if k.1 = 0 then abs ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
          else realLine ds

/-- Extract the `n`-th derivative `n! * j[n]` from a degree-`n` jet, or `realLine` if not smooth. -/
def extractDeriv (p : Nat) {ds : Shape} (n : Nat) (j : Carrier (n :: ds)) : Carrier ds :=
  if j.smooth then
    scaleInterval p ds (SInterval.ofInt p (n.factorial : Int)) (j.get ⟨n, Nat.lt_succ_self n⟩)
  else
    realLine ds

/-! ### Soundness Proofs for All Algebraic Operations -/

theorem soundAt_ofSInterval {p : Nat} {s : Shape} {I : SInterval} {c : ℝ}
    (hc : SInterval.mem p c I) (x₀ : DomPoint s) :
    SoundAt p s (ofSInterval s I) x₀ (fun _ => c) := by
  induction s generalizing I c with
  | nil => exact hc
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [ofSInterval] using ih hc y₀, fun _ => ?_⟩
      refine ⟨continuousAt_const, Filter.Eventually.of_forall fun _ => contDiffAt_const, fun k => ?_⟩
      simp only [ofSInterval, Jet.get_ofFn, taylorCoeff_const]
      split
      · exact ih hc y₀
      · exact ih (by simp [SInterval.mem_zero_iff]) y₀

theorem soundAt_zero (p : Nat) (s : Shape) (x₀ : DomPoint s) :
    SoundAt p s (zero s) x₀ (fun _ => 0) :=
  soundAt_ofSInterval (by simp [SInterval.mem_zero_iff]) x₀

theorem soundAt_one (p : Nat) (s : Shape) (x₀ : DomPoint s) :
    SoundAt p s (one p s) x₀ (fun _ => 1) :=
  soundAt_ofSInterval (by simpa using SInterval.mem_ofInt p 1) x₀

theorem soundAt_ofRat (p : Nat) (s : Shape) (q : ℚ) (x₀ : DomPoint s) :
    SoundAt p s (ofRat p s q) x₀ (fun _ => (q : ℝ)) :=
  soundAt_ofSInterval (SInterval.mem_ofRat p q) x₀

theorem soundAt_nonsmooth {p : Nat} {s : Shape} {I : SInterval}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} (h : SInterval.mem p (f x₀) I) :
    SoundAt p s (nonsmooth s I) x₀ f := by
  induction s with
  | nil => exact h
  | cons _ ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨?_, fun hsm => by simp [nonsmooth] at hsm⟩
      simpa [nonsmooth, Jet.get_ofFn] using ih (x₀ := y₀) h

theorem soundAt_realLine (p : Nat) (s : Shape) (x₀ : DomPoint s) (f : DomPoint s → ℝ) :
    SoundAt p s (realLine s) x₀ f := by
  induction s with
  | nil => exact SInterval.mem_realLine p (f ())
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [realLine, Jet.get] using ih y₀ (fun y => f (t₀, y)),
              fun h => by simp [realLine] at h⟩

theorem soundAt_lift {p : Nat} {ds : Shape} (d : Nat) {x : Carrier ds}
    {t₀ : ℝ} {y₀ : DomPoint ds} {g : DomPoint ds → ℝ}
    (hcont : ContinuousAt g y₀)
    (hx : SoundAt p ds x y₀ g) :
    SoundAt p (d :: ds) (lift d x) (t₀, y₀) (fun (_, y) => g y) := by
  refine ⟨by simpa [lift] using hx, fun _ => ?_⟩
  refine ⟨hcont.comp continuousAt_snd, Filter.Eventually.of_forall fun _ => contDiffAt_const, fun k => ?_⟩
  simp only [lift, Jet.get_ofFn, taylorCoeff_const]
  split
  · exact hx
  · exact soundAt_zero p ds y₀

theorem soundAt_varAt {p : Nat} {ds : Shape} (d : Nat) {x : Carrier ds}
    {y₀ : DomPoint ds} {g : DomPoint ds → ℝ}
    (hcont : ContinuousAt g y₀)
    (hx : SoundAt p ds x y₀ g) :
    SoundAt p (d :: ds) (varAt p d x) (0, y₀) (fun (t, y) => g y + t) := by
  refine ⟨by simpa [varAt] using hx, fun _ => ?_⟩
  refine ⟨(hcont.comp continuousAt_snd).add continuousAt_fst,
          Filter.Eventually.of_forall fun _ => contDiffAt_const.add contDiffAt_id, fun k => ?_⟩
  simp only [varAt, Jet.get_ofFn, taylorCoeff_add_const_id, add_zero]
  split
  · exact hx
  · split
    · exact soundAt_one p ds y₀
    · exact soundAt_zero p ds y₀

theorem soundAt_varBox {p : Nat} {ds : Shape} (d : Nat) {I : SInterval}
    {t₀ : ℝ} {y₀ : DomPoint ds} (ht : SInterval.mem p t₀ I) :
    SoundAt p (d :: ds) (varBox p d I) (t₀, y₀) (fun (t, _) => t) := by
  refine ⟨by simpa [varBox] using soundAt_ofSInterval ht y₀, fun _ => ?_⟩
  refine ⟨continuousAt_fst, Filter.Eventually.of_forall fun _ => contDiffAt_id, fun k => ?_⟩
  simp only [varBox, Jet.get_ofFn]
  have hid : (fun y : DomPoint ds => taylorCoeff k.1 (fun τ => τ) t₀) =
      (fun _ => if k.1 = 0 then t₀ else if k.1 = 1 then 1 else 0) := by
    funext _
    simpa using taylorCoeff_add_const_id k.1 0 t₀
  rw [hid]
  split
  · exact soundAt_ofSInterval ht y₀
  · split
    · exact soundAt_one p ds y₀
    · exact soundAt_zero p ds y₀

theorem soundAt_neg {p : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (neg s a) x₀ (fun x => -f x) := by
  induction s with
  | nil => exact SInterval.mem_neg ha
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [neg] using ih ha.1, fun hsm => ?_⟩
      have hsm' : a.smooth = true := by simpa [neg] using hsm
      obtain ⟨hcont, hcd, hcoeff⟩ := ha.2 hsm'
      refine ⟨hcont.neg, ?_, fun k => ?_⟩
      · filter_upwards [hcd] with y hy
        exact hy.neg
      · simp only [neg, Jet.get_ofFn, taylorCoeff_neg]
        exact ih (hcoeff k)

theorem soundAt_add {p : Nat} {s : Shape} {a b : Carrier s} {x₀ : DomPoint s}
    {f g : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) (hb : SoundAt p s b x₀ g) :
    SoundAt p s (add s a b) x₀ (fun x => f x + g x) := by
  induction s with
  | nil => exact SInterval.mem_add ha hb
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [add] using ih ha.1 hb.1, fun hsm => ?_⟩
      have ⟨hsa, hsb⟩ : a.smooth = true ∧ b.smooth = true := by
        simpa [add, Bool.and_eq_true] using hsm
      obtain ⟨hconta, hcda, hca⟩ := ha.2 hsa
      obtain ⟨hcontb, hcdb, hcb⟩ := hb.2 hsb
      refine ⟨hconta.add hcontb, ?_, fun k => ?_⟩
      · filter_upwards [hcda, hcdb] with y hya hyb
        exact hya.add hyb
      · simp only [add, Jet.get_ofFn]
        have hsum := ih (hca k) (hcb k)
        refine soundAt_congr ?_ hsum
        filter_upwards [hcda, hcdb] with y hya hyb
        have hle : (k.1 : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
          exact_mod_cast Nat.lt_succ_iff.mp k.2
        exact (taylorCoeff_add (hya.of_le hle) (hyb.of_le hle)).symm

theorem soundAt_sub {p : Nat} {s : Shape} {a b : Carrier s} {x₀ : DomPoint s}
    {f g : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) (hb : SoundAt p s b x₀ g) :
    SoundAt p s (sub s a b) x₀ (fun x => f x - g x) := by
  induction s with
  | nil => exact SInterval.mem_sub ha hb
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [sub] using ih ha.1 hb.1, fun hsm => ?_⟩
      have ⟨hsa, hsb⟩ : a.smooth = true ∧ b.smooth = true := by
        simpa [sub, Bool.and_eq_true] using hsm
      obtain ⟨hconta, hcda, hca⟩ := ha.2 hsa
      obtain ⟨hcontb, hcdb, hcb⟩ := hb.2 hsb
      refine ⟨hconta.sub hcontb, ?_, fun k => ?_⟩
      · filter_upwards [hcda, hcdb] with y hya hyb
        exact hya.sub hyb
      · simp only [sub, Jet.get_ofFn]
        have hdiff := ih (hca k) (hcb k)
        refine soundAt_congr ?_ hdiff
        filter_upwards [hcda, hcdb] with y hya hyb
        have hle : (k.1 : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
          exact_mod_cast Nat.lt_succ_iff.mp k.2
        exact (taylorCoeff_sub (hya.of_le hle) (hyb.of_le hle)).symm

theorem soundAt_scaleInterval {p : Nat} {s : Shape} {c : SInterval} {r : ℝ}
    {a : Carrier s} {x₀ : DomPoint s} {f : DomPoint s → ℝ}
    (hr : SInterval.mem p r c) (ha : SoundAt p s a x₀ f) :
    SoundAt p s (scaleInterval p s c a) x₀ (fun x => r * f x) := by
  induction s with
  | nil => exact SInterval.mem_mul hr ha
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [scaleInterval] using ih ha.1, fun hsm => ?_⟩
      have hsa : a.smooth = true := by simpa [scaleInterval] using hsm
      obtain ⟨hcont, hcd, hcoeff⟩ := ha.2 hsa
      refine ⟨continuousAt_const.mul hcont, ?_, fun k => ?_⟩
      · filter_upwards [hcd] with y hy
        exact contDiffAt_const.mul hy
      · simp only [scaleInterval, Jet.get_ofFn, taylorCoeff_const_mul]
        exact ih (hcoeff k)

theorem soundAt_scaleRat {p : Nat} {s : Shape} (q : ℚ) {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (scaleRat p s q a) x₀ (fun x => (q : ℝ) * f x) :=
  soundAt_scaleInterval (SInterval.mem_ofRat p q) ha

theorem soundAt_sumRange {p : Nat} {s : Shape} {n : Nat} {x₀ : DomPoint s}
    (terms : (i : Nat) → i < n → Carrier s)
    (funcs : Nat → DomPoint s → ℝ)
    (h : ∀ (i : Nat) (hi : i < n), SoundAt p s (terms i hi) x₀ (funcs i)) :
    SoundAt p s (sumRange s n terms) x₀ (fun x => ∑ i ∈ Finset.range n, funcs i x) := by
  induction n with
  | zero => simpa [sumRange] using soundAt_zero p s x₀
  | succ n ih =>
      cases n with
      | zero => simpa [sumRange] using h 0 Nat.zero_lt_one
      | succ m =>
          simp only [sumRange]
          have hadd := soundAt_add
            (ih (fun i hi => terms i (Nat.lt_succ_of_lt hi)) (fun i hi => h i (Nat.lt_succ_of_lt hi)))
            (h (m + 1) (Nat.lt_succ_self (m + 1)))
          exact soundAt_congr (Filter.Eventually.of_forall fun x => (Finset.sum_range_succ _ (m + 1)).symm) hadd

theorem soundAt_mul {p : Nat} {s : Shape} {a b : Carrier s} {x₀ : DomPoint s}
    {f g : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) (hb : SoundAt p s b x₀ g) :
    SoundAt p s (mul p s a b) x₀ (fun x => f x * g x) := by
  induction s with
  | nil => exact SInterval.mem_mul ha hb
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      unfold mul
      dsimp only
      by_cases hsm : (a.smooth && b.smooth) = true
      · simp only [hsm, ↓reduceIte]
        have ⟨hsa, hsb⟩ : a.smooth = true ∧ b.smooth = true := by simpa [Bool.and_eq_true] using hsm
        obtain ⟨hconta, hcda, hca⟩ := ha.2 hsa
        obtain ⟨hcontb, hcdb, hcb⟩ := hb.2 hsb
        refine ⟨by simpa [Jet.get_ofFn, sumRange] using ih ha.1 hb.1, fun _ => ?_⟩
        refine ⟨hconta.mul hcontb, ?_, fun k => ?_⟩
        · filter_upwards [hcda, hcdb] with y hya hyb
          exact hya.mul hyb
        · simp only [Jet.get_ofFn]
          have hsum := soundAt_sumRange (p := p) (s := ds) (n := k.1 + 1) (x₀ := y₀)
            (fun i hi => mul p ds (a.get ⟨i, by omega⟩) (b.get ⟨k.1 - i, by omega⟩))
            (fun i y => taylorCoeff i (fun τ => f (τ, y)) t₀ * taylorCoeff (k.1 - i) (fun τ => g (τ, y)) t₀)
            (fun i hi => ih (hca ⟨i, by omega⟩) (hcb ⟨k.1 - i, by omega⟩))
          refine soundAt_congr ?_ hsum
          filter_upwards [hcda, hcdb] with y hya hyb
          have hle : (k.1 : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
            exact_mod_cast Nat.lt_succ_iff.mp k.2
          exact (taylorCoeff_mul (hya.of_le hle) (hyb.of_le hle)).symm
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simpa [Jet.get_ofFn] using ih ha.1 hb.1, fun h => by simp at h⟩

private theorem sum_cauchy_sq_even (c : Nat → ℝ) (m : Nat) :
    ∑ i ∈ Finset.range (2 * m + 1), c i * c (2 * m - i) =
      2 * (∑ i ∈ Finset.range m, c i * c (2 * m - i)) + (c m) ^ 2 := by
  have hsplit : ∑ i ∈ Finset.range (2 * m + 1), c i * c (2 * m - i) =
      (∑ i ∈ Finset.range m, c i * c (2 * m - i)) +
      (∑ i ∈ Finset.range (m + 1), c (m + i) * c (2 * m - (m + i))) := by
    have h1 : 2 * m + 1 = m + (m + 1) := by omega
    rw [h1, Finset.sum_range_add]
  rw [hsplit]
  have hmid : ∑ i ∈ Finset.range (m + 1), c (m + i) * c (2 * m - (m + i)) =
      (c m) ^ 2 + ∑ i ∈ Finset.range m, c (m + (i + 1)) * c (2 * m - (m + (i + 1))) := by
    rw [Finset.sum_range_succ', add_zero]
    have hm0 : 2 * m - m = m := by omega
    rw [hm0, ← sq, add_comm]
  rw [hmid]
  have hsym : ∑ i ∈ Finset.range m, c (m + (i + 1)) * c (2 * m - (m + (i + 1))) =
      ∑ i ∈ Finset.range m, c i * c (2 * m - i) := by
    rw [← Finset.sum_range_reflect (fun i => c i * c (2 * m - i)) m]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h1 : 2 * m - (m + (i + 1)) = m - 1 - i := by omega
    have h2 : 2 * m - (m - 1 - i) = m + (i + 1) := by omega
    rw [h1, h2, mul_comm]
  rw [hsym]
  ring

private theorem sum_cauchy_sq_odd (c : Nat → ℝ) (m : Nat) :
    ∑ i ∈ Finset.range (2 * m + 2), c i * c (2 * m + 1 - i) =
      2 * (∑ i ∈ Finset.range (m + 1), c i * c (2 * m + 1 - i)) := by
  have hsplit : ∑ i ∈ Finset.range (2 * m + 2), c i * c (2 * m + 1 - i) =
      (∑ i ∈ Finset.range (m + 1), c i * c (2 * m + 1 - i)) +
      (∑ i ∈ Finset.range (m + 1), c (m + 1 + i) * c (2 * m + 1 - (m + 1 + i))) := by
    have h1 : 2 * m + 2 = (m + 1) + (m + 1) := by omega
    rw [h1, Finset.sum_range_add]
  rw [hsplit]
  have hsym : ∑ i ∈ Finset.range (m + 1), c (m + 1 + i) * c (2 * m + 1 - (m + 1 + i)) =
      ∑ i ∈ Finset.range (m + 1), c i * c (2 * m + 1 - i) := by
    rw [← Finset.sum_range_reflect (fun i => c i * c (2 * m + 1 - i)) (m + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h1 : 2 * m + 1 - (m + 1 + i) = m - i := by omega
    have h2 : 2 * m + 1 - (m - i) = m + 1 + i := by omega
    have h3 : m + 1 - 1 - i = m - i := by omega
    rw [h1, h3, h2, mul_comm]
  rw [hsym]
  ring

theorem soundAt_square {p : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (square p s a) x₀ (fun x => (f x) ^ 2) := by
  induction s with
  | nil =>
      cases x₀
      simpa [SoundAt, square] using SInterval.mem_pow ha 2
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      unfold square
      dsimp only
      by_cases hsa : a.smooth = true
      · simp only [hsa, ↓reduceIte]
        obtain ⟨hconta, hcda, hca⟩ := ha.2 hsa
        refine ⟨by simpa [Jet.get_ofFn] using ih ha.1, fun _ => ?_⟩
        refine ⟨hconta.pow 2, ?_, fun k => ?_⟩
        · filter_upwards [hcda] with y hya
          exact hya.pow 2
        · simp only [Jet.get_ofFn]
          by_cases hk0 : k.1 = 0
          · simp only [hk0, ↓reduceIte, taylorCoeff_zero]
            exact ih ha.1
          · simp only [hk0, ↓reduceIte]
            by_cases heven : k.1 % 2 = 0
            · simp only [heven, ↓reduceIte]
              have hsum := soundAt_sumRange (p := p) (s := ds) (n := k.1 / 2) (x₀ := y₀)
                (fun i hi => mul p ds (a.get ⟨i, by omega⟩) (a.get ⟨k.1 - i, by omega⟩))
                (fun i y => taylorCoeff i (fun τ => f (τ, y)) t₀ *
                  taylorCoeff (k.1 - i) (fun τ => f (τ, y)) t₀)
                (fun i hi => soundAt_mul (hca ⟨i, by omega⟩) (hca ⟨k.1 - i, by omega⟩))
              have h2 : SInterval.mem p (2 : ℝ) (SInterval.ofInt p 2) := by
                simpa using SInterval.mem_ofInt p 2
              have hcross := soundAt_scaleInterval h2 hsum
              have hdiag := ih (hca ⟨k.1 / 2, by omega⟩)
              have htot := soundAt_add hcross hdiag
              refine soundAt_congr ?_ htot
              filter_upwards [hcda] with y hya
              have hle : (k.1 : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
                exact_mod_cast Nat.lt_succ_iff.mp k.2
              have hsq : (fun τ => (f (τ, y)) ^ 2) = (fun τ => f (τ, y) * f (τ, y)) := by
                funext τ; ring
              rw [hsq, taylorCoeff_mul (hya.of_le hle) (hya.of_le hle)]
              set m := k.1 / 2
              have hk2 : k.1 = 2 * m := by omega
              have heq := (sum_cauchy_sq_even (fun i => taylorCoeff i (fun τ => f (τ, y)) t₀) m).symm
              simpa [hk2] using heq
            · simp only [heven, ↓reduceIte]
              have hsum := soundAt_sumRange (p := p) (s := ds) (n := (k.1 + 1) / 2) (x₀ := y₀)
                (fun i hi => mul p ds (a.get ⟨i, by omega⟩) (a.get ⟨k.1 - i, by omega⟩))
                (fun i y => taylorCoeff i (fun τ => f (τ, y)) t₀ *
                  taylorCoeff (k.1 - i) (fun τ => f (τ, y)) t₀)
                (fun i hi => soundAt_mul (hca ⟨i, by omega⟩) (hca ⟨k.1 - i, by omega⟩))
              have h2 : SInterval.mem p (2 : ℝ) (SInterval.ofInt p 2) := by
                simpa using SInterval.mem_ofInt p 2
              have hcross := soundAt_scaleInterval h2 hsum
              refine soundAt_congr ?_ hcross
              filter_upwards [hcda] with y hya
              have hle : (k.1 : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
                exact_mod_cast Nat.lt_succ_iff.mp k.2
              have hsq : (fun τ => (f (τ, y)) ^ 2) = (fun τ => f (τ, y) * f (τ, y)) := by
                funext τ; ring
              rw [hsq, taylorCoeff_mul (hya.of_le hle) (hya.of_le hle)]
              set m := k.1 / 2
              have hk2 : k.1 = 2 * m + 1 := by omega
              have hp2 : (k.1 + 1) / 2 = m + 1 := by omega
              have heq := (sum_cauchy_sq_odd (fun i => taylorCoeff i (fun τ => f (τ, y)) t₀) m).symm
              rw [hp2, hk2]
              simpa [Nat.add_assoc] using heq
      · simp only [hsa, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simpa [Jet.get_ofFn] using ih ha.1, fun h => by simp at h⟩

private theorem soundAt_powGo {p : Nat} {s : Shape} :
    ∀ (fuel : Nat) {base acc : Carrier s} {n : Nat} {x₀ : DomPoint s}
      {fb fa : DomPoint s → ℝ},
      n ≤ fuel → SoundAt p s base x₀ fb → SoundAt p s acc x₀ fa →
      SoundAt p s (powGo p s fuel base n acc) x₀ (fun x => fa x * (fb x) ^ n)
  | 0, _, _, n, _, _, _, hn, _, hacc => by
      have h0 : n = 0 := by omega
      subst h0
      simpa [powGo] using hacc
  | fuel + 1, base, acc, n, x₀, fb, fa, hn, hbase, hacc => by
      unfold powGo
      by_cases h0 : n = 0
      · subst h0; simpa using hacc
      · have hne : (n == 0) = false := beq_false_of_ne h0
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
        by_cases hq : n / 2 = 0
        · have hn1 : n = 1 := by omega
          subst hn1
          simpa using soundAt_mul hacc hbase
        · have hqne : (n / 2 == 0) = false := beq_false_of_ne hq
          simp only [hqne, Bool.false_eq_true, ↓reduceIte]
          by_cases hodd : n % 2 = 1
          · simp only [hodd, beq_self_eq_true, ↓reduceIte]
            have hrec := soundAt_powGo fuel (n := n / 2) (by omega)
              (soundAt_square hbase) (soundAt_mul hacc hbase)
            refine soundAt_congr (Filter.Eventually.of_forall fun x => ?_) hrec
            dsimp only
            have hpow : fb x ^ n = fb x * ((fb x) ^ 2) ^ (n / 2) := by
              conv_lhs => rw [hdiv, hodd, pow_add, pow_one, pow_mul, mul_comm]
            rw [hpow]; ring
          · have hmod0 : n % 2 = 0 := by omega
            have hmodne : (n % 2 == 1) = false := beq_false_of_ne hodd
            simp only [hmodne, Bool.false_eq_true, ↓reduceIte]
            have hrec := soundAt_powGo fuel (n := n / 2) (by omega)
              (soundAt_square hbase) hacc
            refine soundAt_congr (Filter.Eventually.of_forall fun x => ?_) hrec
            dsimp only
            have hpow : fb x ^ n = ((fb x) ^ 2) ^ (n / 2) := by
              conv_lhs => rw [hdiv, hmod0, add_zero, pow_mul]
            rw [hpow]

theorem soundAt_pow {p : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) (n : Nat) :
    SoundAt p s (pow p s a n) x₀ (fun x => (f x) ^ n) := by
  cases s with
  | nil =>
      cases x₀
      simpa [SoundAt, pow] using SInterval.mem_pow ha n
  | cons d ds =>
      match n with
      | 0 => simpa [pow] using soundAt_one p (d :: ds) x₀
      | 1 => simpa [pow] using ha
      | 2 => simpa [pow] using soundAt_square ha
      | n + 3 =>
          have h := soundAt_powGo (n + 3) (n := n + 3) (le_refl _) ha (soundAt_one p (d :: ds) x₀)
          simpa [pow] using h

theorem soundAt_recip {p : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (recip p s a) x₀ (fun x => (f x)⁻¹) := by
  induction s with
  | nil => exact SInterval.mem_recip ha
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      unfold recip
      dsimp only
      set v0 := valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
      set ok := a.smooth && (v0.isPos || v0.isNeg)
      by_cases hok : ok = true
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨hsa, hsign⟩ : a.smooth = true ∧ (v0.isPos = true ∨ v0.isNeg = true) := by
          simpa [ok, Bool.and_eq_true, Bool.or_eq_true] using hok
        obtain ⟨hconta, hcda, hca⟩ := ha.2 hsa
        have hmem0 : SInterval.mem p (f (t₀, y₀)) v0 := mem_valInterval ha.1
        have hne0 : f (t₀, y₀) ≠ 0 := by
          rcases hsign with hpos | hneg
          · exact ne_of_gt (SInterval.pos_of_isPos hpos hmem0)
          · exact ne_of_lt (SInterval.neg_of_isNeg hneg hmem0)
        have hne_ev : ∀ᶠ y in nhds y₀, f (t₀, y) ≠ 0 := by
          have hcont_y : ContinuousAt (fun y => f (t₀, y)) y₀ :=
            hconta.comp (continuousAt_const.prodMk continuousAt_id)
          exact hcont_y.eventually_ne hne0
        have hr0 : SoundAt p ds (recip p ds (a.get ⟨0, Nat.zero_lt_succ d⟩)) y₀ (fun y => (f (t₀, y))⁻¹) :=
          ih ha.1
        -- Prove soundness of every coefficient `k` of `Jet.build` by strong induction on `k.1`
        have hcoeff : ∀ (k : Fin (d + 1)),
            SoundAt p ds
              ((Jet.build true fun k hk prev hsz =>
                match k with
                | 0 => recip p ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
                | m + 1 =>
                    neg ds (mul p ds (recip p ds (a.get ⟨0, Nat.zero_lt_succ d⟩))
                      (sumRange ds (m + 1) fun j hj =>
                        mul p ds (a.get ⟨j + 1, by omega⟩) (prev[m - j]'(by omega))))).get k)
              y₀ (fun y => taylorCoeff k.1 (fun τ => (f (τ, y))⁻¹) t₀) := by
          intro ⟨k, hk⟩
          induction k using Nat.strong_induction_on with
          | ind k ihk =>
              obtain ⟨prev, hp, hprev, hval⟩ := Jet.get_build true
                (fun k hk prev hsz =>
                  match k with
                  | 0 => recip p ds (a.get ⟨0, Nat.zero_lt_succ d⟩)
                  | m + 1 =>
                      neg ds (mul p ds (recip p ds (a.get ⟨0, Nat.zero_lt_succ d⟩))
                        (sumRange ds (m + 1) fun j hj =>
                          mul p ds (a.get ⟨j + 1, by omega⟩) (prev[m - j]'(by omega)))))
                ⟨k, hk⟩
              rw [hval]
              cases k with
              | zero => simpa using hr0
              | succ m =>
                  dsimp only
                  have hmk : m + 1 < d + 1 := hk
                  have hp' : prev.size = m + 1 := hp
                  have hterms : SoundAt p ds
                      (sumRange ds (m + 1) fun j hj =>
                        mul p ds (a.get ⟨j + 1, by omega⟩) (prev[m - j]'(by omega)))
                      y₀
                      (fun y => ∑ j ∈ Finset.range (m + 1),
                        taylorCoeff (j + 1) (fun τ => f (τ, y)) t₀ *
                        taylorCoeff (m - j) (fun τ => (f (τ, y))⁻¹) t₀) := by
                    apply soundAt_sumRange
                    intro j hj
                    have hprev_eq := hprev ⟨m - j, by omega⟩ (by change m - j < m + 1; omega)
                    rw [hprev_eq]
                    exact soundAt_mul (hca ⟨j + 1, by omega⟩) (ihk (m - j) (by omega) (by omega))
                  have hprod := soundAt_neg (soundAt_mul hr0 hterms)
                  refine soundAt_congr ?_ hprod
                  filter_upwards [hcda, hne_ev] with y hya hyne
                  have hle : ((m + 1 : Nat) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
                    exact_mod_cast Nat.lt_succ_iff.mp hk
                  have hrec := taylorCoeff_inv_succ (hya.of_le hle) hyne
                  simpa [neg_mul] using hrec.symm
        refine ⟨by simpa using hcoeff ⟨0, Nat.zero_lt_succ d⟩, fun _ => ?_⟩
        refine ⟨hconta.inv₀ hne0, ?_, hcoeff⟩
        filter_upwards [hcda, hne_ev] with y hya hyne
        exact hya.inv hyne
      · simp only [hok, Bool.not_false, ↓reduceIte]
        refine ⟨by simpa using ih ha.1, fun h => by simp at h⟩

theorem soundAt_div {p : Nat} {s : Shape} {a b : Carrier s} {x₀ : DomPoint s}
    {f g : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) (hb : SoundAt p s b x₀ g) :
    SoundAt p s (div p s a b) x₀ (fun x => f x / g x) := by
  cases s with
  | nil => exact SInterval.mem_div ha hb
  | cons d ds =>
      simp only [div, div_eq_mul_inv]
      exact soundAt_mul ha (soundAt_recip hb)

private theorem lt_of_hi_blt_lo {p : Nat} {x y : ℝ} {I J : SInterval}
    (hlt : I.hi.blt J.lo = true) (hx : SInterval.mem p x I) (hy : SInterval.mem p y J) :
    x < y := by
  have h1 : (x : EReal) < (y : EReal) :=
    lt_of_le_of_lt hx.2 (lt_of_lt_of_le ((EBound.blt_iff p I.hi J.lo).1 hlt) hy.1)
  exact EReal.coe_lt_coe_iff.1 h1

theorem soundAt_max {p : Nat} {s : Shape} {a b : Carrier s} {x₀ : DomPoint s}
    {f g : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) (hb : SoundAt p s b x₀ g) :
    SoundAt p s (max s a b) x₀ (fun x => Max.max (f x) (g x)) := by
  induction s with
  | nil => exact SInterval.mem_max ha hb
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      unfold max
      dsimp only
      by_cases hsm : (a.smooth && b.smooth) = true
      · simp only [hsm, ↓reduceIte]
        have ⟨hsa, hsb⟩ : a.smooth = true ∧ b.smooth = true := by simpa [Bool.and_eq_true] using hsm
        by_cases hab : (valInterval (d :: ds) b).hi.blt (valInterval (d :: ds) a).lo = true
        · simp only [hab, ↓reduceIte]
          have hlt : g (t₀, y₀) < f (t₀, y₀) :=
            lt_of_hi_blt_lo hab (mem_valInterval hb) (mem_valInterval ha)
          have hev : f =ᶠ[nhds (t₀, y₀)] (fun x => Max.max (f x) (g x)) := by
            filter_upwards [(hb.2 hsb).1.eventually_lt (ha.2 hsa).1 hlt] with x hx
            exact (max_eq_left hx.le).symm
          exact soundAt_congr hev ha
        · simp only [hab, Bool.false_eq_true, ↓reduceIte]
          by_cases hba : (valInterval (d :: ds) a).hi.blt (valInterval (d :: ds) b).lo = true
          · simp only [hba, ↓reduceIte]
            have hlt : f (t₀, y₀) < g (t₀, y₀) :=
              lt_of_hi_blt_lo hba (mem_valInterval ha) (mem_valInterval hb)
            have hev : g =ᶠ[nhds (t₀, y₀)] (fun x => Max.max (f x) (g x)) := by
              filter_upwards [(ha.2 hsa).1.eventually_lt (hb.2 hsb).1 hlt] with x hx
              exact (max_eq_right hx.le).symm
            exact soundAt_congr hev hb
          · simp only [hba, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simpa using ih ha.1 hb.1, fun h => by simp at h⟩
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simpa using ih ha.1 hb.1, fun h => by simp at h⟩

theorem soundAt_min {p : Nat} {s : Shape} {a b : Carrier s} {x₀ : DomPoint s}
    {f g : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) (hb : SoundAt p s b x₀ g) :
    SoundAt p s (min s a b) x₀ (fun x => Min.min (f x) (g x)) := by
  induction s with
  | nil => exact SInterval.mem_min ha hb
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      unfold min
      dsimp only
      by_cases hsm : (a.smooth && b.smooth) = true
      · simp only [hsm, ↓reduceIte]
        have ⟨hsa, hsb⟩ : a.smooth = true ∧ b.smooth = true := by simpa [Bool.and_eq_true] using hsm
        by_cases hba : (valInterval (d :: ds) a).hi.blt (valInterval (d :: ds) b).lo = true
        · simp only [hba, ↓reduceIte]
          have hlt : f (t₀, y₀) < g (t₀, y₀) :=
            lt_of_hi_blt_lo hba (mem_valInterval ha) (mem_valInterval hb)
          have hev : f =ᶠ[nhds (t₀, y₀)] (fun x => Min.min (f x) (g x)) := by
            filter_upwards [(ha.2 hsa).1.eventually_lt (hb.2 hsb).1 hlt] with x hx
            exact (min_eq_left hx.le).symm
          exact soundAt_congr hev ha
        · simp only [hba, Bool.false_eq_true, ↓reduceIte]
          by_cases hab : (valInterval (d :: ds) b).hi.blt (valInterval (d :: ds) a).lo = true
          · simp only [hab, ↓reduceIte]
            have hlt : g (t₀, y₀) < f (t₀, y₀) :=
              lt_of_hi_blt_lo hab (mem_valInterval hb) (mem_valInterval ha)
            have hev : g =ᶠ[nhds (t₀, y₀)] (fun x => Min.min (f x) (g x)) := by
              filter_upwards [(hb.2 hsb).1.eventually_lt (ha.2 hsa).1 hlt] with x hx
              exact (min_eq_right hx.le).symm
            exact soundAt_congr hev hb
          · simp only [hab, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simpa using ih ha.1 hb.1, fun h => by simp at h⟩
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simpa using ih ha.1 hb.1, fun h => by simp at h⟩

theorem soundAt_abs {p : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) :
    SoundAt p s (abs s a) x₀ (fun x => |f x|) := by
  induction s with
  | nil => exact SInterval.mem_abs ha
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      unfold abs
      dsimp only
      by_cases hpos : (a.smooth && (valInterval (d :: ds) a).isPos) = true
      · simp only [hpos, ↓reduceIte]
        have ⟨hsa, hp⟩ : a.smooth = true ∧ (valInterval (d :: ds) a).isPos = true := by
          simpa [Bool.and_eq_true] using hpos
        have hgt : 0 < f (t₀, y₀) := SInterval.pos_of_isPos hp (mem_valInterval ha)
        have hev : f =ᶠ[nhds (t₀, y₀)] (fun x => |f x|) := by
          filter_upwards [continuousAt_const.eventually_lt (ha.2 hsa).1 hgt] with x hx
          exact (abs_of_pos hx).symm
        exact soundAt_congr hev ha
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
        by_cases hneg : (a.smooth && (valInterval (d :: ds) a).isNeg) = true
        · simp only [hneg, ↓reduceIte]
          have ⟨hsa, hn⟩ : a.smooth = true ∧ (valInterval (d :: ds) a).isNeg = true := by
            simpa [Bool.and_eq_true] using hneg
          have hlt : f (t₀, y₀) < 0 := SInterval.neg_of_isNeg hn (mem_valInterval ha)
          have hev : (fun x => -f x) =ᶠ[nhds (t₀, y₀)] (fun x => |f x|) := by
            filter_upwards [(ha.2 hsa).1.eventually_lt continuousAt_const hlt] with x hx
            exact (abs_of_neg hx).symm
          exact soundAt_congr hev (soundAt_neg ha)
        · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by simpa using ih ha.1, fun h => by simp at h⟩

/-- Unconditional soundness of `extractDeriv`:
    - When `j.smooth = true`, `extractDeriv p n j` encloses `iteratedDeriv n (fun τ => f (τ, y)) t₀`
      together with all of its `y`-derivatives (and certifies `ContDiffAt ℝ n`).
    - When `j.smooth = false`, returns `realLine`, which is unconditionally sound even for Mathlib's
      total `iteratedDeriv`! -/
theorem soundAt_extractDeriv {p : Nat} {ds : Shape} {n : Nat} {j : Carrier (n :: ds)}
    {t₀ : ℝ} {y₀ : DomPoint ds} {f : ℝ × DomPoint ds → ℝ}
    (hj : SoundAt p (n :: ds) j (t₀, y₀) f) :
    SoundAt p ds (extractDeriv p n j) y₀ (fun y => iteratedDeriv n (fun τ => f (τ, y)) t₀) := by
  unfold extractDeriv
  split
  · rename_i hsm
    obtain ⟨_, _, hcoeff⟩ := hj.2 hsm
    have hscaled := soundAt_scaleInterval (r := (n.factorial : ℝ))
      (by simpa using SInterval.mem_ofInt p (n.factorial : Int))
      (hcoeff ⟨n, Nat.lt_succ_self n⟩)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have heq : (fun y => (n.factorial : ℝ) * taylorCoeff n (fun τ => f (τ, y)) t₀) =
        (fun y => iteratedDeriv n (fun τ => f (τ, y)) t₀) := by
      funext y
      simp [taylorCoeff, mul_div_cancel₀ _ hfac]
    rwa [heq] at hscaled
  · exact soundAt_realLine p ds y₀ _

/-- Smoothness certificate extracted from `j.smooth = true`. -/
theorem contDiffAt_of_smooth {p : Nat} {ds : Shape} {n : Nat} {j : Carrier (n :: ds)}
    {t₀ : ℝ} {y₀ : DomPoint ds} {f : ℝ × DomPoint ds → ℝ}
    (hj : SoundAt p (n :: ds) j (t₀, y₀) f) (hsm : j.smooth = true) :
    ContDiffAt ℝ n (fun τ => f (τ, y₀)) t₀ :=
  ((hj.2 hsm).2.1).self_of_nhds

end Carrier
end Smooth
