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
    lower-order coefficients in `O(1)` time (avoiding exponential recomputation in ODEs). -/
def build (smooth : Bool) (step : (k : Nat) → (hk : k ≤ d) →
    (prev : Array α) → prev.size = k → α) : Jet α d :=
  let rec go (k : Nat) (hk : k ≤ d + 1) (acc : Array α) (hsz : acc.size = k) :
      { a : Array α // a.size = d + 1 } :=
    if hlt : k < d + 1 then
      let val := step k (Nat.lt_succ_iff.mp hlt) acc hsz
      go (k + 1) hlt (acc.push val) (by simp [hsz])
    else
      ⟨acc, by omega⟩
  let res := go 0 (Nat.zero_le _) (Array.mkEmpty (d + 1)) (by simp)
  ⟨res.1, res.2, smooth⟩

@[simp] theorem smooth_build (smooth : Bool)
    (step : (k : Nat) → (hk : k ≤ d) → (prev : Array α) → prev.size = k → α) :
    (build smooth step).smooth = smooth := rfl

private theorem build_go_get (step : (k : Nat) → (hk : k ≤ d) →
    (prev : Array α) → prev.size = k → α)
    (k : Nat) (hk : k ≤ d + 1) (acc : Array α) (hsz : acc.size = k)
    (i : Nat) (hi : i < k) :
    (build.go step k hk acc hsz).1[i]'(by rw [(build.go step k hk acc hsz).2]; omega) =
      acc[i]'(by omega) := by
  unfold build.go
  split
  · rename_i hlt
    have ih := build_go_get step (k + 1) hlt (acc.push (step k (Nat.lt_succ_iff.mp hlt) acc hsz))
      (by simp [hsz]) i (by omega)
    rw [ih, Array.getElem_push_lt (by omega)]
  · rfl
termination_by d + 1 - k

private theorem build_go_step (step : (k : Nat) → (hk : k ≤ d) →
    (prev : Array α) → prev.size = k → α)
    (k : Nat) (hk : k ≤ d) (acc : Array α) (hsz : acc.size = k) :
    ∃ (prev : Array α) (hp : prev.size = k),
      (∀ (j : Nat) (hj : j < k),
        prev[j]'(by omega) = (build.go step k (by omega) acc hsz).1[j]'(by rw [(build.go step k (by omega) acc hsz).2]; omega)) ∧
      (build.go step k (by omega) acc hsz).1[k]'(by rw [(build.go step k (by omega) acc hsz).2]; omega) =
        step k hk prev hp := by
  refine ⟨acc, hsz, ?_, ?_⟩
  · intro j hj
    exact (build_go_get step k (by omega) acc hsz j hj).symm
  · unfold build.go
    have hlt : k < d + 1 := Nat.lt_succ_of_le hk
    simp only [hlt, ↓reduceDIte]
    have hget := build_go_get step (k + 1) hlt (acc.push (step k hk acc hsz)) (by simp [hsz]) k (Nat.lt_succ_self k)
    rw [hget]
    subst hsz
    exact Array.getElem_push_eq

private theorem get_build_aux
    (step : (k : Nat) → (hk : k ≤ d) → (prev : Array α) → prev.size = k → α)
    (k : Fin (d + 1)) (m : Nat) (hm : m ≤ k.1) (acc : Array α) (hsz : acc.size = m) :
    ∃ (prev : Array α) (hp : prev.size = k.1),
      (∀ (j : Nat) (hj : j < k.1),
        prev[j]'(by omega) =
          (build.go step m (by omega) acc hsz).1[j]'(by rw [(build.go step m (by omega) acc hsz).2]; omega)) ∧
      (build.go step m (by omega) acc hsz).1[k.1]'(by rw [(build.go step m (by omega) acc hsz).2]; omega) =
        step k.1 (Nat.lt_succ_iff.mp k.2) prev hp := by
  by_cases heq : m = k.1
  · subst heq
    exact build_go_step step k.1 (Nat.lt_succ_iff.mp k.2) acc hsz
  · have hlt : m < d + 1 := by omega
    have hle : m + 1 ≤ k.1 := by omega
    obtain ⟨prev, hp, hprev, hval⟩ :=
      get_build_aux step k (m + 1) hle (acc.push (step m (Nat.lt_succ_iff.mp hlt) acc hsz)) (by simp [hsz])
    have hgo : build.go step m (by omega) acc hsz =
        build.go step (m + 1) hlt (acc.push (step m (Nat.lt_succ_iff.mp hlt) acc hsz)) (by simp [hsz]) := by
      conv_lhs => unfold build.go
      simp only [hlt, ↓reduceDIte]
    refine ⟨prev, hp, ?_, ?_⟩
    · intro j hj
      simpa only [hgo] using hprev j hj
    · simpa only [hgo] using hval
termination_by k.1 - m

/-- Induction principle for `Jet.build`: at every index `k`, `(build smooth step).get k`
    equals `step k _ prev _` where `prev` agrees with all earlier entries of the built jet. -/
theorem get_build (smooth : Bool)
    (step : (k : Nat) → (hk : k ≤ d) → (prev : Array α) → prev.size = k → α)
    (k : Fin (d + 1)) :
    ∃ (prev : Array α) (hp : prev.size = k.1),
      (∀ (j : Fin (d + 1)) (hj : j.1 < k.1), prev[j.1]'(by omega) = (build smooth step).get j) ∧
      (build smooth step).get k = step k.1 (Nat.lt_succ_iff.mp k.2) prev hp := by
  obtain ⟨prev, hp, hprev, hval⟩ :=
    get_build_aux step k 0 (Nat.zero_le _) (Array.mkEmpty (d + 1)) (by simp)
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

/-- Canonical product topology on `DomPoint s`. -/
instance instTopologicalSpaceDomPoint : (s : Shape) → TopologicalSpace (DomPoint s)
  | [] => inferInstanceAs (TopologicalSpace Unit)
  | _ :: ds => @instTopologicalSpaceProd ℝ (DomPoint ds) _ (instTopologicalSpaceDomPoint ds)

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

/-- Constant `SInterval` lifted across all axes of `s` (derivatives = 0). -/
def ofSInterval : (s : Shape) → SInterval → Carrier s
  | [], I => I
  | _d :: ds, I =>
      Jet.ofFn true fun k =>
        if k.1 = 0 then ofSInterval ds I else ofSInterval ds SInterval.zero

/-- Exact zero carrier of shape `s`. -/
def zero (s : Shape) : Carrier s := ofSInterval s SInterval.zero

/-- Exact one carrier of shape `s` at precision `p`. -/
def one (p : Nat) (s : Shape) : Carrier s := ofSInterval s (SInterval.ofInt p 1)

/-- Exact rational constant carrier of shape `s` at precision `p`. -/
def ofRat (p : Nat) (s : Shape) (q : ℚ) : Carrier s := ofSInterval s (SInterval.ofRat p q)

/-- Unbounded real-line carrier (non-smooth). -/
def realLine : (s : Shape) → Carrier s
  | [] => SInterval.realLine
  | _d :: ds => Jet.ofFn false fun _ => realLine ds

/-- Lift a `Carrier ds` to a constant jet in `Carrier (d :: ds)`. -/
def lift {ds : Shape} (d : Nat) (x : Carrier ds) : Carrier (d :: ds) :=
  Jet.ofFn true fun k => if k.1 = 0 then x else zero ds

/-- Variable jet `x(y) + t` at `t = 0` (for differentiating `f` at `x(y)`). -/
def varAt {ds : Shape} (p : Nat) (d : Nat) (x : Carrier ds) : Carrier (d :: ds) :=
  Jet.ofFn true fun k =>
    if k.1 = 0 then x
    else if k.1 = 1 then one p ds
    else zero ds

/-- Variable jet `t` on an interval `I` (for evaluating `f` over a box `I`, e.g., Taylor quadrature). -/
def varBox {ds : Shape} (p : Nat) (d : Nat) (I : SInterval) : Carrier (d :: ds) :=
  Jet.ofFn true fun k =>
    if k.1 = 0 then ofSInterval ds I
    else if k.1 = 1 then one p ds
    else zero ds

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
  | n + 1, f => add s (sumRange s n (fun i hi => f i (Nat.lt_succ_of_lt hi))) (f n (Nat.lt_succ_self n))

/-- Multiplication on `Carrier s` via Cauchy product of Taylor jets. -/
def mul (p : Nat) : (s : Shape) → Carrier s → Carrier s → Carrier s
  | [], I, J => SInterval.mul p I J
  | d :: ds, a, b =>
      Jet.ofFn (a.smooth && b.smooth) fun k =>
        sumRange ds (k.1 + 1) fun i hi =>
          mul p ds (a.get ⟨i, by omega⟩) (b.get ⟨k.1 - i, by omega⟩)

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

/-- Natural power `a ^ n` on `Carrier s`. -/
def pow (p : Nat) : (s : Shape) → Carrier s → Nat → Carrier s
  | [], I, n => SInterval.pow p I n
  | d :: ds, _a, 0 => one p (d :: ds)
  | _d :: _ds, a, 1 => a
  | d :: ds, a, n + 2 => mul p (d :: ds) a (pow p (d :: ds) a (n + 1))

/-- Maximum of two carriers:
    - Both smooth and strictly separated (`va > vb` or `vb > va`): returns the winning jet with full smoothness!
    - Otherwise (kink straddled or non-smooth input): sound value enclosure with `smooth = false`
      and `realLine` for higher derivatives. -/
def max : (s : Shape) → Carrier s → Carrier s → Carrier s
  | [], I, J => SInterval.max I J
  | d :: ds, a, b =>
      let va := valInterval (d :: ds) a
      let vb := valInterval (d :: ds) b
      if a.smooth && b.smooth && (SInterval.sub va vb).isPos then a
      else if a.smooth && b.smooth && (SInterval.sub vb va).isPos then b
      else
        Jet.ofFn false fun k =>
          if k.1 = 0 then max ds (a.get ⟨0, Nat.zero_lt_succ d⟩) (b.get ⟨0, Nat.zero_lt_succ d⟩)
          else realLine ds

/-- Minimum of two carriers. -/
def min : (s : Shape) → Carrier s → Carrier s → Carrier s
  | [], I, J => SInterval.min I J
  | d :: ds, a, b =>
      let va := valInterval (d :: ds) a
      let vb := valInterval (d :: ds) b
      if a.smooth && b.smooth && (SInterval.sub vb va).isPos then a
      else if a.smooth && b.smooth && (SInterval.sub va vb).isPos then b
      else
        Jet.ofFn false fun k =>
          if k.1 = 0 then min ds (a.get ⟨0, Nat.zero_lt_succ d⟩) (b.get ⟨0, Nat.zero_lt_succ d⟩)
          else realLine ds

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

theorem soundAt_realLine (p : Nat) (s : Shape) (x₀ : DomPoint s) (f : DomPoint s → ℝ) :
    SoundAt p s (realLine s) x₀ f := by
  induction s with
  | nil => exact SInterval.mem_realLine p (f ())
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [realLine] using ih y₀ (fun y => f (t₀, y)),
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
      simp only [sumRange, Finset.sum_range_succ]
      exact soundAt_add
        (ih (fun i hi => terms i (Nat.lt_succ_of_lt hi)) (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h n (Nat.lt_succ_self n))

theorem soundAt_mul {p : Nat} {s : Shape} {a b : Carrier s} {x₀ : DomPoint s}
    {f g : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) (hb : SoundAt p s b x₀ g) :
    SoundAt p s (mul p s a b) x₀ (fun x => f x * g x) := by
  induction s with
  | nil => exact SInterval.mem_mul ha hb
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨?_, fun hsm => ?_⟩
      · simp only [mul, Jet.get_ofFn, sumRange, Nat.sub_zero]
        have h0 := soundAt_add (soundAt_zero p ds y₀) (ih ha.1 hb.1)
        simpa using h0
      · have ⟨hsa, hsb⟩ : a.smooth = true ∧ b.smooth = true := by
          simpa [mul, Bool.and_eq_true] using hsm
        obtain ⟨hconta, hcda, hca⟩ := ha.2 hsa
        obtain ⟨hcontb, hcdb, hcb⟩ := hb.2 hsb
        refine ⟨hconta.mul hcontb, ?_, fun k => ?_⟩
        · filter_upwards [hcda, hcdb] with y hya hyb
          exact hya.mul hyb
        · simp only [mul, Jet.get_ofFn]
          have hsum := soundAt_sumRange (p := p) (s := ds) (n := k.1 + 1) (x₀ := y₀)
            (fun i hi => mul p ds (a.get ⟨i, by omega⟩) (b.get ⟨k.1 - i, by omega⟩))
            (fun i y => taylorCoeff i (fun τ => f (τ, y)) t₀ * taylorCoeff (k.1 - i) (fun τ => g (τ, y)) t₀)
            (fun i hi => ih (hca ⟨i, by omega⟩) (hcb ⟨k.1 - i, by omega⟩))
          refine soundAt_congr ?_ hsum
          filter_upwards [hcda, hcdb] with y hya hyb
          have hle : (k.1 : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
            exact_mod_cast Nat.lt_succ_iff.mp k.2
          exact (taylorCoeff_mul (hya.of_le hle) (hyb.of_le hle)).symm

theorem soundAt_pow {p : Nat} {s : Shape} {a : Carrier s} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) (n : Nat) :
    SoundAt p s (pow p s a n) x₀ (fun x => (f x) ^ n) := by
  cases s with
  | nil =>
      cases x₀
      simpa [SoundAt, pow] using SInterval.mem_pow ha n
  | cons d ds =>
      induction n with
      | zero => simpa [pow] using soundAt_one p (d :: ds) x₀
      | succ n ih =>
          cases n with
          | zero => simpa [pow] using ha
          | succ n =>
              simp only [pow]
              have hmul := soundAt_mul ha ih
              have heq : (fun x => f x * f x ^ (n + 1)) = (fun x => f x ^ (n + 2)) := by
                funext x; ring
              rwa [heq] at hmul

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

theorem soundAt_max {p : Nat} {s : Shape} {a b : Carrier s} {x₀ : DomPoint s}
    {f g : DomPoint s → ℝ} (ha : SoundAt p s a x₀ f) (hb : SoundAt p s b x₀ g) :
    SoundAt p s (max s a b) x₀ (fun x => Max.max (f x) (g x)) := by
  induction s with
  | nil => exact SInterval.mem_max ha hb
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      unfold max
      dsimp only
      by_cases hab : (a.smooth && b.smooth && (SInterval.sub (valInterval (d :: ds) a) (valInterval (d :: ds) b)).isPos) = true
      · simp only [hab, ↓reduceIte]
        have ⟨⟨hsa, hsb⟩, hpos⟩ : (a.smooth = true ∧ b.smooth = true) ∧
            (SInterval.sub (valInterval (d :: ds) a) (valInterval (d :: ds) b)).isPos = true := by
          simpa [Bool.and_eq_true] using hab
        have hlt : g (t₀, y₀) < f (t₀, y₀) := by
          have hsub := SInterval.mem_sub (mem_valInterval ha) (mem_valInterval hb)
          linarith [SInterval.pos_of_isPos hpos hsub]
        have hev : f =ᶠ[nhds (t₀, y₀)] (fun x => Max.max (f x) (g x)) := by
          filter_upwards [(hb.2 hsb).1.eventually_lt (ha.2 hsa).1 hlt] with x hx
          exact (max_eq_left hx.le).symm
        exact soundAt_congr hev ha
      · simp only [hab, Bool.false_eq_true, ↓reduceIte]
        by_cases hba : (a.smooth && b.smooth && (SInterval.sub (valInterval (d :: ds) b) (valInterval (d :: ds) a)).isPos) = true
        · simp only [hba, ↓reduceIte]
          have ⟨⟨hsa, hsb⟩, hpos⟩ : (a.smooth = true ∧ b.smooth = true) ∧
              (SInterval.sub (valInterval (d :: ds) b) (valInterval (d :: ds) a)).isPos = true := by
            simpa [Bool.and_eq_true] using hba
          have hlt : f (t₀, y₀) < g (t₀, y₀) := by
            have hsub := SInterval.mem_sub (mem_valInterval hb) (mem_valInterval ha)
            linarith [SInterval.pos_of_isPos hpos hsub]
          have hev : g =ᶠ[nhds (t₀, y₀)] (fun x => Max.max (f x) (g x)) := by
            filter_upwards [(ha.2 hsa).1.eventually_lt (hb.2 hsb).1 hlt] with x hx
            exact (max_eq_right hx.le).symm
          exact soundAt_congr hev hb
        · simp only [hba, Bool.false_eq_true, ↓reduceIte]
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
      by_cases hba : (a.smooth && b.smooth && (SInterval.sub (valInterval (d :: ds) b) (valInterval (d :: ds) a)).isPos) = true
      · simp only [hba, ↓reduceIte]
        have ⟨⟨hsa, hsb⟩, hpos⟩ : (a.smooth = true ∧ b.smooth = true) ∧
            (SInterval.sub (valInterval (d :: ds) b) (valInterval (d :: ds) a)).isPos = true := by
          simpa [Bool.and_eq_true] using hba
        have hlt : f (t₀, y₀) < g (t₀, y₀) := by
          have hsub := SInterval.mem_sub (mem_valInterval hb) (mem_valInterval ha)
          linarith [SInterval.pos_of_isPos hpos hsub]
        have hev : f =ᶠ[nhds (t₀, y₀)] (fun x => Min.min (f x) (g x)) := by
          filter_upwards [(ha.2 hsa).1.eventually_lt (hb.2 hsb).1 hlt] with x hx
          exact (min_eq_left hx.le).symm
        exact soundAt_congr hev ha
      · simp only [hba, Bool.false_eq_true, ↓reduceIte]
        by_cases hab : (a.smooth && b.smooth && (SInterval.sub (valInterval (d :: ds) a) (valInterval (d :: ds) b)).isPos) = true
        · simp only [hab, ↓reduceIte]
          have ⟨⟨hsa, hsb⟩, hpos⟩ : (a.smooth = true ∧ b.smooth = true) ∧
              (SInterval.sub (valInterval (d :: ds) a) (valInterval (d :: ds) b)).isPos = true := by
            simpa [Bool.and_eq_true] using hab
          have hlt : g (t₀, y₀) < f (t₀, y₀) := by
            have hsub := SInterval.mem_sub (mem_valInterval ha) (mem_valInterval hb)
            linarith [SInterval.pos_of_isPos hpos hsub]
          have hev : g =ᶠ[nhds (t₀, y₀)] (fun x => Min.min (f x) (g x)) := by
            filter_upwards [(hb.2 hsb).1.eventually_lt (ha.2 hsa).1 hlt] with x hx
            exact (min_eq_right hx.le).symm
          exact soundAt_congr hev hb
        · simp only [hab, Bool.false_eq_true, ↓reduceIte]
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
