module

public import Smooth.Dynamics.LyapunovN
public import Smooth.Multi.SecondOrder
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Validated ODE Enclosures (`Smooth.Dynamics.Flow`)

A kernel-checked integrator for autonomous polynomial systems `y' = f y`. A successful check
proves that the solution **exists** on `[0, T]`, stays in a stated box, and ends in a stated box.
Solutions are unique by `IsSolOn.unique`.

Each step has two parts:

1. **A priori enclosure.** If `|f| ≤ M` on the current box widened by `a`, and `h * M ≤ a`, then
   Picard-Lindelöf gives a solution on `[0, h]` inside the widened box.
2. **Taylor tightening.** With `L` the Lie derivative along `f`,
   `|e (y t) - ∑ k < p, t^k / k! * (L^k e) (y 0)| ≤ K * t^p / p!`, where `K` bounds `L^p e` on the
   a priori enclosure.
-/

namespace Smooth.Dynamics.Flow

open Set Metric Smooth.Multi Smooth.Dynamics.LyapunovN
open scoped Nat NNReal Topology

variable {n : ℕ}

/-! ### Solutions -/

/-- The vector field of a list of polynomial components. -/
noncomputable def field (f : Fin n → MExpr n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (f i).denote x

/-- `y` solves `y' = F y` on `[a, b]`, with one-sided derivatives at the endpoints. -/
def IsSolOn (F : (Fin n → ℝ) → Fin n → ℝ) (y : ℝ → Fin n → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt y (F (y t)) (Icc a b) t

theorem contDiff_denote (e : MExpr n) : ContDiff ℝ 1 e.denote := by
  induction e with
  | const q => exact contDiff_const
  | var i => exact contDiff_pi.mp contDiff_id i
  | add a b iha ihb => exact iha.add ihb
  | sub a b iha ihb => exact iha.sub ihb
  | mul a b iha ihb => exact iha.mul ihb

theorem contDiff_field (f : Fin n → MExpr n) : ContDiff ℝ 1 (field f) :=
  contDiff_pi.mpr fun i => contDiff_denote (f i)

theorem IsSolOn.continuousOn {F : (Fin n → ℝ) → Fin n → ℝ} {y : ℝ → Fin n → ℝ} {a b : ℝ}
    (h : IsSolOn F y a b) : ContinuousOn y (Icc a b) :=
  fun t ht => (h t ht).continuousWithinAt

theorem IsSolOn.hasDerivAt {F : (Fin n → ℝ) → Fin n → ℝ} {y : ℝ → Fin n → ℝ} {a b t : ℝ}
    (h : IsSolOn F y a b) (ht : t ∈ Ioo a b) : HasDerivAt y (F (y t)) t :=
  (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Two solutions that meet at `m` glue to one solution. -/
theorem IsSolOn.glue {F : (Fin n → ℝ) → Fin n → ℝ} {y₁ y₂ : ℝ → Fin n → ℝ} {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) (h₁ : IsSolOn F y₁ a m) (h₂ : IsSolOn F y₂ m b)
    (e : y₁ m = y₂ m) : IsSolOn F (fun t => if t ≤ m then y₁ t else y₂ t) a b := by
  set y : ℝ → Fin n → ℝ := fun t => if t ≤ m then y₁ t else y₂ t with hy
  have hy₁ : EqOn y y₁ (Icc a m) := fun t ht => by simp [hy, ht.2]
  have hy₂ : EqOn y y₂ (Icc m b) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [hy, e]
    · simp [hy, not_le.mpr hlt]
  have d₁ : ∀ t ∈ Icc a m, HasDerivWithinAt y (F (y t)) (Icc a m) t := fun t ht => by
    rw [hy₁ ht]
    exact (h₁ t ht).congr hy₁ (hy₁ ht)
  have d₂ : ∀ t ∈ Icc m b, HasDerivWithinAt y (F (y t)) (Icc m b) t := fun t ht => by
    rw [hy₂ ht]
    exact (h₂ t ht).congr hy₂ (hy₂ ht)
  intro t ht
  rcases lt_trichotomy t m with hlt | rfl | hgt
  · refine (d₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
      fun x hx => ⟨hx.1.1, le_of_lt hx.2⟩
  · rw [← Icc_union_Icc_eq_Icc ham hmb]
    exact (d₁ t ⟨ht.1, le_rfl⟩).union (d₂ t ⟨le_rfl, ht.2⟩)
  · refine (d₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt))
      fun x hx => ⟨le_of_lt hx.2, hx.1.2⟩

/-- An autonomous solution can be shifted in time. -/
theorem IsSolOn.shift {F : (Fin n → ℝ) → Fin n → ℝ} {y : ℝ → Fin n → ℝ} {T : ℝ}
    (h : IsSolOn F y 0 T) (s : ℝ) : IsSolOn F (fun t => y (t - s)) s (s + T) := by
  intro t ht
  have ht' : t - s ∈ Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub : HasDerivWithinAt (fun u : ℝ => u - s) 1 (Icc s (s + T)) t :=
    ((hasDerivAt_id t).sub_const s).hasDerivWithinAt
  have hmaps : MapsTo (fun u : ℝ => u - s) (Icc s (s + T)) (Icc 0 T) :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hc := (h (t - s) ht').scomp t hsub hmaps
  rw [one_smul] at hc
  exact hc

/-- Solutions of a polynomial system are unique. -/
theorem IsSolOn.unique {f : Fin n → MExpr n} {y₁ y₂ : ℝ → Fin n → ℝ} {T : ℝ}
    (h₁ : IsSolOn (field f) y₁ 0 T) (h₂ : IsSolOn (field f) y₂ 0 T) (h0 : y₁ 0 = y₂ 0) :
    EqOn y₁ y₂ (Icc 0 T) := by
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc.image_of_continuousOn h₁.continuousOn).isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc.image_of_continuousOn h₂.continuousOn).isBounded.subset_closedBall 0
  let R := max R₁ R₂
  obtain ⟨K, hK⟩ := (contDiff_field f).contDiffOn.exists_lipschitzOnWith (s := closedBall 0 R)
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have right : ∀ {y : ℝ → Fin n → ℝ}, IsSolOn (field f) y 0 T → ∀ t ∈ Ico 0 T,
      HasDerivWithinAt y (field f (y t)) (Ici t) t := by
    intro y hy t ht
    refine (hy t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) fun x hx => ⟨ht.1.trans hx.1, hx.2⟩
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => field f)
    (s := fun _ => closedBall 0 R) (K := K) (fun _ _ => hK) h₁.continuousOn (right h₁) ?_
    h₂.continuousOn (right h₂) ?_ h0
  · exact fun t ht => closedBall_subset_closedBall (le_max_left _ _)
      (hR₁ (mem_image_of_mem _ ⟨ht.1, ht.2.le⟩))
  · exact fun t ht => closedBall_subset_closedBall (le_max_right _ _)
      (hR₂ (mem_image_of_mem _ ⟨ht.1, ht.2.le⟩))

/-! ### Local existence -/

/-- If `|f| ≤ M` on the box widened by `a`, and `h * M ≤ a`, a solution exists on `[0, h]`
inside the widened box. -/
theorem exists_local (f : Fin n → MExpr n) {c r : Fin n → ℚ} {a M h : ℚ} (ha : 0 ≤ a)
    (hM : 0 ≤ M) (hh : 0 ≤ h) (hMh : h * M ≤ a)
    (hbound : ∀ x, InBox c (fun i => r i + a) x → ∀ i, |(f i).denote x| ≤ (M : ℝ))
    {x₀ : Fin n → ℝ} (hx₀ : InBox c r x₀) :
    ∃ z : ℝ → Fin n → ℝ, z 0 = x₀ ∧ IsSolOn (field f) z 0 h ∧
      ∀ t ∈ Icc (0 : ℝ) h, InBox c (fun i => r i + a) (z t) := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hM' : (0 : ℝ) ≤ M := by exact_mod_cast hM
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have hMh' : (h : ℝ) * M ≤ a := by exact_mod_cast hMh
  have hsub : ∀ x ∈ closedBall x₀ a, InBox c (fun i => r i + a) x := by
    intro x hx i
    have hd : |x i - x₀ i| ≤ (a : ℝ) := by
      have := (dist_le_pi_dist x x₀ i).trans (mem_closedBall.mp hx)
      simpa [Real.dist_eq] using this
    have e : x i - (c i : ℝ) = (x i - x₀ i) + (x₀ i - c i) := by ring
    rw [e]
    push_cast
    exact (abs_add_le _ _).trans (by linarith [hx₀ i])
  obtain ⟨K, hK⟩ := (contDiff_field f).contDiffOn.exists_lipschitzOnWith
    (s := closedBall x₀ (a : ℝ)) one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  let t₀ : Icc (0 : ℝ) h := ⟨0, le_rfl, hh'⟩
  let A : ℝ≥0 := ⟨(a : ℝ), ha'⟩
  let L : ℝ≥0 := ⟨(M : ℝ), hM'⟩
  have hPL : IsPicardLindelof (fun _ : ℝ => field f) t₀ x₀ A 0 L K :=
    { lipschitzOnWith := fun _ _ => hK
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x hx => by
        refine (pi_norm_le_iff_of_nonneg hM').mpr fun i => ?_
        simpa [field, Real.norm_eq_abs] using hbound x (hsub x hx) i
      mul_max_le := by
        change (M : ℝ) * max ((h : ℝ) - 0) (0 - 0) ≤ (a : ℝ) - 0
        rw [show max ((h : ℝ) - 0) (0 - 0) = h by simp [hh']]
        linarith }
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self (by simp))
  refine ⟨α.compProj, ?_, ?_, ?_⟩
  · simpa [t₀] using (show α.compProj (t₀ : ℝ) = x₀ by
      rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀])
  · intro t ht
    apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hPL.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hPL.mul_max_le)
      x₀ ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  · intro t _
    exact hsub _ (α.compProj_mem_closedBall hPL.mul_max_le)

/-! ### Taylor remainder along a solution -/

/-- If `u 0 = 0` and `|u' t| ≤ K t^p / p!`, then `|u t| ≤ K t^(p+1) / (p+1)!`. -/
theorem abs_le_of_deriv_bound {u u' : ℝ → ℝ} {h K : ℝ} {p : ℕ}
    (hu : ContinuousOn u (Icc 0 h)) (hd : ∀ t ∈ Ioo 0 h, HasDerivAt u (u' t) t) (h0 : u 0 = 0)
    (hb : ∀ t ∈ Ioo 0 h, |u' t| ≤ K * t ^ p / (p ! : ℝ)) :
    ∀ t ∈ Icc 0 h, |u t| ≤ K * t ^ (p + 1) / ((p + 1)! : ℝ) := by
  let g : ℝ → ℝ := fun t => K * t ^ (p + 1) / ((p + 1)! : ℝ)
  have hg : ∀ t, HasDerivAt g (K * t ^ p / (p ! : ℝ)) t := by
    intro t
    have hne : (p ! : ℝ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
    have hp : ((p : ℝ) + 1) ≠ 0 := by positivity
    have := ((hasDerivAt_pow (p + 1) t).const_mul K).div_const ((p + 1)! : ℝ)
    convert this using 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hgc : ContinuousOn g (Icc 0 h) :=
    (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt).continuousOn
  have m₁ : MonotoneOn (fun t => g t - u t) (Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hgc.sub hu)
    · rw [interior_Icc]
      exact fun t ht => ((hg t).fun_sub (hd t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((hg t).sub (hd t ht)).deriv]
      linarith [(abs_le.mp (hb t ht)).2]
  have m₂ : MonotoneOn (fun t => g t + u t) (Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hgc.add hu)
    · rw [interior_Icc]
      exact fun t ht => ((hg t).fun_add (hd t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((hg t).add (hd t ht)).deriv]
      linarith [(abs_le.mp (hb t ht)).1]
  intro t ht
  have h0m : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, ht.1.trans ht.2⟩
  have g0 : g 0 = 0 := by simp [g]
  have a₁ := m₁ h0m ht ht.1
  have a₂ := m₂ h0m ht ht.1
  simp only [g0, h0, sub_zero, add_zero] at a₁ a₂
  exact abs_le.mpr ⟨by simp only [g] at a₂; linarith, by simp only [g] at a₁; linarith⟩

/-! ### Lie derivatives on term lists

The Taylor coefficients of a flow are iterated Lie derivatives. They are computed directly on
sorted term lists: each monomial is differentiated factor by factor, and the results are merged.
This avoids expanding the product rule symbolically, which dominated kernel time. -/

open MExpr in
/-- The Lie derivative of `c * pre * m` along the rows `fT`, differentiating only the factors of
`m`. -/
def lieMono (fT : Fin n → Terms n) (c : ℚ) : List (Fin n) → List (Fin n) → Terms n
  | _, [] => []
  | pre, v :: rest => addTerms (scaleTerms (c, pre ++ rest) (fT v)) (lieMono fT c (pre ++ [v]) rest)

open MExpr in
/-- The Lie derivative of a term list along the rows `fT`. -/
def lieT (fT : Fin n → Terms n) (p : Terms n) : Terms n :=
  p.foldr (fun t acc => addTerms (lieMono fT t.1 [] t.2) acc) []

open MExpr in
theorem monoVal_append (a b : List (Fin n)) (x : Fin n → ℝ) :
    monoVal (a ++ b) x = monoVal a x * monoVal b x := by
  simp [monoVal, List.map_append, List.prod_append]

open MExpr in
theorem hasDerivAt_lieMono (fT : Fin n → Terms n) {z : ℝ → Fin n → ℝ} {t : ℝ}
    (hz : ∀ i, HasDerivAt (fun s => z s i) (termsVal (fT i) (z t)) t) (c : ℚ) :
    ∀ (m pre : List (Fin n)), ∃ D, HasDerivAt (fun s => monoVal m (z s)) D t ∧
      termsVal (lieMono fT c pre m) (z t) = c * monoVal pre (z t) * D
  | [], pre => ⟨0, by simpa [monoVal] using hasDerivAt_const t (1 : ℝ), by
      simp [lieMono, termsVal]⟩
  | v :: rest, pre => by
      obtain ⟨D, hD, hv⟩ := hasDerivAt_lieMono fT hz c rest (pre ++ [v])
      refine ⟨termsVal (fT v) (z t) * monoVal rest (z t) + z t v * D, ?_, ?_⟩
      · have h := (hz v).fun_mul hD
        simpa [monoVal] using h
      · simp only [lieMono, termsVal_addTerms, termsVal_scaleTerms, hv, monoVal_append]
        simp only [monoVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        ring

open MExpr in
/-- The chain rule for term lists: along a solution of the field `fT`, the value of `p` changes at
the rate given by `lieT fT p`. -/
theorem hasDerivAt_lieT (fT : Fin n → Terms n) {z : ℝ → Fin n → ℝ} {t : ℝ}
    (hz : ∀ i, HasDerivAt (fun s => z s i) (termsVal (fT i) (z t)) t) :
    ∀ p : Terms n, HasDerivAt (fun s => termsVal p (z s)) (termsVal (lieT fT p) (z t)) t
  | [] => by simpa [lieT, termsVal] using hasDerivAt_const t (0 : ℝ)
  | (c, m) :: r => by
      obtain ⟨D, hD, hv⟩ := hasDerivAt_lieMono fT hz c m []
      have h := (hD.const_mul (c : ℝ)).fun_add (hasDerivAt_lieT fT hz r)
      have hl : lieT fT ((c, m) :: r) = addTerms (lieMono fT c [] m) (lieT fT r) := rfl
      rw [hl, termsVal_addTerms, hv]
      simpa [termsVal, monoVal] using h

open MExpr in
/-- `lieT` depends only on the polynomial function a term list represents. -/
theorem lieT_congr (fT : Fin n → Terms n) {p q : Terms n} (h : ∀ y, termsVal p y = termsVal q y)
    (x : Fin n → ℝ) : termsVal (lieT fT p) x = termsVal (lieT fT q) x := by
  let v : Fin n → ℝ := fun i => termsVal (fT i) x
  let z : ℝ → Fin n → ℝ := fun s i => x i + s * v i
  have hz0 : z 0 = x := by funext i; simp [z]
  have hz : ∀ i, HasDerivAt (fun s => z s i) (termsVal (fT i) (z 0)) 0 := by
    intro i
    rw [hz0]
    simpa [z, v] using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
  have hp := hasDerivAt_lieT fT hz p
  have hq := hasDerivAt_lieT fT hz q
  have he : (fun s => termsVal p (z s)) = fun s => termsVal q (z s) := funext fun s => h (z s)
  rw [he] at hp
  rw [← hz0]
  exact hp.unique hq

/-- The Lie derivative of `e` along `f`, in normal form. -/
def lie (f : Fin n → MExpr n) (e : MExpr n) : MExpr n :=
  MExpr.ofTerms (lieT (fun i => (f i).toTerms) e.toTerms)

theorem denote_lie_eq (f : Fin n → MExpr n) (e : MExpr n) (x : Fin n → ℝ) :
    (lie f e).denote x = MExpr.termsVal (lieT (fun i => (f i).toTerms) e.toTerms) x :=
  MExpr.denote_ofTerms _ x

/-- The chain rule for `lie`: along a solution of `f`, `e` changes at the rate `lie f e`. -/
theorem hasDerivAt_lie (f : Fin n → MExpr n) (e : MExpr n) {z : ℝ → Fin n → ℝ} {t : ℝ}
    (hz : ∀ i, HasDerivAt (fun s => z s i) ((f i).denote (z t)) t) :
    HasDerivAt (fun s => e.denote (z s)) ((lie f e).denote (z t)) t := by
  have h := hasDerivAt_lieT (fun i => (f i).toTerms) (z := z) (t := t)
    (fun i => by simpa [MExpr.termsVal_toTerms] using hz i) e.toTerms
  rw [denote_lie_eq]
  simpa [MExpr.termsVal_toTerms] using h

/-- `k`-fold Lie derivative. -/
def lieN (f : Fin n → MExpr n) : ℕ → MExpr n → MExpr n
  | 0, e => e
  | k + 1, e => lieN f k (lie f e)

/-- The order-`p` Taylor polynomial of `e` along the flow, as a function of time. -/
noncomputable def taylorVal (f : Fin n → MExpr n) (t : ℝ) (p : ℕ) (e : MExpr n)
    (x : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.range p, t ^ k / (k ! : ℝ) * (lieN f k e).denote x

theorem hasDerivAt_term (k : ℕ) (c t : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ (k + 1) / ((k + 1)! : ℝ) * c) (t ^ k / (k ! : ℝ) * c) t := by
  have hne : (k ! : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hp : ((k : ℝ) + 1) ≠ 0 := by positivity
  have := ((hasDerivAt_pow (k + 1) t).div_const ((k + 1)! : ℝ)).mul_const c
  convert this using 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem taylorVal_succ (f : Fin n → MExpr n) (t : ℝ) (p : ℕ) (e : MExpr n) (x : Fin n → ℝ) :
    taylorVal f t (p + 1) e x =
      (∑ k ∈ Finset.range p, t ^ (k + 1) / ((k + 1)! : ℝ) * (lieN f k (lie f e)).denote x) +
        e.denote x := by
  simp [taylorVal, Finset.sum_range_succ', lieN]

theorem hasDerivAt_taylorVal (f : Fin n → MExpr n) (t : ℝ) (p : ℕ) (e : MExpr n)
    (x : Fin n → ℝ) :
    HasDerivAt (fun s => taylorVal f s (p + 1) e x) (taylorVal f t p (lie f e) x) t := by
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ k ∈ Finset.range p,
        s ^ (k + 1) / ((k + 1)! : ℝ) * (lieN f k (lie f e)).denote x)
      (∑ k ∈ Finset.range p, t ^ k / (k ! : ℝ) * (lieN f k (lie f e)).denote x) t :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_term k _ t
  have hadd := hsum.add_const (e.denote x)
  have he : (fun s => taylorVal f s (p + 1) e x) = fun s =>
      (∑ k ∈ Finset.range p, s ^ (k + 1) / ((k + 1)! : ℝ) * (lieN f k (lie f e)).denote x) +
        e.denote x := funext fun s => taylorVal_succ f s p e x
  rw [he]
  exact hadd

/-- Taylor's theorem along a solution, with a remainder bounded on an enclosure `Y`. -/
theorem taylor_bound {f : Fin n → MExpr n} {z : ℝ → Fin n → ℝ} {h : ℝ}
    (hz : IsSolOn (field f) z 0 h) {Y : (Fin n → ℝ) → Prop} (hY : ∀ t ∈ Icc 0 h, Y (z t))
    (p : ℕ) (e : MExpr n) (K : ℝ) (hK : ∀ x, Y x → |(lieN f p e).denote x| ≤ K) :
    ∀ t ∈ Icc 0 h, |e.denote (z t) - taylorVal f t p e (z 0)| ≤ K * t ^ p / (p ! : ℝ) := by
  induction p generalizing e with
  | zero =>
      intro t ht
      simpa [taylorVal, lieN] using hK _ (hY t ht)
  | succ p ih =>
      have hd : ∀ t ∈ Ioo 0 h, HasDerivAt
          (fun s => e.denote (z s) - taylorVal f s (p + 1) e (z 0))
          ((lie f e).denote (z t) - taylorVal f t p (lie f e) (z 0)) t := by
        intro t ht
        have hzt := hz.hasDerivAt ht
        have hcomp := hasDerivAt_lie f e (z := z) (t := t) fun i => (hasDerivAt_pi.mp hzt) i
        exact hcomp.fun_sub (hasDerivAt_taylorVal f t p e (z 0))
      have hcT : Continuous fun s => taylorVal f s (p + 1) e (z 0) :=
        continuous_iff_continuousAt.mpr fun s => (hasDerivAt_taylorVal f s p e (z 0)).continuousAt
      have hc : ContinuousOn (fun s => e.denote (z s) - taylorVal f s (p + 1) e (z 0))
          (Icc 0 h) :=
        (e.continuous_denote.comp_continuousOn hz.continuousOn).sub hcT.continuousOn
      have h0 : e.denote (z 0) - taylorVal f 0 (p + 1) e (z 0) = 0 := by
        rw [taylorVal_succ]
        simp
      exact abs_le_of_deriv_bound hc hd h0 fun t ht =>
        ih (lie f e) (by simpa [lieN] using hK) t (Ioo_subset_Icc_self ht)

theorem lieN_succ' (f : Fin n → MExpr n) : ∀ (k : ℕ) (e : MExpr n),
    lieN f (k + 1) e = lie f (lieN f k e)
  | 0, _ => rfl
  | k + 1, e => by
      show lieN f (k + 1) (lie f e) = lie f (lieN f k (lie f e))
      exact lieN_succ' f k (lie f e)

open MExpr in
/-- Runs `p` more Taylor orders from order `k`: `cur` holds the `k`-th Lie derivative and `acc` the
Taylor sum so far. Returns the Taylor polynomial and the next Lie derivative, for the remainder.
Each Lie derivative is computed once. -/
def taylorT (fT : Fin n → Terms n) (h : ℚ) : ℕ → ℕ → Terms n → Terms n → Terms n × Terms n
  | 0, _, cur, acc => (acc, cur)
  | p + 1, k, cur, acc =>
      taylorT fT h p (k + 1) (lieT fT cur) (addTerms acc (scaleTerms (h ^ k / (k ! : ℚ), []) cur))

/-- The order-`p` Taylor polynomial of `e` at step `h`, and its `p`-th Lie derivative. -/
def taylorPR (f : Fin n → MExpr n) (h : ℚ) (p : ℕ) (e : MExpr n) : MExpr.Terms n × MExpr.Terms n :=
  taylorT (fun i => (f i).toTerms) h p 0 e.toTerms []

/-- The Taylor polynomial at a fixed rational step, as an expression in the initial state. -/
def taylorP (f : Fin n → MExpr n) (h : ℚ) (p : ℕ) (e : MExpr n) : MExpr n :=
  MExpr.ofTerms (taylorPR f h p e).1

/-- The `p`-th Lie derivative, which bounds the Taylor remainder. -/
def taylorR (f : Fin n → MExpr n) (h : ℚ) (p : ℕ) (e : MExpr n) : MExpr n :=
  MExpr.ofTerms (taylorPR f h p e).2

open MExpr in
theorem taylorT_val (f : Fin n → MExpr n) (h : ℚ) (e : MExpr n) :
    ∀ (p k : ℕ) (cur acc : Terms n), (∀ y, termsVal cur y = (lieN f k e).denote y) →
      (∀ y, termsVal acc y = taylorVal f h k e y) → ∀ x,
        termsVal (taylorT (fun i => (f i).toTerms) h p k cur acc).1 x = taylorVal f h (k + p) e x ∧
        termsVal (taylorT (fun i => (f i).toTerms) h p k cur acc).2 x = (lieN f (k + p) e).denote x
  | 0, k, cur, acc, hc, ha, x => by simp [taylorT, hc, ha]
  | p + 1, k, cur, acc, hc, ha, x => by
      have hc' : ∀ y, termsVal (lieT (fun i => (f i).toTerms) cur) y =
          (lieN f (k + 1) e).denote y := by
        intro y
        rw [lieN_succ', denote_lie_eq]
        exact lieT_congr _ (fun y => by rw [hc, termsVal_toTerms]) y
      have ha' : ∀ y, termsVal (addTerms acc (scaleTerms (h ^ k / (k ! : ℚ), []) cur)) y =
          taylorVal f h (k + 1) e y := by
        intro y
        rw [termsVal_addTerms, termsVal_scaleTerms, ha, hc]
        simp only [taylorVal, Finset.sum_range_succ, monoVal, List.map_nil, List.prod_nil]
        push_cast
        ring
      have := taylorT_val f h e p (k + 1) _ _ hc' ha' x
      rw [show k + 1 + p = k + (p + 1) by omega] at this
      exact this

theorem denote_taylorP (f : Fin n → MExpr n) (h : ℚ) (p : ℕ) (e : MExpr n) (x : Fin n → ℝ) :
    (taylorP f h p e).denote x = taylorVal f h p e x := by
  have := (taylorT_val f h e p 0 e.toTerms [] (fun y => by simp [MExpr.termsVal_toTerms, lieN])
    (fun y => by simp [MExpr.termsVal, taylorVal]) x).1
  rw [taylorP, taylorPR, MExpr.denote_ofTerms]
  simpa using this

theorem denote_taylorR (f : Fin n → MExpr n) (h : ℚ) (p : ℕ) (e : MExpr n) (x : Fin n → ℝ) :
    (taylorR f h p e).denote x = (lieN f p e).denote x := by
  have := (taylorT_val f h e p 0 e.toTerms [] (fun y => by simp [MExpr.termsVal_toTerms, lieN])
    (fun y => by simp [MExpr.termsVal, taylorVal]) x).2
  rw [taylorR, taylorPR, MExpr.denote_ofTerms]
  simpa using this

/-! ### The integrator -/

/-- A state: one ball per coordinate. -/
abbrev St := List Ball

/-- Centers of a state. -/
def cOf (S : St) (i : Fin n) : ℚ := (S.getD i (0, 0)).1

/-- Radii of a state. -/
def rOf (S : St) (i : Fin n) : ℚ := (S.getD i (0, 0)).2

/-- An upper bound on every component of `f` on a cell. -/
def maxAbs (f : Fin n → MExpr n) (c r : Fin n → ℚ) : ℚ :=
  (List.finRange n).foldr (fun i acc => max ((f i).range c r).absUB acc) 0

theorem le_maxAbs (f : Fin n → MExpr n) (c r : Fin n → ℚ) (i : Fin n) :
    ((f i).range c r).absUB ≤ maxAbs f c r := by
  have key : ∀ l : List (Fin n), i ∈ l → ((f i).range c r).absUB ≤
      l.foldr (fun i acc => max ((f i).range c r).absUB acc) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
        intro hi
        rcases List.mem_cons.mp hi with rfl | hl
        · exact le_max_left _ _
        · exact (ih hl).trans (le_max_right _ _)
  exact key _ (List.mem_finRange i)

/-- Doubling search for an a priori widening, returning `(a, maxAbs f c (r + a))`. -/
def findAM (f : Fin n → MExpr n) (h : ℚ) (c r : Fin n → ℚ) : ℕ → ℚ → ℚ × ℚ
  | 0, a => (a, maxAbs f c (fun i => r i + a))
  | k + 1, a =>
      let M := maxAbs f c (fun i => r i + a)
      if h * M ≤ a then (a, M) else findAM f h c r k (2 * a)

theorem findAM_snd (f : Fin n → MExpr n) (h : ℚ) (c r : Fin n → ℚ) (k : ℕ) (a : ℚ) :
    (findAM f h c r k a).2 = maxAbs f c (fun i => r i + (findAM f h c r k a).1) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
      unfold findAM
      dsimp only
      split_ifs
      · rfl
      · exact ih (2 * a)

/-- Doubling search for an a priori widening. The result is validated by `step`. -/
def findA (f : Fin n → MExpr n) (h : ℚ) (c r : Fin n → ℚ) (k : ℕ) (a : ℚ) : ℚ :=
  (findAM f h c r k a).1

/-- Rounds a ball to dyadic precision, widening it to keep every member. -/
def roundBall (prec : ℕ) (b : Ball) : Ball :=
  let s : ℚ := 2 ^ prec
  let m : ℚ := (⌊b.1 * s⌋ : ℚ) / s
  (m, (⌈(b.2 + |b.1 - m|) * s⌉ : ℚ) / s)

theorem mem_roundBall (prec : ℕ) {b : Ball} {v : ℝ} (h : b.Mem v) :
    (roundBall prec b).Mem v := by
  have hs : (0 : ℚ) < 2 ^ prec := by positivity
  set m : ℚ := (⌊b.1 * 2 ^ prec⌋ : ℚ) / 2 ^ prec with hm
  have hup : b.2 + |b.1 - m| ≤ (⌈(b.2 + |b.1 - m|) * 2 ^ prec⌉ : ℚ) / 2 ^ prec := by
    rw [le_div_iff₀ hs]
    exact Int.le_ceil _
  have hup' : ((b.2 : ℝ) + |(b.1 : ℝ) - m|) ≤
      (((⌈(b.2 + |b.1 - m|) * 2 ^ prec⌉ : ℚ) / 2 ^ prec : ℚ) : ℝ) := by
    exact_mod_cast hup
  simp only [roundBall, Ball.Mem] at h ⊢
  rw [← hm]
  have e : v - (m : ℝ) = (v - b.1) + ((b.1 : ℝ) - m) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

/-- Checks that a cell lies in `[lo, hi]`. -/
def inBounds (lo hi c r : Fin n → ℚ) : Bool :=
  (List.finRange n).all fun i => decide (lo i ≤ c i - r i) && decide (c i + r i ≤ hi i)

/-- Coordinates between two rational bounds. -/
def Within (lo hi : Fin n → ℚ) (x : Fin n → ℝ) : Prop := ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ)

theorem within_of_inBounds {lo hi c r : Fin n → ℚ} (h : inBounds lo hi c r = true)
    {x : Fin n → ℝ} (hx : InBox c r x) : Within lo hi x := by
  intro i
  have hi' := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'
  have h₁ : (lo i : ℝ) ≤ (c i : ℝ) - r i := by exact_mod_cast hi'.1
  have h₂ : (c i : ℝ) + r i ≤ hi i := by exact_mod_cast hi'.2
  have hb := abs_le.mp (hx i)
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- A fixed-step Taylor scheme. Its polynomials are computed once. -/
structure Scheme (n : ℕ) where
  f : Fin n → MExpr n
  h : ℚ
  order : ℕ
  prec : ℕ
  fuel : ℕ
  P : Fin n → MExpr n
  R : Fin n → MExpr n

/-- The order-`p` Taylor scheme for `f`. -/
def Scheme.ofField (f : Fin n → MExpr n) (h : ℚ) (p prec fuel : ℕ) : Scheme n where
  f := f
  h := h
  order := p
  prec := prec
  fuel := fuel
  P := fun i => taylorP f h p (.var i)
  R := fun i => taylorR f h p (.var i)

/-- One validated step. -/
def step (σ : Scheme n) (lo hi : Fin n → ℚ) (S : St) : Option St :=
  let c : Fin n → ℚ := cOf S
  let r : Fin n → ℚ := rOf S
  let am := findAM σ.f σ.h c r σ.fuel (σ.h * maxAbs σ.f c r)
  let a := am.1
  let M := am.2
  let r' : Fin n → ℚ := fun i => r i + a
  if 0 ≤ a ∧ 0 ≤ M ∧ σ.h * M ≤ a ∧ inBounds lo hi c r' = true then
    some (List.ofFn fun i : Fin n =>
      let b := (σ.P i).center c r
      roundBall σ.prec
        (b.1, b.2 + σ.h ^ σ.order / (σ.order ! : ℚ) * ((σ.R i).range c r').absUB))
  else none

theorem getD_ofFn (g : Fin n → Ball) (i : Fin n) :
    (List.ofFn g).getD i (0, 0) = g i := by
  simp [List.getD_eq_getElem?_getD]

theorem ite_some {α : Type*} {P : Prop} [Decidable P] {x y : α}
    (h : (if P then some x else none) = some y) : P ∧ x = y := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at h
    exact ⟨hP, Option.some.inj h⟩
  · simp [hP] at h

theorem step_sound {f : Fin n → MExpr n} {h : ℚ} {p prec fuel : ℕ} {lo hi : Fin n → ℚ}
    {S S' : St} (hh : 0 ≤ h) (hs : step (Scheme.ofField f h p prec fuel) lo hi S = some S')
    {x₀ : Fin n → ℝ} (hx₀ : InBox (cOf S) (rOf S) x₀) :
    ∃ z : ℝ → Fin n → ℝ, z 0 = x₀ ∧ IsSolOn (field f) z 0 h ∧
      (∀ t ∈ Icc (0 : ℝ) h, Within lo hi (z t)) ∧ InBox (cOf S') (rOf S') (z h) := by
  simp only [step, Scheme.ofField, findAM_snd] at hs
  obtain ⟨⟨ha, hM, hMh, hin⟩, hS⟩ := ite_some hs
  set c : Fin n → ℚ := cOf S
  set r : Fin n → ℚ := rOf S
  set a := (findAM f h c r fuel (h * maxAbs f c r)).1
  have hbound : ∀ x, InBox c (fun i => r i + a) x → ∀ i,
      |(f i).denote x| ≤ ((maxAbs f c fun i => r i + a : ℚ) : ℝ) := by
    intro x hx i
    have h₁ := Ball.abs_le_absUB ((f i).range_sound hx)
    have h₂ : ((((f i).range c fun i => r i + a).absUB : ℚ) : ℝ) ≤
        ((maxAbs f c fun i => r i + a : ℚ) : ℝ) := by
      exact_mod_cast le_maxAbs f c _ i
    exact h₁.trans h₂
  obtain ⟨z, hz0, hz, hzY⟩ := exists_local f ha hM hh hMh hbound hx₀
  refine ⟨z, hz0, hz, fun t ht => within_of_inBounds hin (hzY t ht), ?_⟩
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have hmem : (h : ℝ) ∈ Icc (0 : ℝ) h := ⟨hh', le_rfl⟩
  intro i
  have ht := taylor_bound hz hzY p (.var i)
    ((((taylorR f h p (.var i)).range c fun i => r i + a).absUB : ℚ) : ℝ)
    (fun x hx => by
      rw [← denote_taylorR f h]
      exact Ball.abs_le_absUB ((taylorR f h p (.var i)).range_sound hx)) h hmem
  have hP := (taylorP f h p (.var i)).center_sound hx₀
  rw [Ball.Mem, denote_taylorP] at hP
  rw [hz0] at ht
  have hmemb : Ball.Mem
      (((taylorP f h p (.var i)).center c r).1,
        ((taylorP f h p (.var i)).center c r).2 +
          h ^ p / (p ! : ℚ) * ((taylorR f h p (.var i)).range c fun i => r i + a).absUB)
      (z h i) := by
    simp only [Ball.Mem]
    push_cast
    have e : z h i - (((taylorP f h p (.var i)).center c r).1 : ℝ) =
        (z h i - taylorVal f h p (.var i) x₀) +
          (taylorVal f h p (.var i) x₀ -
            (((taylorP f h p (.var i)).center c r).1 : ℝ)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have ht' : |z h i - taylorVal f h p (.var i) x₀| ≤
        (h : ℝ) ^ p / (p ! : ℝ) *
          ((((taylorR f h p (.var i)).range c fun i => r i + a).absUB : ℚ) : ℝ) := by
      have := ht
      simp only [MExpr.denote] at this
      calc _ ≤ _ := this
        _ = _ := by ring
    linarith
  have hr := mem_roundBall prec hmemb
  have : (S'.getD i (0, 0)) = roundBall prec
      (((taylorP f h p (.var i)).center c r).1,
        ((taylorP f h p (.var i)).center c r).2 +
          h ^ p / (p ! : ℚ) * ((taylorR f h p (.var i)).range c fun i => r i + a).absUB) := by
    rw [← hS]
    exact getD_ofFn _ i
  change Ball.Mem (S'.getD i (0, 0)) (z h i)
  rw [this]
  exact hr

/-- Runs `N + 1` validated steps. -/
def run (σ : Scheme n) (lo hi : Fin n → ℚ) : ℕ → St → Option St
  | 0, S => step σ lo hi S
  | N + 1, S =>
      match step σ lo hi S with
      | some S₁ => run σ lo hi N S₁
      | none => none

theorem run_sound {f : Fin n → MExpr n} {h : ℚ} {p prec fuel : ℕ} {lo hi : Fin n → ℚ}
    (hh : 0 ≤ h) (N : ℕ) {S S' : St}
    (hr : run (Scheme.ofField f h p prec fuel) lo hi N S = some S')
    {x₀ : Fin n → ℝ} (hx₀ : InBox (cOf S) (rOf S) x₀) :
    ∃ y : ℝ → Fin n → ℝ, y 0 = x₀ ∧ IsSolOn (field f) y 0 (((N + 1 : ℕ) : ℝ) * h) ∧
      (∀ t ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h), Within lo hi (y t)) ∧
      InBox (cOf S') (rOf S') (y (((N + 1 : ℕ) : ℝ) * h)) := by
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  induction N generalizing S x₀ with
  | zero =>
      simpa using step_sound hh hr hx₀
  | succ N ih =>
      rw [run] at hr
      cases hst : step (Scheme.ofField f h p prec fuel) lo hi S with
      | none => simp [hst] at hr
      | some S₁ =>
          simp only [hst] at hr
          obtain ⟨z, hz0, hz, hzB, hzE⟩ := step_sound hh hst hx₀
          obtain ⟨y, hy0, hy, hyB, hyE⟩ := ih hr hzE
          set T : ℝ := ((N + 1 : ℕ) : ℝ) * h with hT
          have hT0 : 0 ≤ T := by positivity
          have eT : ((N + 1 + 1 : ℕ) : ℝ) * h = (h : ℝ) + T := by
            rw [hT]
            push_cast
            ring
          rw [eT]
          have hw := hy.shift (h : ℝ)
          have hglue := IsSolOn.glue (a := 0) (m := (h : ℝ)) (b := (h : ℝ) + T) hh'
            (by linarith) hz hw (by simp [hy0])
          refine ⟨_, by simp [hh', hz0], hglue, ?_, ?_⟩
          · intro t ht
            by_cases htm : t ≤ (h : ℝ)
            · simpa [htm] using hzB t ⟨ht.1, htm⟩
            · have hgt := not_le.mp htm
              simpa [htm] using hyB (t - h) ⟨by linarith, by linarith [ht.2]⟩
          · by_cases hT' : T = 0
            · have hval : (h : ℝ) + T ≤ h := by linarith
              simpa [hval, hT'] using (by simpa [hT'] using hyE :
                InBox (cOf S') (rOf S') (y 0)) |> fun hb => by
                  simpa [hy0, hT'] using hb
            · have hTpos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hT')
              have hnot : ¬ (h : ℝ) + T ≤ h := by linarith
              simpa [hnot] using hyE

/-- Full check: `N + 1` steps from `S`, staying in `[lo, hi]` and ending in `[tlo, thi]`. -/
def odeCheck (f : Fin n → MExpr n) (h : ℚ) (p prec fuel N : ℕ) (S : St)
    (lo hi tlo thi : Fin n → ℚ) : Bool :=
  decide (0 ≤ h) &&
    match run (Scheme.ofField f h p prec fuel) lo hi N S with
    | some S' => inBounds tlo thi (cOf S') (rOf S')
    | none => false

/-- A passing check proves existence, a tube bound, and an endpoint enclosure. -/
theorem ode_certified {f : Fin n → MExpr n} {h : ℚ} {p prec fuel N : ℕ} {S : St}
    {lo hi tlo thi : Fin n → ℚ} (hc : odeCheck f h p prec fuel N S lo hi tlo thi = true)
    {x₀ : Fin n → ℝ} (hx₀ : InBox (cOf S) (rOf S) x₀) :
    ∃ y : ℝ → Fin n → ℝ, y 0 = x₀ ∧ IsSolOn (field f) y 0 (((N + 1 : ℕ) : ℝ) * h) ∧
      (∀ t ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h), Within lo hi (y t)) ∧
      Within tlo thi (y (((N + 1 : ℕ) : ℝ) * h)) := by
  simp only [odeCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hh, hm⟩ := hc
  cases hr : run (Scheme.ofField f h p prec fuel) lo hi N S with
  | none => simp [hr] at hm
  | some S' =>
      simp only [hr] at hm
      obtain ⟨y, hy0, hy, hyB, hyE⟩ := run_sound hh N hr hx₀
      exact ⟨y, hy0, hy, hyB, within_of_inBounds hm hyE⟩

/-! ### Checkpointed reachability

The kernel's cost per step grows along a long run. `Reach` lets a trajectory be split into short
segments, each checked by its own `decide`, that compose by `Reach.trans`. -/

/-- Every start in `A` has a solution on `[0, T]` that stays in `[lo, hi]` and ends in `B`. -/
def Reach (f : Fin n → MExpr n) (T : ℝ) (lo hi : Fin n → ℚ)
    (A B : (Fin n → ℝ) → Prop) : Prop :=
  ∀ x₀, A x₀ → ∃ y : ℝ → Fin n → ℝ, y 0 = x₀ ∧ IsSolOn (field f) y 0 T ∧
    (∀ t ∈ Icc (0 : ℝ) T, Within lo hi (y t)) ∧ B (y T)

/-- Membership in a state's box. -/
def InSt (S : St) (x : Fin n → ℝ) : Prop := InBox (cOf S) (rOf S) x

/-- Reachability composes. -/
theorem Reach.trans {f : Fin n → MExpr n} {T₁ T₂ : ℝ} {lo hi : Fin n → ℚ}
    {A B C : (Fin n → ℝ) → Prop} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (h₁ : Reach f T₁ lo hi A B) (h₂ : Reach f T₂ lo hi B C) :
    Reach f (T₁ + T₂) lo hi A C := by
  intro x₀ hx₀
  obtain ⟨z, hz0, hz, hzB, hzE⟩ := h₁ x₀ hx₀
  obtain ⟨y, hy0, hy, hyB, hyE⟩ := h₂ _ hzE
  have hglue := IsSolOn.glue (a := 0) (m := T₁) (b := T₁ + T₂) hT₁ (by linarith) hz
    (hy.shift T₁) (by simp [hy0])
  refine ⟨_, by simp [hT₁, hz0], hglue, ?_, ?_⟩
  · intro t ht
    by_cases htm : t ≤ T₁
    · simpa [htm] using hzB t ⟨ht.1, htm⟩
    · have hgt := not_le.mp htm
      simpa [htm] using hyB (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  · rcases eq_or_lt_of_le hT₂ with h0 | hpos
    · subst h0
      simpa [hy0] using (by simpa using hyE : C (y 0))
    · have hnot : ¬ T₁ + T₂ ≤ T₁ := by linarith
      simpa [hnot] using hyE

/-- Checks that the box of `A` lies inside the box of `B`, coordinate by coordinate. -/
def stSubset (A B : St) : Bool :=
  (List.finRange n).all fun i =>
    decide (|cOf (n := n) A i - cOf B i| + rOf (n := n) A i ≤ rOf (n := n) B i)

theorem inSt_of_stSubset {A B : St} (h : stSubset (n := n) A B = true) {x : Fin n → ℝ}
    (hx : InSt A x) : InSt B x := by
  intro i
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hq : |cOf (n := n) A i - cOf B i| + rOf (n := n) A i ≤ rOf (n := n) B i := by
    simpa using hi
  have hq' : |(cOf (n := n) A i : ℝ) - cOf B i| + (rOf (n := n) A i : ℝ) ≤ rOf (n := n) B i := by
    exact_mod_cast hq
  have e : x i - (cOf (n := n) B i : ℝ) = (x i - cOf A i) + ((cOf (n := n) A i : ℝ) - cOf B i) := by
    ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith [hx i])

/-- Checks `N + 1` steps from checkpoint `S` to checkpoint `T`. -/
def segCheck (f : Fin n → MExpr n) (h : ℚ) (p prec fuel N : ℕ) (lo hi : Fin n → ℚ)
    (S T : St) : Bool :=
  decide (0 ≤ h) &&
    match run (Scheme.ofField f h p prec fuel) lo hi N S with
    | some S' => stSubset (n := n) S' T
    | none => false

theorem reach_of_segCheck {f : Fin n → MExpr n} {h : ℚ} {p prec fuel N : ℕ}
    {lo hi : Fin n → ℚ} {S T : St} (hc : segCheck f h p prec fuel N lo hi S T = true) :
    Reach f (((N + 1 : ℕ) : ℝ) * h) lo hi (InSt S) (InSt T) := by
  simp only [segCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hh, hm⟩ := hc
  intro x₀ hx₀
  cases hr : run (Scheme.ofField f h p prec fuel) lo hi N S with
  | none => simp [hr] at hm
  | some S' =>
      simp only [hr] at hm
      obtain ⟨y, hy0, hy, hyB, hyE⟩ := run_sound hh N hr hx₀
      exact ⟨y, hy0, hy, hyB, inSt_of_stSubset hm hyE⟩

/-! ### Example -/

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
