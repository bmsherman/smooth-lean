module

public import Smooth.Core.JetElementary

@[expose] public section

/-!
# Evaluation Config and `Carrier` Domain-Extension Helpers (`Smooth.Lang.CarrierExt`)

`EvalConfig`, `DomPoint` prefix projections, `Carrier.liftPrefix` / `collapseTail` / `varBox`
helpers, and `LocalContDiff` calculus lemmas.
-/

namespace Smooth.Lang

open Smooth
open FloatLib.Numerics.Interval
open scoped ContDiff

/-! ### 1. Evaluation Configuration -/

/-- Tunable precision and quadrature/optimization parameters for `Smooth.Lang.eval`. -/
structure EvalConfig where
  prec : Nat := 24
  quadDepth : Nat := 4
  quadOrder : Nat := 4
  optSteps : Nat := 32
  rootSteps : Nat := 32
  gaussOrder : Nat := 4
  gaussRadius : Nat := 6
  gaussDepth : Nat := 4
  poissonTerms : Nat := 32
  gammaRadius : Nat := 16
  gammaDepth : Nat := 4
  deriving DecidableEq, Repr

/-! ### 2. Domain Projections and `Carrier` Lifting Helpers -/

/-- Drop the outer `ext` differentiation axes from `DomPoint (ext ++ s)` to `DomPoint s`. -/
def DomPoint.dropPrefix : (ext s : Shape) → DomPoint (ext ++ s) → DomPoint s
  | [], _, y => y
  | _ :: ds, s, (_, y) => dropPrefix ds s y

theorem continuous_dropPrefix (ext s : Shape) : Continuous (DomPoint.dropPrefix ext s) := by
  induction ext with
  | nil => exact continuous_id
  | cons _ ds ih => exact ih.comp continuous_snd

private theorem domPoint_cons_cast {d : Nat} {s₁ s₂ : Shape} (hs : s₁ = s₂)
    (hc : d :: s₁ = d :: s₂) (t : ℝ) (y : DomPoint s₁) :
    (hc ▸ (t, y) : DomPoint (d :: s₂)) = (t, hs ▸ y) := by
  cases hs
  rfl

theorem domPoint_cast_cancel_r {s₁ s₂ : Shape} (h : s₁ = s₂) (x : DomPoint s₁) :
    h.symm ▸ (h ▸ x) = x := by
  cases h
  rfl

theorem domPoint_cast_cancel_l {s₁ s₂ : Shape} (h : s₁ = s₂) (x : DomPoint s₂) :
    h ▸ (h.symm ▸ x) = x := by
  cases h
  rfl

theorem dropPrefix_append_assoc (ext' ext s : Shape) (y : DomPoint (ext' ++ (ext ++ s))) :
    DomPoint.dropPrefix (ext' ++ ext) s ((List.append_assoc ext' ext s).symm ▸ y) =
      DomPoint.dropPrefix ext s (DomPoint.dropPrefix ext' (ext ++ s) y) := by
  induction ext' with
  | nil => rfl
  | cons d ds ih =>
      rcases y with ⟨t, y'⟩
      have hcast := domPoint_cons_cast (d := d) (List.append_assoc ds ext s).symm
        (List.append_assoc (d :: ds) ext s).symm t y'
      change DomPoint.dropPrefix (d :: (ds ++ ext)) s
          ((List.append_assoc (d :: ds) ext s).symm ▸ (t, y')) = _
      rw [hcast]
      exact ih y'

/-- Lift a `Carrier s` along prefix `ext` into `Carrier (ext ++ s)`, preserving `Carrier.lift`
    whenever `c` is smooth and safely propagating `smooth = false` otherwise. -/
def Carrier.liftPrefix (ext s : Shape) (c : Carrier s) : Carrier (ext ++ s) :=
  match ext with
  | [] => c
  | d :: ds =>
      let inner := liftPrefix ds s c
      if Carrier.isSmooth (ds ++ s) inner then
        Carrier.lift d inner
      else
        Jet.ofFn false fun k => if k.1 = 0 then inner else Carrier.zero (ds ++ s)

theorem continuousAt_of_soundAt_isSmooth {p : Nat} {s : Shape} {c : Carrier s}
    {x₀ : DomPoint s} {g : DomPoint s → ℝ}
    (hc : SoundAt p s c x₀ g) (hsm : Carrier.isSmooth s c = true) :
    ContinuousAt g x₀ := by
  cases s with
  | nil =>
      have hconst : g = fun _ => g x₀ := by
        funext y
        exact congrArg g (@Subsingleton.elim Unit _ y x₀)
      rw [hconst]
      exact continuousAt_const
  | cons _ _ =>
      exact (hc.2 hsm).1

theorem soundAt_liftPrefix {p : Nat} (ext s : Shape) {c : Carrier s}
    {x₀ : DomPoint (ext ++ s)} {g : DomPoint s → ℝ}
    (hc : SoundAt p s c (DomPoint.dropPrefix ext s x₀) g) :
    SoundAt p (ext ++ s) (Carrier.liftPrefix ext s c) x₀
      (fun x => g (DomPoint.dropPrefix ext s x)) := by
  induction ext with
  | nil => exact hc
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      have ihc := ih (x₀ := y₀) hc
      unfold Carrier.liftPrefix
      dsimp only
      by_cases hsm : Carrier.isSmooth (ds ++ s) (Carrier.liftPrefix ds s c) = true
      · simp only [hsm, ↓reduceIte]
        exact Carrier.soundAt_lift d (continuousAt_of_soundAt_isSmooth ihc hsm) ihc
      · have hsm' : Carrier.isSmooth (ds ++ s) (Carrier.liftPrefix ds s c) = false :=
          Bool.eq_false_iff.mpr hsm
        simp only [hsm', Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simpa [Jet.get_ofFn, DomPoint.dropPrefix] using ihc,
          fun h => by simp [Jet.smooth_ofFn] at h⟩

theorem isFullySmooth_iff {d : Nat} {ds : Shape} (j : Carrier (d :: ds)) :
    Carrier.isFullySmooth (d :: ds) j = true ↔
      j.smooth = true ∧ ∀ k : Fin (d + 1), Carrier.isFullySmooth ds (j.get k) = true :=
  Carrier.isFullySmooth_iff j

private theorem isFullySmooth_lift {d : Nat} {s : Shape} {c : Carrier s}
    (h : Carrier.isFullySmooth (d :: s) (Carrier.lift d c) = true) :
    Carrier.isFullySmooth s c = true := by
  have h0 := ((isFullySmooth_iff _).1 h).2 ⟨0, Nat.zero_lt_succ d⟩
  simpa [Carrier.lift, Jet.get_ofFn] using h0

theorem isFullySmooth_liftPrefix (ext s : Shape) (c : Carrier s)
    (h : Carrier.isFullySmooth (ext ++ s) (Carrier.liftPrefix ext s c) = true) :
    Carrier.isFullySmooth s c = true := by
  induction ext with
  | nil => exact h
  | cons d ds ih =>
      unfold Carrier.liftPrefix at h
      dsimp only at h
      by_cases hsm : Carrier.isSmooth (ds ++ s) (Carrier.liftPrefix ds s c) = true
      · simp only [hsm, ↓reduceIte] at h
        exact ih (isFullySmooth_lift h)
      · have hsm' : Carrier.isSmooth (ds ++ s) (Carrier.liftPrefix ds s c) = false :=
          Bool.eq_false_iff.mpr hsm
        simp only [hsm', Bool.false_eq_true, ↓reduceIte] at h
        have hs0 := Carrier.isSmooth_of_isFullySmooth h
        simp [Carrier.isSmooth, Jet.smooth_ofFn] at hs0

theorem isFullySmooth_neg {s : Shape} {a : Carrier s}
    (h : Carrier.isFullySmooth s (Carrier.neg s a) = true) :
    Carrier.isFullySmooth s a = true := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
      obtain ⟨hsm, hsub⟩ := (isFullySmooth_iff _).1 h
      simp only [Carrier.neg, Jet.smooth_ofFn, Jet.get_ofFn] at hsm hsub
      exact (isFullySmooth_iff _).2 ⟨hsm, fun k => ih (hsub k)⟩

theorem isFullySmooth_sub {s : Shape} {a b : Carrier s}
    (h : Carrier.isFullySmooth s (Carrier.sub s a b) = true) :
    Carrier.isFullySmooth s a = true ∧ Carrier.isFullySmooth s b = true := by
  induction s with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
      obtain ⟨hsm, hsub⟩ := (isFullySmooth_iff _).1 h
      simp only [Carrier.sub, Jet.smooth_ofFn, Bool.and_eq_true, Jet.get_ofFn] at hsm hsub
      exact ⟨(isFullySmooth_iff _).2 ⟨hsm.1, fun k => (ih (hsub k)).1⟩,
             (isFullySmooth_iff _).2 ⟨hsm.2, fun k => (ih (hsub k)).2⟩⟩

theorem isFullySmooth_max_cases {d : Nat} {ds : Shape} {a b : Carrier (d :: ds)}
    (h : Carrier.isFullySmooth (d :: ds) (Carrier.max (d :: ds) a b) = true) :
    (a.smooth = true ∧ b.smooth = true ∧
      (Carrier.valInterval (d :: ds) b).hi.blt (Carrier.valInterval (d :: ds) a).lo = true ∧
      Carrier.isFullySmooth (d :: ds) a = true) ∨
    (a.smooth = true ∧ b.smooth = true ∧
      (Carrier.valInterval (d :: ds) a).hi.blt (Carrier.valInterval (d :: ds) b).lo = true ∧
      Carrier.isFullySmooth (d :: ds) b = true) := by
  unfold Carrier.max at h
  dsimp only at h
  by_cases hsm : (a.smooth && b.smooth) = true
  · simp only [hsm, ↓reduceIte] at h
    have ⟨hsa, hsb⟩ : a.smooth = true ∧ b.smooth = true := by simpa [Bool.and_eq_true] using hsm
    by_cases h1 : (Carrier.valInterval (d :: ds) b).hi.blt (Carrier.valInterval (d :: ds) a).lo = true
    · simp only [h1, ↓reduceIte] at h
      exact Or.inl ⟨hsa, hsb, h1, h⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (Carrier.valInterval (d :: ds) a).hi.blt (Carrier.valInterval (d :: ds) b).lo = true
      · simp only [h2, ↓reduceIte] at h
        exact Or.inr ⟨hsa, hsb, h2, h⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        have hsm0 := Carrier.isSmooth_of_isFullySmooth h
        simp [Carrier.isSmooth, Jet.smooth_ofFn] at hsm0
  · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at h
    have hsm0 := Carrier.isSmooth_of_isFullySmooth h
    simp [Carrier.isSmooth, Jet.smooth_ofFn] at hsm0

theorem isFullySmooth_min_cases {d : Nat} {ds : Shape} {a b : Carrier (d :: ds)}
    (h : Carrier.isFullySmooth (d :: ds) (Carrier.min (d :: ds) a b) = true) :
    (a.smooth = true ∧ b.smooth = true ∧
      (Carrier.valInterval (d :: ds) a).hi.blt (Carrier.valInterval (d :: ds) b).lo = true ∧
      Carrier.isFullySmooth (d :: ds) a = true) ∨
    (a.smooth = true ∧ b.smooth = true ∧
      (Carrier.valInterval (d :: ds) b).hi.blt (Carrier.valInterval (d :: ds) a).lo = true ∧
      Carrier.isFullySmooth (d :: ds) b = true) := by
  unfold Carrier.min at h
  dsimp only at h
  by_cases hsm : (a.smooth && b.smooth) = true
  · simp only [hsm, ↓reduceIte] at h
    have ⟨hsa, hsb⟩ : a.smooth = true ∧ b.smooth = true := by simpa [Bool.and_eq_true] using hsm
    by_cases h1 : (Carrier.valInterval (d :: ds) a).hi.blt (Carrier.valInterval (d :: ds) b).lo = true
    · simp only [h1, ↓reduceIte] at h
      exact Or.inl ⟨hsa, hsb, h1, h⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (Carrier.valInterval (d :: ds) b).hi.blt (Carrier.valInterval (d :: ds) a).lo = true
      · simp only [h2, ↓reduceIte] at h
        exact Or.inr ⟨hsa, hsb, h2, h⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        have hsm0 := Carrier.isSmooth_of_isFullySmooth h
        simp [Carrier.isSmooth, Jet.smooth_ofFn] at hsm0
  · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at h
    have hsm0 := Carrier.isSmooth_of_isFullySmooth h
    simp [Carrier.isSmooth, Jet.smooth_ofFn] at hsm0

theorem isFullySmooth_abs_cases {d : Nat} {ds : Shape} {a : Carrier (d :: ds)}
    (h : Carrier.isFullySmooth (d :: ds) (Carrier.abs (d :: ds) a) = true) :
    ((Carrier.valInterval (d :: ds) a).isPos = true ∨
     (Carrier.valInterval (d :: ds) a).isNeg = true) ∧
      Carrier.isFullySmooth (d :: ds) a = true := by
  unfold Carrier.abs at h
  dsimp only at h
  by_cases h1 : (a.smooth && (Carrier.valInterval (d :: ds) a).isPos) = true
  · simp only [h1, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at h1
    exact ⟨Or.inl h1.2, h⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (a.smooth && (Carrier.valInterval (d :: ds) a).isNeg) = true
    · simp only [h2, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at h2
      exact ⟨Or.inr h2.2, isFullySmooth_neg h⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      have hsm := Carrier.isSmooth_of_isFullySmooth h
      simp [Carrier.isSmooth, Jet.smooth_ofFn] at hsm

private theorem contDiff_dropPrefix (ext s : Shape) :
    ContDiff ℝ ∞ (DomPoint.dropPrefix ext s) := by
  induction ext with
  | nil => exact contDiff_id
  | cons _ _ ih => exact ih.comp contDiff_snd

/-- Local `C^∞` smoothness of `f : DomPoint s → ℝ` on a neighborhood of `x₀`. -/
def LocalContDiff (s : Shape) (x₀ : DomPoint s) (f : DomPoint s → ℝ) : Prop :=
  ∃ U : Set (DomPoint s), U ∈ nhds x₀ ∧ ContDiffOn ℝ ∞ f U

theorem localContDiff_of_nil {x₀ : DomPoint []} (f : DomPoint [] → ℝ) :
    LocalContDiff [] x₀ f := by
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  have hconst : f = fun _ => f () := by funext ⟨⟩; rfl
  rw [hconst]
  exact contDiffOn_const

theorem localContDiff_const {s : Shape} {x₀ : DomPoint s} (c : ℝ) :
    LocalContDiff s x₀ (fun _ => c) :=
  ⟨Set.univ, Filter.univ_mem, contDiffOn_const⟩

theorem localContDiff_open {s : Shape} {x₀ : DomPoint s} {f : DomPoint s → ℝ}
    (h : LocalContDiff s x₀ f) :
    ∃ U : Set (DomPoint s), IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ ∞ f U := by
  rcases h with ⟨U, hU, hcd⟩
  obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  exact ⟨V, hVopen, hxV, hcd.mono hVsub⟩

theorem localContDiff_of_open {s : Shape} {x₀ : DomPoint s} {f : DomPoint s → ℝ}
    {U : Set (DomPoint s)} (hopen : IsOpen U) (hx : x₀ ∈ U)
    (hcd : ContDiffOn ℝ ∞ f U) :
    LocalContDiff s x₀ f :=
  ⟨U, hopen.mem_nhds hx, hcd⟩

theorem localContDiff_congr {s : Shape} {x₀ : DomPoint s} {f g : DomPoint s → ℝ}
    (hfg : f =ᶠ[nhds x₀] g)
    (hg : LocalContDiff s x₀ g) : LocalContDiff s x₀ f := by
  obtain ⟨U₁, hU₁open, hxU₁, hcd₁⟩ := localContDiff_open hg
  obtain ⟨U₂, hU₂sub, hU₂open, hxU₂⟩ := mem_nhds_iff.mp hfg
  refine localContDiff_of_open (hU₁open.inter hU₂open) ⟨hxU₁, hxU₂⟩ ?_
  exact (hcd₁.mono Set.inter_subset_left).congr fun y hy => hU₂sub hy.2

theorem localContDiff_dropPrefix (ext s : Shape) {x₀ : DomPoint (ext ++ s)}
    {f : DomPoint s → ℝ} (h : LocalContDiff s (DomPoint.dropPrefix ext s x₀) f) :
    LocalContDiff (ext ++ s) x₀ (fun y => f (DomPoint.dropPrefix ext s y)) := by
  obtain ⟨U, hUopen, hxU, hcd⟩ := localContDiff_open h
  have hpre : IsOpen (DomPoint.dropPrefix ext s ⁻¹' U) :=
    hUopen.preimage (contDiff_dropPrefix ext s).continuous
  refine localContDiff_of_open hpre hxU ?_
  exact hcd.comp (contDiff_dropPrefix ext s).contDiffOn (fun _ hy => hy)

private theorem deriv_comp_const_add_eq (c t : ℝ) (h : ℝ → ℝ) :
    deriv (fun τ => h (c + τ)) t = deriv h (c + t) := by
  simpa [add_comm] using deriv_comp_add_const h c t

theorem iteratedDeriv_comp_const_add_eq (n : Nat) (c t : ℝ) (h : ℝ → ℝ) :
    iteratedDeriv n (fun τ => h (c + τ)) t = iteratedDeriv n h (c + t) := by
  induction n generalizing t h with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have heq : deriv (fun τ => h (c + τ)) = fun τ => deriv h (c + τ) := by
        funext τ
        exact deriv_comp_const_add_eq c τ h
      rw [heq]
      exact ih t (deriv h)

theorem localContDiff_iteratedDeriv_comp_add {n d : Nat} {ds : Shape}
    {x₀ : DomPoint (d :: ds)} {g : DomPoint (d :: ds) → ℝ → ℝ} {f : DomPoint (d :: ds) → ℝ}
    (h : LocalContDiff (n :: d :: ds) (0, x₀) (fun q => g q.2 (f q.2 + q.1))) :
    LocalContDiff (d :: ds) x₀ (fun y => iteratedDeriv n (g y) (f y)) := by
  obtain ⟨V, hVopen, h0x, hcdV⟩ := localContDiff_open h
  have hVmem : V ∈ nhds (0 : ℝ) ×ˢ nhds x₀ := by
    rw [← nhds_prod_eq]
    exact hVopen.mem_nhds h0x
  obtain ⟨U_t', hUt', U_y', hUy', hsub'⟩ := Filter.mem_prod_iff.mp hVmem
  obtain ⟨U_t, hUt_sub, hUt_open, h0⟩ := _root_.mem_nhds_iff.mp hUt'
  obtain ⟨U_y, hUy_sub, hUy_open, hx₀⟩ := _root_.mem_nhds_iff.mp hUy'
  have hcd_prod : ContDiffOn ℝ ∞
      (Function.uncurry fun (y : DomPoint (d :: ds)) (t : ℝ) => g y (f y + t))
      (U_y ×ˢ U_t) := by
    refine hcdV.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn ?_
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    exact hsub' ⟨hUt_sub ht, hUy_sub hy⟩
  have hiter : ∀ k : Nat, ContDiffOn ℝ ∞
      (Function.uncurry fun (y : DomPoint (d :: ds)) (t : ℝ) =>
        iteratedDeriv k (fun σ => g y (f y + σ)) t) (U_y ×ˢ U_t) := by
    intro k
    induction k with
    | zero =>
        refine hcd_prod.congr fun q _ => ?_
        simp [iteratedDeriv_zero]
    | succ k ihk =>
        have hdf := ContDiffOn.fderiv_right (n := ∞)
          (f := fun (y : DomPoint (d :: ds)) (t : ℝ) =>
            iteratedDeriv k (fun σ => g y (f y + σ)) t) hUt_open ihk
        have happ := hdf.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        refine happ.congr fun q _ => ?_
        dsimp only [Function.uncurry]
        rw [iteratedDeriv_succ]
        rfl
  have hslice : ContDiffOn ℝ ∞
      (fun y : DomPoint (d :: ds) => iteratedDeriv n (fun σ => g y (f y + σ)) 0) U_y := by
    refine (hiter n).comp (contDiff_id.prodMk contDiff_const).contDiffOn ?_
    intro y hy
    exact ⟨hy, h0⟩
  refine localContDiff_of_open hUy_open hx₀ (hslice.congr fun y _ => ?_)
  exact ((iteratedDeriv_comp_const_add_eq n (f y) 0 (g y)).trans (by rw [add_zero])).symm

/-- Variable jet `x(y) + t` at `t = 0` preserving nonsmoothness when `isSmooth s x = false`. -/
def Carrier.varAt' (p d : Nat) (s : Shape) (x : Carrier s) : Carrier (d :: s) :=
  if Carrier.isSmooth s x then
    Carrier.varAt p d x
  else
    Jet.ofFn false fun k =>
      if k.1 = 0 then x
      else if k.1 = 1 then Carrier.one p s
      else Carrier.zero s

theorem soundAt_varAt' {p d : Nat} {s : Shape} {x : Carrier s}
    {y₀ : DomPoint s} {g : DomPoint s → ℝ}
    (hx : SoundAt p s x y₀ g) :
    SoundAt p (d :: s) (Carrier.varAt' p d s x) (0, y₀) (fun (t, y) => g y + t) := by
  unfold Carrier.varAt'
  by_cases hsm : Carrier.isSmooth s x = true
  · simp only [hsm, ↓reduceIte]
    exact Carrier.soundAt_varAt d (continuousAt_of_soundAt_isSmooth hx hsm) hx
  · have hsm' : Carrier.isSmooth s x = false := Bool.eq_false_iff.mpr hsm
    simp only [hsm', Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simpa [Jet.get_ofFn] using hx, fun h => by simp [Jet.smooth_ofFn] at h⟩

/-- Coarsen a `Carrier s` from precision `p + k` down to `p`. -/
def Carrier.coarsen (k : Nat) : (s : Shape) → Carrier s → Carrier s
  | [], I => SInterval.coarsen k I
  | _ :: ds, j => Jet.ofFn j.smooth fun i => coarsen k ds (j.get i)

theorem soundAt_coarsen {p k : Nat} {s : Shape} {c : Carrier s} {x₀ : DomPoint s}
    {g : DomPoint s → ℝ} (hc : SoundAt (p + k) s c x₀ g) :
    SoundAt p s (Carrier.coarsen k s c) x₀ g := by
  induction s with
  | nil => exact SInterval.mem_coarsen hc
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [Carrier.coarsen] using ih hc.1, fun hsm => ?_⟩
      have hsm' : c.smooth = true := by simpa [Carrier.coarsen] using hsm
      obtain ⟨hcont, hcd, hcoeff⟩ := hc.2 hsm'
      exact ⟨hcont, hcd, fun i => by simpa [Carrier.coarsen] using ih (hcoeff i)⟩

/-- Losslessly promote a `Carrier s` from precision `p` to `p + k`. -/
def Carrier.shiftLeft (k : Nat) : (s : Shape) → Carrier s → Carrier s
  | [], I => I.shiftLeft k
  | _ :: ds, j => Jet.ofFn j.smooth fun i => shiftLeft k ds (j.get i)

theorem soundAt_shiftLeft {p k : Nat} {s : Shape} {c : Carrier s} {x₀ : DomPoint s}
    {g : DomPoint s → ℝ} (hc : SoundAt p s c x₀ g) :
    SoundAt (p + k) s (Carrier.shiftLeft k s c) x₀ g := by
  induction s with
  | nil => exact SInterval.mem_shiftLeft hc
  | cons d ds ih =>
      rcases x₀ with ⟨t₀, y₀⟩
      refine ⟨by simpa [Carrier.shiftLeft] using ih hc.1, fun hsm => ?_⟩
      have hsm' : c.smooth = true := by simpa [Carrier.shiftLeft] using hsm
      obtain ⟨hcont, hcd, hcoeff⟩ := hc.2 hsm'
      exact ⟨hcont, hcd, fun i => by simpa [Carrier.shiftLeft] using ih (hcoeff i)⟩

/-- Collapse the parameter axes `s` of `Carrier (d :: s)` down to a 1D jet `Carrier [d]`. -/
def Carrier.collapseTail (d : Nat) : (s : Shape) → Carrier (d :: s) → Carrier [d]
  | [], j => j
  | d' :: ds', j => Jet.ofFn j.smooth fun k => Carrier.valInterval (d' :: ds') (j.get k)

private theorem carrier_collapseTail_get (d : Nat) (s : Shape) (j : Carrier (d :: s))
    (k : Fin (d + 1)) :
    Jet.get (Carrier.collapseTail d s j) k = Carrier.valInterval s (j.get k) := by
  cases s with
  | nil => rfl
  | cons d' ds' => exact Jet.get_ofFn j.smooth (fun k => Carrier.valInterval (d' :: ds') (j.get k)) k

private theorem carrier_collapseTail_smooth (d : Nat) (s : Shape) (j : Carrier (d :: s)) :
    (Carrier.collapseTail d s j).smooth = j.smooth := by
  cases s with
  | nil => rfl
  | cons d' ds' => exact Jet.smooth_ofFn j.smooth (fun k => Carrier.valInterval (d' :: ds') (j.get k))

theorem soundAt_collapseTail {p d : Nat} {s : Shape} {j : Carrier (d :: s)}
    {t₀ : ℝ} {y₀ : DomPoint s} {g : ℝ × DomPoint s → ℝ}
    (hj : SoundAt p (d :: s) j (t₀, y₀) g) :
    SoundAt p [d] (Carrier.collapseTail d s j) (t₀, ()) (fun q => g (q.1, y₀)) := by
  refine ⟨?_, fun hsm => ?_⟩
  · simpa [SoundAt, carrier_collapseTail_get] using Carrier.mem_valInterval hj.1
  · rw [carrier_collapseTail_smooth] at hsm
    obtain ⟨hcont, hcd, hcoeff⟩ := hj.2 hsm
    have harg : ContinuousAt (fun q : DomPoint [d] => (q.1, y₀)) (t₀, ()) :=
      continuousAt_fst.prodMk continuousAt_const
    have hcont1 : ContinuousAt (fun q : DomPoint [d] => g (q.1, y₀)) (t₀, ()) :=
      hcont.tendsto.comp harg.tendsto
    refine ⟨hcont1, Filter.Eventually.of_forall (fun _ => hcd.self_of_nhds), fun k => ?_⟩
    simpa [SoundAt, carrier_collapseTail_get] using Carrier.mem_valInterval (hcoeff k)

/-- Embed a 1D jet `Carrier [d]` into `Carrier (d :: s)` constantly across parameter axes `s`. -/
def Carrier.liftTail (d : Nat) (s : Shape) (x : Carrier [d]) : Carrier (d :: s) :=
  Jet.ofFn x.smooth fun k => Carrier.ofSInterval s (x.get k)

theorem soundAt_liftTail {p d : Nat} {s : Shape} {x : Carrier [d]}
    {t₀ : ℝ} {y₀ : DomPoint s} {g : DomPoint [d] → ℝ}
    (hx : SoundAt p [d] x (t₀, ()) g) :
    SoundAt p (d :: s) (Carrier.liftTail d s x) (t₀, y₀) (fun (t, _) => g (t, ())) := by
  refine ⟨?_, fun hsm => ?_⟩
  · simpa [Carrier.liftTail, Jet.get_ofFn] using Carrier.soundAt_ofSInterval hx.1 y₀
  · have hsm' : x.smooth = true := by simpa [Carrier.liftTail, Jet.smooth_ofFn] using hsm
    obtain ⟨hcont, hcd, hcoeff⟩ := hx.2 hsm'
    have harg : ContinuousAt (fun q : ℝ × DomPoint s => (q.1, ())) (t₀, y₀) :=
      continuousAt_fst.prodMk continuousAt_const
    have hcont1 : ContinuousAt (fun q : ℝ × DomPoint s => g (q.1, ())) (t₀, y₀) :=
      hcont.tendsto.comp harg.tendsto
    refine ⟨hcont1, Filter.Eventually.of_forall (fun _ => hcd.self_of_nhds), fun k => ?_⟩
    simpa [Carrier.liftTail, Jet.get_ofFn] using Carrier.soundAt_ofSInterval (hcoeff k) y₀

/-- Sound value-only lift of an `SInterval` unary operator to `Carrier s`. -/
def Carrier.liftUnaryInterval (f : SInterval → SInterval) (s : Shape) (a : Carrier s) : Carrier s :=
  Carrier.nonsmooth s (f (Carrier.valInterval s a))

theorem soundAt_liftUnaryInterval {p : Nat} {s : Shape} {fI : SInterval → SInterval}
    {f : ℝ → ℝ} (hf : ∀ {x : ℝ} {I : SInterval}, SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    {a : Carrier s} {x₀ : DomPoint s} {g : DomPoint s → ℝ}
    (ha : SoundAt p s a x₀ g) :
    SoundAt p s (Carrier.liftUnaryInterval fI s a) x₀ (fun x => f (g x)) :=
  Carrier.soundAt_nonsmooth (hf (Carrier.mem_valInterval ha))


end Smooth.Lang
