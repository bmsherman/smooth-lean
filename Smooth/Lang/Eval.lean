module

public import Smooth.Core.JetElementary
public import Smooth.Primitives.Integral
public import Smooth.Primitives.Optimize
public import Smooth.Primitives.Root
public import Smooth.Primitives.Probability
public import Smooth.Lang.Syntax
public import Smooth.Lang.Denote
public import Smooth.Cert.Basic

@[expose] public section

/-!
# Verified Presheaf Evaluator for `Smooth.Lang` (`Smooth.Lang.Eval`)

Defines the computable presheaf evaluator `eval` for all 43 constructors of `Smooth.Lang.Term`
along with its Kripke logical-relation soundness theorem `eval_sound` against `Term.denote`,
pure/calculus zero-side-condition soundness `eval_sound_pure`, and kernel-checked closed-term
reflection (`evalClosed`, `checkClosedBound`, `checkClosedPos`, `checkClosedSBoolPos`).

Key design highlights:
- `Val cfg s τ` is a presheaf over differentiation shapes `s : Shape`, supporting arbitrary
  nesting depth of `deriv` and `nthDeriv` via `Carrier.liftPrefix` and `Carrier.extractDeriv`.
- `eval` handles all 22 `UnaryOp`s (full Taylor jets for 15 smooth/kink-aware operations and
  sound value-only lifting for the remaining 7), all 7 `BinaryOp`s + `powNat`, all `sbool` ops,
  control/recursion (`ifBool`, `natRec`), differentiation under the integral sign
  (`Smooth.Integral.integral01Carrier`), global optimization/quantification (`Smooth.Optimize`),
  root finding (`Smooth.Root`), and unbounded expectations (`Smooth.Probability`).
- `TermRegular` is definitionally `True` (`trivial`) on all pure/elementary/derivative/unbounded-
  expectation terms (`IsPureTerm`) and records only minimal Mathlib regularity conditions
  (`ContinuousOn`, `ParamSmoothOn`, `DifferentiableOn`, monotonicity) on global compact/root
  primitives.
-/

namespace Smooth.Lang

open Smooth
open FloatLib.Numerics.Interval
open MeasureTheory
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

private theorem domPoint_cast_cancel_r {s₁ s₂ : Shape} (h : s₁ = s₂) (x : DomPoint s₁) :
    h.symm ▸ (h ▸ x) = x := by
  cases h
  rfl

private theorem domPoint_cast_cancel_l {s₁ s₂ : Shape} (h : s₁ = s₂) (x : DomPoint s₂) :
    h ▸ (h.symm ▸ x) = x := by
  cases h
  rfl

private theorem dropPrefix_append_assoc (ext' ext s : Shape) (y : DomPoint (ext' ++ (ext ++ s))) :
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

/-- Outermost smoothness flag of a `Carrier s` (`true` for scalar `s = []`). -/
def Carrier.isSmooth : (s : Shape) → Carrier s → Bool
  | [], _ => true
  | _ :: _, j => j.smooth

def allUpTo (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allUpTo p n

private theorem allUpTo_eq_true {p : Nat → Bool} {n : Nat} :
    allUpTo p n = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero =>
      simp [allUpTo]
  | succ n ih =>
      simp only [allUpTo, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hn, hlt⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact hlt i h
        · exact hn
      · intro h
        exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- Check whether every jet level of `Carrier s` carries `smooth = true`. -/
def Carrier.isFullySmooth : (s : Shape) → Carrier s → Bool
  | [], _ => true
  | d :: ds, j =>
      j.smooth && allUpTo (fun k =>
        if hk : k < d + 1 then Carrier.isFullySmooth ds (j.get ⟨k, hk⟩) else true) (d + 1)

theorem Carrier.isSmooth_of_isFullySmooth {s : Shape} {c : Carrier s}
    (h : Carrier.isFullySmooth s c = true) : Carrier.isSmooth s c = true := by
  cases s with
  | nil => rfl
  | cons d ds =>
      simp only [Carrier.isFullySmooth, Bool.and_eq_true] at h
      exact h.1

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

private theorem continuousAt_of_soundAt_isSmooth {p : Nat} {s : Shape} {c : Carrier s}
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

private theorem isFullySmooth_iff {d : Nat} {ds : Shape} (j : Carrier (d :: ds)) :
    Carrier.isFullySmooth (d :: ds) j = true ↔
      j.smooth = true ∧ ∀ k : Fin (d + 1), Carrier.isFullySmooth ds (j.get k) = true := by
  simp only [Carrier.isFullySmooth, Bool.and_eq_true, allUpTo_eq_true]
  constructor
  · rintro ⟨hsm, hsub⟩
    exact ⟨hsm, fun k => by simpa [k.2] using hsub k.1 k.2⟩
  · rintro ⟨hsm, hsub⟩
    exact ⟨hsm, fun k hk => by simpa [hk] using hsub ⟨k, hk⟩⟩

private theorem isFullySmooth_lift {d : Nat} {s : Shape} {c : Carrier s}
    (h : Carrier.isFullySmooth (d :: s) (Carrier.lift d c) = true) :
    Carrier.isFullySmooth s c = true := by
  have h0 := ((isFullySmooth_iff _).1 h).2 ⟨0, Nat.zero_lt_succ d⟩
  simpa [Carrier.lift, Jet.get_ofFn] using h0

private theorem isFullySmooth_liftPrefix (ext s : Shape) (c : Carrier s)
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

private theorem isFullySmooth_nonsmoothValue (d : Nat) (ds : Shape) (I : SInterval) :
    Carrier.isFullySmooth (d :: ds) (Smooth.Optimize.nonsmoothValue (d :: ds) I) = false := by
  simp [Carrier.isFullySmooth, Smooth.Optimize.nonsmoothValue, Jet.smooth_ofFn]

private theorem isFullySmooth_neg {s : Shape} {a : Carrier s}
    (h : Carrier.isFullySmooth s (Carrier.neg s a) = true) :
    Carrier.isFullySmooth s a = true := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
      obtain ⟨hsm, hsub⟩ := (isFullySmooth_iff _).1 h
      simp only [Carrier.neg, Jet.smooth_ofFn, Jet.get_ofFn] at hsm hsub
      exact (isFullySmooth_iff _).2 ⟨hsm, fun k => ih (hsub k)⟩

private theorem isFullySmooth_add {s : Shape} {a b : Carrier s}
    (h : Carrier.isFullySmooth s (Carrier.add s a b) = true) :
    Carrier.isFullySmooth s a = true ∧ Carrier.isFullySmooth s b = true := by
  induction s with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
      obtain ⟨hsm, hsub⟩ := (isFullySmooth_iff _).1 h
      simp only [Carrier.add, Jet.smooth_ofFn, Bool.and_eq_true, Jet.get_ofFn] at hsm hsub
      exact ⟨(isFullySmooth_iff _).2 ⟨hsm.1, fun k => (ih (hsub k)).1⟩,
             (isFullySmooth_iff _).2 ⟨hsm.2, fun k => (ih (hsub k)).2⟩⟩

private theorem isFullySmooth_sub {s : Shape} {a b : Carrier s}
    (h : Carrier.isFullySmooth s (Carrier.sub s a b) = true) :
    Carrier.isFullySmooth s a = true ∧ Carrier.isFullySmooth s b = true := by
  induction s with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
      obtain ⟨hsm, hsub⟩ := (isFullySmooth_iff _).1 h
      simp only [Carrier.sub, Jet.smooth_ofFn, Bool.and_eq_true, Jet.get_ofFn] at hsm hsub
      exact ⟨(isFullySmooth_iff _).2 ⟨hsm.1, fun k => (ih (hsub k)).1⟩,
             (isFullySmooth_iff _).2 ⟨hsm.2, fun k => (ih (hsub k)).2⟩⟩

private theorem isFullySmooth_max_cases {d : Nat} {ds : Shape} {a b : Carrier (d :: ds)}
    (h : Carrier.isFullySmooth (d :: ds) (Carrier.max (d :: ds) a b) = true) :
    (a.smooth = true ∧ b.smooth = true ∧
      (SInterval.sub (Carrier.valInterval (d :: ds) a) (Carrier.valInterval (d :: ds) b)).isPos = true ∧
      Carrier.isFullySmooth (d :: ds) a = true) ∨
    (a.smooth = true ∧ b.smooth = true ∧
      (SInterval.sub (Carrier.valInterval (d :: ds) b) (Carrier.valInterval (d :: ds) a)).isPos = true ∧
      Carrier.isFullySmooth (d :: ds) b = true) := by
  unfold Carrier.max at h
  dsimp only at h
  by_cases h1 : (a.smooth && b.smooth &&
      (SInterval.sub (Carrier.valInterval (d :: ds) a) (Carrier.valInterval (d :: ds) b)).isPos) = true
  · simp only [h1, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at h1
    exact Or.inl ⟨h1.1.1, h1.1.2, h1.2, h⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (a.smooth && b.smooth &&
        (SInterval.sub (Carrier.valInterval (d :: ds) b) (Carrier.valInterval (d :: ds) a)).isPos) = true
    · simp only [h2, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at h2
      exact Or.inr ⟨h2.1.1, h2.1.2, h2.2, h⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      have hsm := Carrier.isSmooth_of_isFullySmooth h
      simp [Carrier.isSmooth, Jet.smooth_ofFn] at hsm

private theorem isFullySmooth_min_cases {d : Nat} {ds : Shape} {a b : Carrier (d :: ds)}
    (h : Carrier.isFullySmooth (d :: ds) (Carrier.min (d :: ds) a b) = true) :
    (a.smooth = true ∧ b.smooth = true ∧
      (SInterval.sub (Carrier.valInterval (d :: ds) b) (Carrier.valInterval (d :: ds) a)).isPos = true ∧
      Carrier.isFullySmooth (d :: ds) a = true) ∨
    (a.smooth = true ∧ b.smooth = true ∧
      (SInterval.sub (Carrier.valInterval (d :: ds) a) (Carrier.valInterval (d :: ds) b)).isPos = true ∧
      Carrier.isFullySmooth (d :: ds) b = true) := by
  unfold Carrier.min at h
  dsimp only at h
  by_cases h1 : (a.smooth && b.smooth &&
      (SInterval.sub (Carrier.valInterval (d :: ds) b) (Carrier.valInterval (d :: ds) a)).isPos) = true
  · simp only [h1, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at h1
    exact Or.inl ⟨h1.1.1, h1.1.2, h1.2, h⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (a.smooth && b.smooth &&
        (SInterval.sub (Carrier.valInterval (d :: ds) a) (Carrier.valInterval (d :: ds) b)).isPos) = true
    · simp only [h2, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at h2
      exact Or.inr ⟨h2.1.1, h2.1.2, h2.2, h⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      have hsm := Carrier.isSmooth_of_isFullySmooth h
      simp [Carrier.isSmooth, Jet.smooth_ofFn] at hsm

private theorem isFullySmooth_abs_cases {d : Nat} {ds : Shape} {a : Carrier (d :: ds)}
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

private theorem uniformPartition_ne_nil (p depth : Nat) :
    Smooth.Integral.uniformPartition depth 0 (BinaryGrid.scale p) ≠ [] := by
  have hpart := Smooth.Integral.isValidPartition_uniformPartition depth (BinaryGrid.scale_pos p).le
  intro hemp
  rw [hemp] at hpart
  simp only [Smooth.Integral.isValidPartition, decide_eq_true_eq] at hpart
  have hpos := BinaryGrid.scale_pos p
  omega

private theorem foldl_add_smooth_false_of_acc {d : Nat} {ds : Shape} {α : Type}
    (step : α → Carrier (d :: ds)) (xs : List α) {acc : Carrier (d :: ds)}
    (hacc : acc.smooth = false) :
    (xs.foldl (fun a x => Carrier.add (d :: ds) a (step x)) acc).smooth = false := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons _ _ ih =>
      simp only [List.foldl_cons]
      exact ih (by simp [Carrier.add, Jet.smooth_ofFn, hacc])

private theorem sumRiemannCellsCarrier_smooth_false {p d : Nat} {ds : Shape}
    {f : SInterval → Carrier (d :: ds)} {cells : List (Int × Int)} (hne : cells ≠ [])
    (hns : ∀ c ∈ cells, (f ⟨.finite c.1, .finite c.2⟩).smooth = false) :
    (Smooth.Integral.sumRiemannCellsCarrier p (d :: ds) f cells).smooth = false := by
  cases cells with
  | nil => exact absurd rfl hne
  | cons c rest =>
      simp only [Smooth.Integral.sumRiemannCellsCarrier, List.foldl_cons]
      refine foldl_add_smooth_false_of_acc _ rest ?_
      simp [Carrier.add, Smooth.Integral.riemannCellCarrier, Jet.smooth_ofFn, hns c (by simp)]

private theorem sumTaylorCellsCarrier_smooth_false {p n d : Nat} {ds : Shape}
    {fMid : Int → Int → Carrier (n :: d :: ds)}
    {fCell : Int → Int → Carrier ((n + 1) :: d :: ds)}
    {cells : List (Int × Int)} (hne : cells ≠ [])
    (hns : ∀ c ∈ cells,
      (fMid c.1 c.2).smooth = false ∧
      (fCell c.1 c.2).smooth = false ∧
      ((fCell c.1 c.2).get ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth = false) :
    (Smooth.Integral.sumTaylorCellsCarrier p n (d :: ds) fMid fCell cells).smooth = false := by
  cases cells with
  | nil => exact absurd rfl hne
  | cons c rest =>
      simp only [Smooth.Integral.sumTaylorCellsCarrier, List.foldl_cons]
      refine foldl_add_smooth_false_of_acc _ rest ?_
      obtain ⟨hmf, _, hc0f⟩ := hns c (by simp)
      have hjf : (Smooth.Integral.jetAndSubJetsSmooth (fMid c.1 c.2) &&
          Smooth.Integral.jetAndSubJetsSmooth (fCell c.1 c.2)) = false := by
        simp [Smooth.Integral.jetAndSubJetsSmooth, hmf]
      simp only [Carrier.add, Jet.smooth_ofFn, Smooth.Integral.taylorQuadCellCarrier, hjf,
        Bool.false_eq_true, ↓reduceIte, hc0f, Smooth.Integral.nonsmoothCarrier, Bool.and_false]

private theorem topologicalSpace_domPoint_eq (s : Shape) :
    (Smooth.Integral.instNormedAddCommGroupDomPoint s).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceDomPoint s := by
  induction s with
  | nil => rfl
  | cons _ ds ih =>
      change @instTopologicalSpaceProd ℝ (DomPoint ds) _
        ((Smooth.Integral.instNormedAddCommGroupDomPoint ds).toUniformSpace.toTopologicalSpace) =
        @instTopologicalSpaceProd ℝ (DomPoint ds) _ (instTopologicalSpaceDomPoint ds)
      rw [ih]

private theorem contDiff_dropPrefix (ext s : Shape) :
    ContDiff ℝ ∞ (DomPoint.dropPrefix ext s) := by
  induction ext with
  | nil => exact contDiff_id
  | cons _ _ ih => exact ih.comp contDiff_snd

/-- Local `C^∞` smoothness of `f : DomPoint s → ℝ` on a neighborhood of `x₀`. -/
def LocalContDiff (s : Shape) (x₀ : DomPoint s) (f : DomPoint s → ℝ) : Prop :=
  ∃ U : Set (DomPoint s),
    U ∈ @nhds (DomPoint s) (instTopologicalSpaceDomPoint s) x₀ ∧ ContDiffOn ℝ ∞ f U

private theorem localContDiff_of_nil {x₀ : DomPoint []} (f : DomPoint [] → ℝ) :
    LocalContDiff [] x₀ f := by
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  have hconst : f = fun _ => f () := by funext ⟨⟩; rfl
  rw [hconst]
  exact contDiffOn_const

private theorem localContDiff_const {s : Shape} {x₀ : DomPoint s} (c : ℝ) :
    LocalContDiff s x₀ (fun _ => c) :=
  ⟨Set.univ, Filter.univ_mem, contDiffOn_const⟩

private noncomputable abbrev NormTop (s : Shape) : TopologicalSpace (DomPoint s) :=
  (Smooth.Integral.instNormedAddCommGroupDomPoint s).toUniformSpace.toTopologicalSpace

private theorem localContDiff_open {s : Shape} {x₀ : DomPoint s} {f : DomPoint s → ℝ}
    (h : LocalContDiff s x₀ f) :
    ∃ U : Set (DomPoint s), @IsOpen (DomPoint s) (NormTop s) U ∧ x₀ ∈ U ∧ ContDiffOn ℝ ∞ f U := by
  rcases h with ⟨U, hU, hcd⟩
  rw [← topologicalSpace_domPoint_eq s] at hU
  obtain ⟨V, hVsub, hVopen, hxV⟩ := @mem_nhds_iff (DomPoint s) (NormTop s) x₀ U |>.mp hU
  exact ⟨V, hVopen, hxV, hcd.mono hVsub⟩

private theorem localContDiff_of_open {s : Shape} {x₀ : DomPoint s} {f : DomPoint s → ℝ}
    {U : Set (DomPoint s)} (hopen : @IsOpen (DomPoint s) (NormTop s) U) (hx : x₀ ∈ U)
    (hcd : ContDiffOn ℝ ∞ f U) :
    LocalContDiff s x₀ f := by
  refine ⟨U, ?_, hcd⟩
  rw [← topologicalSpace_domPoint_eq s]
  exact @IsOpen.mem_nhds (DomPoint s) (NormTop s) _ _ hopen hx

private theorem localContDiff_congr {s : Shape} {x₀ : DomPoint s} {f g : DomPoint s → ℝ}
    (hfg : f =ᶠ[@nhds (DomPoint s) (instTopologicalSpaceDomPoint s) x₀] g)
    (hg : LocalContDiff s x₀ g) : LocalContDiff s x₀ f := by
  obtain ⟨U₁, hU₁open, hxU₁, hcd₁⟩ := localContDiff_open hg
  have hfg' : f =ᶠ[@nhds (DomPoint s) (NormTop s) x₀] g := by
    unfold NormTop
    rw [topologicalSpace_domPoint_eq s]
    exact hfg
  obtain ⟨U₂, hU₂sub, hU₂open, hxU₂⟩ :=
    (@mem_nhds_iff (DomPoint s) (NormTop s) x₀ {y | f y = g y}).mp hfg'
  have hU₁₂ : @IsOpen (DomPoint s) (NormTop s) (U₁ ∩ U₂) :=
    @IsOpen.inter (DomPoint s) (NormTop s) _ _ hU₁open hU₂open
  refine localContDiff_of_open hU₁₂ ⟨hxU₁, hxU₂⟩ ?_
  exact (hcd₁.mono Set.inter_subset_left).congr fun y hy => hU₂sub hy.2

private theorem localContDiff_dropPrefix (ext s : Shape) {x₀ : DomPoint (ext ++ s)}
    {f : DomPoint s → ℝ} (h : LocalContDiff s (DomPoint.dropPrefix ext s x₀) f) :
    LocalContDiff (ext ++ s) x₀ (fun y => f (DomPoint.dropPrefix ext s y)) := by
  obtain ⟨U, hUopen, hxU, hcd⟩ := localContDiff_open h
  have hcont_dp : @Continuous (DomPoint (ext ++ s)) (DomPoint s)
      (NormTop (ext ++ s)) (NormTop s) (DomPoint.dropPrefix ext s) :=
    (contDiff_dropPrefix ext s).continuous
  have hpre : @IsOpen (DomPoint (ext ++ s)) (NormTop (ext ++ s))
      (DomPoint.dropPrefix ext s ⁻¹' U) :=
    @IsOpen.preimage _ _ (NormTop (ext ++ s)) (NormTop s) _ hcont_dp U hUopen
  refine localContDiff_of_open hpre hxU ?_
  exact hcd.comp (contDiff_dropPrefix ext s).contDiffOn (fun _ hy => hy)

private theorem deriv_comp_const_add_eq (c t : ℝ) (h : ℝ → ℝ) :
    deriv (fun τ => h (c + τ)) t = deriv h (c + t) := by
  simpa [add_comm] using deriv_comp_add_const h c t

private theorem iteratedDeriv_comp_const_add_eq (n : Nat) (c t : ℝ) (h : ℝ → ℝ) :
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

private theorem localContDiff_iteratedDeriv_comp_add {n d : Nat} {ds : Shape}
    {x₀ : DomPoint (d :: ds)} {g : DomPoint (d :: ds) → ℝ → ℝ} {f : DomPoint (d :: ds) → ℝ}
    (h : LocalContDiff (n :: d :: ds) (0, x₀) (fun q => g q.2 (f q.2 + q.1))) :
    LocalContDiff (d :: ds) x₀ (fun y => iteratedDeriv n (g y) (f y)) := by
  obtain ⟨V, hVopen, h0x, hcdV⟩ := localContDiff_open h
  have hprod_nhds : @nhds (DomPoint (n :: d :: ds)) (NormTop (n :: d :: ds)) (0, x₀) =
      @nhds ℝ _ (0 : ℝ) ×ˢ @nhds (DomPoint (d :: ds)) (NormTop (d :: ds)) x₀ := by
    change @nhds (ℝ × DomPoint (d :: ds))
      (@instTopologicalSpaceProd ℝ (DomPoint (d :: ds)) _ (NormTop (d :: ds))) (0, x₀) = _
    exact @nhds_prod_eq ℝ (DomPoint (d :: ds)) _ (NormTop (d :: ds)) 0 x₀
  have hVmem : V ∈ @nhds ℝ _ (0 : ℝ) ×ˢ @nhds (DomPoint (d :: ds)) (NormTop (d :: ds)) x₀ := by
    rw [← hprod_nhds]
    exact @IsOpen.mem_nhds (DomPoint (n :: d :: ds)) (NormTop (n :: d :: ds)) _ _ hVopen h0x
  obtain ⟨U_t', hUt', U_y', hUy', hsub'⟩ := Filter.mem_prod_iff.mp hVmem
  obtain ⟨U_t, hUt_sub, hUt_open, h0⟩ := _root_.mem_nhds_iff.mp hUt'
  obtain ⟨U_y, hUy_sub, hUy_open, hx₀⟩ :=
    (@mem_nhds_iff (DomPoint (d :: ds)) (NormTop (d :: ds)) x₀ U_y').mp hUy'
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
  | [], I => Smooth.Probability.coarsen k I
  | _ :: ds, j => Jet.ofFn j.smooth fun i => coarsen k ds (j.get i)

theorem soundAt_coarsen {p k : Nat} {s : Shape} {c : Carrier s} {x₀ : DomPoint s}
    {g : DomPoint s → ℝ} (hc : SoundAt (p + k) s c x₀ g) :
    SoundAt p s (Carrier.coarsen k s c) x₀ g := by
  induction s with
  | nil => exact Smooth.Probability.mem_coarsen hc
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
def Carrier.collapseTail (d : Nat) (s : Shape) (j : Carrier (d :: s)) : Carrier [d] :=
  Jet.ofFn j.smooth fun k => Carrier.valInterval s (j.get k)

private theorem carrier_collapseTail_get (d : Nat) (s : Shape) (j : Carrier (d :: s))
    (k : Fin (d + 1)) :
    Jet.get (Carrier.collapseTail d s j) k = Carrier.valInterval s (j.get k) :=
  Jet.get_ofFn j.smooth (fun k => Carrier.valInterval s (j.get k)) k

private theorem carrier_collapseTail_smooth (d : Nat) (s : Shape) (j : Carrier (d :: s)) :
    (Carrier.collapseTail d s j).smooth = j.smooth :=
  Jet.smooth_ofFn j.smooth (fun k => Carrier.valInterval s (j.get k))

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
  Smooth.Optimize.nonsmoothValue s (f (Carrier.valInterval s a))

theorem soundAt_liftUnaryInterval {p : Nat} {s : Shape} {fI : SInterval → SInterval}
    {f : ℝ → ℝ} (hf : ∀ {x : ℝ} {I : SInterval}, SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    {a : Carrier s} {x₀ : DomPoint s} {g : DomPoint s → ℝ}
    (ha : SoundAt p s a x₀ g) :
    SoundAt p s (Carrier.liftUnaryInterval fI s a) x₀ (fun x => f (g x)) :=
  Smooth.Optimize.soundAt_nonsmoothValue (hf (Carrier.mem_valInterval ha))

/-! ### 3. Presheaf Value Interpretation and Environments -/

/-- Presheaf semantic values over differentiation shapes `s : Shape`. -/
abbrev Val (cfg : EvalConfig) (s : Shape) : STy → Type
  | .unit => Unit
  | .real => Carrier s
  | .sbool => Carrier s
  | .int => Int
  | .bool => Bool
  | .prod α β => Val cfg s α × Val cfg s β
  | .fn α β => ∀ (ext : Shape), Val cfg (ext ++ s) α → Val cfg (ext ++ s) β

/-- Transport a `Val` along an equality of differentiation shapes. -/
def Val.castShape {cfg : EvalConfig} {s₁ s₂ : Shape} (h : s₁ = s₂) {τ : STy} (v : Val cfg s₁ τ) :
    Val cfg s₂ τ :=
  h ▸ v

/-- Lift a `Val cfg s τ` along a shape prefix `ext` into `Val cfg (ext ++ s) τ`. -/
def Val.liftPrefix {cfg : EvalConfig} (ext s : Shape) :
    {τ : STy} → Val cfg s τ → Val cfg (ext ++ s) τ
  | .unit, () => ()
  | .real, c => Carrier.liftPrefix ext s c
  | .sbool, c => Carrier.liftPrefix ext s c
  | .int, n => n
  | .bool, b => b
  | .prod _ _, (a, b) => (liftPrefix ext s a, liftPrefix ext s b)
  | .fn _ _, vf => fun ext' arg =>
      let arg' := Val.castShape (List.append_assoc ext' ext s).symm arg
      Val.castShape (List.append_assoc ext' ext s) (vf (ext' ++ ext) arg')

/-- Computable evaluation environment assigning `Val cfg s τ` to each variable in `Γ`. -/
inductive EvalEnv (cfg : EvalConfig) (s : Shape) : List STy → Type where
  | nil  : EvalEnv cfg s []
  | cons : {τ : STy} → {Γ : List STy} → Val cfg s τ → EvalEnv cfg s Γ → EvalEnv cfg s (τ :: Γ)

namespace EvalEnv

/-- Look up a de Bruijn variable `Member τ Γ` in `EvalEnv cfg s Γ`. -/
def lookup {cfg : EvalConfig} {s : Shape} :
    {τ : STy} → {Γ : List STy} → Member τ Γ → EvalEnv cfg s Γ → Val cfg s τ
  | _, _, .here, .cons v _ => v
  | _, _, .there m, .cons _ env => lookup m env

/-- Lift every value in an environment along a differentiation-shape prefix `ext`. -/
def liftPrefix {cfg : EvalConfig} (ext s : Shape) :
    {Γ : List STy} → EvalEnv cfg s Γ → EvalEnv cfg (ext ++ s) Γ
  | _, .nil => .nil
  | _, .cons v env => .cons (Val.liftPrefix ext s v) (liftPrefix ext s env)

/-- Restrict an environment along a context weakening `Wk Γ Δ`. -/
def wk {cfg : EvalConfig} {s : Shape} :
    {Γ Δ : List STy} → Wk Γ Δ → EvalEnv cfg s Δ → EvalEnv cfg s Γ
  | _, _, .id, env => env
  | _, _, .step w, .cons _ env => wk w env
  | _, _, .lift w, .cons v env => .cons v (wk w env)

@[simp]
theorem lookup_liftPrefix {cfg : EvalConfig} (ext s : Shape) :
    {τ : STy} → {Γ : List STy} → (m : Member τ Γ) → (env : EvalEnv cfg s Γ) →
    (env.liftPrefix ext s).lookup m = Val.liftPrefix ext s (env.lookup m)
  | _, _, .here, .cons _ _ => rfl
  | _, _, .there m, .cons _ env => lookup_liftPrefix ext s m env

@[simp]
theorem lookup_wk {cfg : EvalConfig} {s : Shape} {τ : STy} :
    {Γ Δ : List STy} → (w : Wk Γ Δ) → (m : Member τ Γ) → (env : EvalEnv cfg s Δ) →
    lookup (Member.wk w m) env = lookup m (wk w env)
  | _, _, .id, _, _ => rfl
  | _, _, .step w, m, .cons _ env => by simp [Member.wk, lookup, wk, lookup_wk w m env]
  | _, _, .lift _, .here, .cons _ _ => rfl
  | _, _, .lift w, .there m, .cons _ env => by simp [Member.wk, lookup, wk, lookup_wk w m env]

end EvalEnv

/-! ### 4. Primitive Bridges & Complete Computable Evaluator (`eval`) -/

/-- Adapt a presheaf function `Carrier (ext ++ s) → Carrier (ext ++ s)` to a 1D jet
    evaluator at working precision `cfg.prec + 32` for `Smooth.Probability` operators. -/
def eval1DAtWork (s : Shape)
    (vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s))
    (d : Nat) (x : Carrier [d]) : Carrier [d] :=
  let xLo := Carrier.liftTail d s (Carrier.coarsen 32 [d] x)
  let res := vf [d] xLo
  Carrier.shiftLeft 32 [d] (Carrier.collapseTail d s res)

/-- Attempt to certify polynomial growth `|f(x)| ≤ C * (1 + x)^d` on `[0, +∞)` at degree `d`
    via the `Carrier [d]` derivative tower on `SInterval.nonnegRay`. -/
def tryPolyGrowthDeg (pWork d : Nat)
    (eval1D : (k : Nat) → Carrier [k] → Carrier [k]) : Option (SInterval × Nat) :=
  let jNonneg := eval1D d (Carrier.varBox pWork d SInterval.nonnegRay)
  if !jNonneg.smooth then none
  else
    let dN := Carrier.extractDeriv pWork d jNonneg
    let absDN := SInterval.abs dN
    if !absDN.isBounded then none
    else
      match d with
      | 0 =>
          let cI := SInterval.join absDN SInterval.nonnegRay
          if cI.isBounded then some (cI, 0) else none
      | _ + 1 =>
          let j0 := eval1D d (Carrier.varBox pWork d SInterval.zero)
          if !j0.smooth then none
          else
            let sum0 := (List.range d).foldl (fun acc k =>
              if hk : k < d then
                SInterval.add acc (SInterval.abs (j0.get ⟨k, by omega⟩))
              else acc) SInterval.zero
            let tail := SInterval.div pWork absDN (SInterval.ofInt pWork (d.factorial : Int))
            let rawC := SInterval.add sum0 tail
            let cI := SInterval.join rawC SInterval.nonnegRay
            if cI.isBounded then some (cI, d) else none

def inferPolyGrowthAux (pWork : Nat)
    (eval1D : (k : Nat) → Carrier [k] → Carrier [k]) :
    Nat → Nat → Option (SInterval × Nat)
  | _, 0 => none
  | d, fuel + 1 =>
      match tryPolyGrowthDeg pWork d eval1D with
      | some res => some res
      | none => inferPolyGrowthAux pWork eval1D (d + 1) fuel

/-- Search degrees `0 .. maxDeg` for a certified polynomial growth bound `(cI, m)` on `[0, +∞)`. -/
def inferPolyGrowth (pWork maxDeg : Nat)
    (eval1D : (k : Nat) → Carrier [k] → Carrier [k]) : Option (SInterval × Nat) :=
  inferPolyGrowthAux pWork eval1D 0 (maxDeg + 1)

/-- Evaluate `gaussianIntegral f` using `Carrier [cfg.gaussOrder]` at `varBox ... realLine`
    and `Smooth.Probability.gaussianIntegralWith`, lifting via `nonsmoothValue` when `s ≠ []`. -/
def evalGaussianIntegral (cfg : EvalConfig) (s : Shape)
    (vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)) : Carrier s :=
  let p := cfg.prec
  let pWork := p + 32
  let eval1D := eval1DAtWork s vf
  let n := cfg.gaussOrder
  let jGlobal := eval1D n (Carrier.varBox pWork n SInterval.realLine)
  let res :=
    if !jGlobal.smooth then SInterval.realLine
    else
      let j0 := eval1D n (Carrier.varBox pWork n SInterval.zero)
      let dN := Carrier.extractDeriv pWork n jGlobal
      let order := if p ≤ 24 then 8 else 12
      let fMid := fun a b =>
        eval1D order (Carrier.varBox pWork order (SInterval.mulPow2 (-1) (SInterval.point (a + b))))
      let fCell := fun a b =>
        eval1D (order + 1) (Carrier.varBox pWork (order + 1) ⟨.finite a, .finite b⟩)
      Smooth.Probability.gaussianIntegralWith p n order cfg.gaussDepth cfg.gaussRadius
        j0 dN fMid fCell
  Smooth.Optimize.nonsmoothValue s res

/-- Evaluate `gammaExpectation α f` using inferred polynomial growth and
    `Smooth.Probability.gammaExpectationWith`, lifting via `nonsmoothValue` when `s ≠ []`. -/
def evalGammaExpectation (cfg : EvalConfig) (s : Shape) (vα : Carrier s)
    (vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)) : Carrier s :=
  let p := cfg.prec
  let pWork := p + 32
  let eval1D := eval1DAtWork s vf
  let αI := (Carrier.valInterval s vα).shiftLeft 32
  let res :=
    if !αI.isPos || !αI.isBounded then SInterval.realLine
    else
      let jNonneg := eval1D 0 (Carrier.varBox pWork 0 SInterval.nonnegRay)
      if !jNonneg.smooth then SInterval.realLine
      else
        match inferPolyGrowth pWork cfg.gaussOrder eval1D with
        | none => SInterval.realLine
        | some (cI, m) =>
            match αI.hi with
            | .finite aHi =>
                let K := ⌈BinaryGrid.toRat pWork aHi⌉.toNat + m
                let n0 := if p ≤ 24 then 12 else 20
                let order := if p ≤ 24 then 10 else 14
                let depth := cfg.gammaDepth
                let rCut := max cfg.gammaRadius (2 * K + 16)
                let epsGrid := BinaryGrid.scale (p + 29)
                let gEval := fun d (tJet : Carrier [d]) =>
                  Carrier.mul pWork [d]
                    (Carrier.exp pWork (SInterval.defaultTerms pWork) [d] (Carrier.neg [d] tJet))
                    (eval1D d tJet)
                let jG0 := gEval n0 (Carrier.varBox pWork n0 SInterval.zero)
                let jGCell := gEval (n0 + 1)
                  (Carrier.varBox pWork (n0 + 1) ⟨.finite 0, .finite epsGrid⟩)
                let fMid := fun a b =>
                  eval1D order (Carrier.varBox pWork order (SInterval.mulPow2 (-1) (SInterval.point (a + b))))
                let fCell := fun a b =>
                  eval1D (order + 1) (Carrier.varBox pWork (order + 1) ⟨.finite a, .finite b⟩)
                Smooth.Probability.gammaExpectationWith p n0 order depth rCut epsGrid
                  αI cI m K jG0 jGCell fMid fCell
            | _ => SInterval.realLine
  Smooth.Optimize.nonsmoothValue s res

/-- Evaluate `poissonExpectation rate f` using inferred polynomial growth and
    `Smooth.Probability.poissonExpectationWith`, lifting via `nonsmoothValue` when `s ≠ []`. -/
def evalPoissonExpectation (cfg : EvalConfig) (s : Shape) (vlam : Carrier s)
    (vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)) : Carrier s :=
  let p := cfg.prec
  let pWork := p + 32
  let eval1D := eval1DAtWork s vf
  let lamI := (Carrier.valInterval s vlam).shiftLeft 32
  let res :=
    match lamI.hi with
    | .finite u =>
        if !lamI.lo.isNonneg || lamI.isEmpty then SInterval.realLine
        else
          match inferPolyGrowth pWork cfg.gaussOrder eval1D with
          | none => SInterval.realLine
          | some (cI, m) =>
              let lamUp := ⌈BinaryGrid.toRat pWork u⌉.toNat
              let nCut := max cfg.poissonTerms (4 * lamUp + 2 * m + 16)
              let fI : Nat → SInterval := fun k =>
                (Carrier.valInterval s (vf [] (Carrier.ofSInterval s (SInterval.ofInt p k)))).shiftLeft 32
              Smooth.Probability.poissonExpectationWith p nCut lamI cI m fI
    | _ => SInterval.realLine
  Smooth.Optimize.nonsmoothValue s res

/-- Raw unary real operation evaluator on `Carrier s`. -/
def evalUnaryOpRaw (cfg : EvalConfig) (s : Shape) : UnaryOp → Carrier s → Carrier s
  | .neg, a => Carrier.neg s a
  | .recip, a => Carrier.recip cfg.prec s a
  | .exp, a => Carrier.exp cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .log, a => Carrier.log cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .sqrt, a => Carrier.sqrt cfg.prec s a
  | .sin, a => Carrier.sin cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .cos, a => Carrier.cos cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .tan, a => Carrier.tan cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .atan, a => Carrier.atan cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .asin, a => Carrier.liftUnaryInterval (SInterval.asin cfg.prec (SInterval.defaultTerms cfg.prec)) s a
  | .acos, a => Carrier.liftUnaryInterval (SInterval.acos cfg.prec (SInterval.defaultTerms cfg.prec)) s a
  | .sinh, a => Carrier.sinh cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .cosh, a => Carrier.cosh cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .tanh, a => Carrier.tanh cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .asinh, a => Carrier.liftUnaryInterval (SInterval.asinh cfg.prec (SInterval.defaultTerms cfg.prec)) s a
  | .acosh, a => Carrier.liftUnaryInterval (SInterval.acosh cfg.prec (SInterval.defaultTerms cfg.prec)) s a
  | .atanh, a => Carrier.liftUnaryInterval (SInterval.atanh cfg.prec (SInterval.defaultTerms cfg.prec)) s a
  | .abs, a => Carrier.abs s a
  | .relu, a => Carrier.max s (Carrier.zero s) a
  | .erf, a => Smooth.Probability.erf cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .gamma, a => Carrier.liftUnaryInterval (Smooth.Probability.gammaFn cfg.prec) s a
  | .logGamma, a => Carrier.liftUnaryInterval (Smooth.Probability.logGamma cfg.prec) s a

/-- Evaluate a unary real operation on `Carrier s`, safely marking non-fully-smooth parametric
    inputs (`s = d :: ds`) as non-smooth value enclosures. -/
def evalUnaryOp (cfg : EvalConfig) : (s : Shape) → UnaryOp → Carrier s → Carrier s
  | [], op, a => evalUnaryOpRaw cfg [] op a
  | d :: ds, op, a =>
      let res := evalUnaryOpRaw cfg (d :: ds) op a
      if Carrier.isFullySmooth (d :: ds) a then res
      else Smooth.Optimize.nonsmoothValue (d :: ds) (Carrier.valInterval (d :: ds) res)

/-- Raw binary real operation evaluator on `Carrier s`. -/
def evalBinaryOpRaw (cfg : EvalConfig) (s : Shape) : BinaryOp → Carrier s → Carrier s → Carrier s
  | .add, a, b => Carrier.add s a b
  | .sub, a, b => Carrier.sub s a b
  | .mul, a, b => Carrier.mul cfg.prec s a b
  | .div, a, b => Carrier.div cfg.prec s a b
  | .max, a, b => Carrier.max s a b
  | .min, a, b => Carrier.min s a b
  | .positivePow, a, b => Smooth.Probability.positivePow cfg.prec s a b

/-- Evaluate a binary real operation on `Carrier s`, propagating full parametric smoothness cleanly. -/
def evalBinaryOp (cfg : EvalConfig) : (s : Shape) → BinaryOp → Carrier s → Carrier s → Carrier s
  | [], op, a, b => evalBinaryOpRaw cfg [] op a b
  | d :: ds, .max, a, b => Carrier.max (d :: ds) a b
  | d :: ds, .min, a, b => Carrier.min (d :: ds) a b
  | d :: ds, op, a, b =>
      let res := evalBinaryOpRaw cfg (d :: ds) op a b
      if Carrier.isFullySmooth (d :: ds) a && Carrier.isFullySmooth (d :: ds) b then res
      else Smooth.Optimize.nonsmoothValue (d :: ds) (Carrier.valInterval (d :: ds) res)

/-- Evaluate natural power `a ^ n` on `Carrier s`. -/
def evalPowNat (p : Nat) : (s : Shape) → Carrier s → Nat → Carrier s
  | [], a, n => Carrier.pow p [] a n
  | d :: ds, a, 0 => Carrier.pow p (d :: ds) a 0
  | d :: ds, a, n + 1 =>
      let res := Carrier.pow p (d :: ds) a (n + 1)
      if Carrier.isFullySmooth (d :: ds) a then res
      else Smooth.Optimize.nonsmoothValue (d :: ds) (Carrier.valInterval (d :: ds) res)

/-- Evaluate `n`-th derivative `dⁿf/dxⁿ(vx)` on `Carrier s`. -/
def evalDeriv (cfg : EvalConfig) : (s : Shape) → (n : Nat) →
    ((ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)) → Carrier s → Carrier s
  | [], n, vf, vx => Carrier.extractDeriv cfg.prec n (vf [n] (Carrier.varAt' cfg.prec n [] vx))
  | d :: ds, n, vf, vx =>
      let j := vf [n] (Carrier.varAt' cfg.prec n (d :: ds) vx)
      let res := Carrier.extractDeriv cfg.prec n j
      if Carrier.isFullySmooth (n :: d :: ds) j then res
      else Smooth.Optimize.nonsmoothValue (d :: ds) (Carrier.valInterval (d :: ds) res)

/-- Raw definite integral on `[0, 1]` dispatching between Riemann (`quadOrder = 0`) and
    higher-order Taylor quadrature (`quadOrder > 0`). -/
def evalIntegral01Raw (cfg : EvalConfig) (s : Shape)
    (vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)) : Carrier s :=
  match cfg.quadOrder with
  | 0 =>
      let fC := fun I => vf [] (Carrier.ofSInterval s I)
      Smooth.Integral.integral01Carrier cfg.prec cfg.quadDepth s fC
  | _ =>
      let fMid a b := vf [cfg.quadOrder]
        (Carrier.varBox cfg.prec cfg.quadOrder (Smooth.Integral.midInterval a b))
      let fCell a b := vf [cfg.quadOrder + 1]
        (Carrier.varBox cfg.prec (cfg.quadOrder + 1) ⟨.finite a, .finite b⟩)
      Smooth.Integral.integral01TaylorCarrier cfg.prec cfg.quadOrder cfg.quadDepth s fMid fCell

private theorem evalIntegral01Raw_zero {cfg : EvalConfig} {s : Shape}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    (h : cfg.quadOrder = 0) :
    evalIntegral01Raw cfg s vf =
      Smooth.Integral.integral01Carrier cfg.prec cfg.quadDepth s
        (fun I => vf [] (Carrier.ofSInterval s I)) := by
  rcases cfg with ⟨prec, quadDepth, quadOrder, optSteps, rootSteps, gaussOrder, gaussRadius,
    gaussDepth, poissonTerms, gammaRadius, gammaDepth⟩
  simp only at h
  subst h
  rfl

private theorem evalIntegral01Raw_succ {cfg : EvalConfig} {s : Shape}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)} {m : Nat}
    (h : cfg.quadOrder = m + 1) :
    evalIntegral01Raw cfg s vf =
      Smooth.Integral.integral01TaylorCarrier cfg.prec (m + 1) cfg.quadDepth s
        (fun a b => vf [m + 1]
          (Carrier.varBox cfg.prec (m + 1) (Smooth.Integral.midInterval a b)))
        (fun a b => vf [m + 1 + 1]
          (Carrier.varBox cfg.prec (m + 1 + 1) ⟨.finite a, .finite b⟩)) := by
  rcases cfg with ⟨prec, quadDepth, quadOrder, optSteps, rootSteps, gaussOrder, gaussRadius,
    gaussDepth, poissonTerms, gammaRadius, gammaDepth⟩
  simp only at h
  subst h
  rfl

/-- Complete computable presheaf evaluator for all 43 `Smooth.Lang.Term` constructors. -/
def eval (cfg : EvalConfig) (s : Shape) :
    {Γ : List STy} → {τ : STy} → Term Γ τ → EvalEnv cfg s Γ → Val cfg s τ
  | _, _, .var m, env => env.lookup m
  | _, _, .lam body, env => fun ext arg =>
      eval cfg (ext ++ s) body (.cons arg (env.liftPrefix ext s))
  | _, _, .app f a, env => (eval cfg s f env) [] (eval cfg s a env)
  | _, _, .letE e body, env => eval cfg s body (.cons (eval cfg s e env) env)
  | _, _, .unitLit, _ => ()
  | _, _, .pair a b, env => (eval cfg s a env, eval cfg s b env)
  | _, _, .fst p, env => (eval cfg s p env).1
  | _, _, .snd p, env => (eval cfg s p env).2
  | _, _, .ratLit q, _ => Carrier.ofRat cfg.prec s q
  | _, _, .pi, _ => Carrier.pi cfg.prec (SInterval.defaultTerms cfg.prec) s
  | _, _, .intLit n, _ => n
  | _, _, .intToReal e, env => Carrier.ofSInterval s (SInterval.ofInt cfg.prec (eval cfg s e env))
  | _, _, .intAdd a b, env => eval cfg s a env + eval cfg s b env
  | _, _, .intSub a b, env => eval cfg s a env - eval cfg s b env
  | _, _, .intMul a b, env => eval cfg s a env * eval cfg s b env
  | _, _, .intLe a b, env => decide (eval cfg s a env ≤ eval cfg s b env)
  | _, _, .intEq a b, env => decide (eval cfg s a env = eval cfg s b env)
  | _, _, .boolLit b, _ => b
  | _, _, .ifBool c t e, env => if eval cfg s c env then eval cfg s t env else eval cfg s e env
  | _, _, .natRec n z step, env =>
      let vz := eval cfg s z env
      let vstep := eval cfg s step env
      Nat.rec vz (fun k acc => (vstep [] (k : Int)) [] acc) n
  | _, _, .unaryOp op e, env => evalUnaryOp cfg s op (eval cfg s e env)
  | _, _, .binaryOp op a b, env => evalBinaryOp cfg s op (eval cfg s a env) (eval cfg s b env)
  | _, _, .powNat n e, env => evalPowNat cfg.prec s (eval cfg s e env) n
  | _, _, .sboolLit b, _ =>
      if b then Carrier.one cfg.prec s else Carrier.neg s (Carrier.one cfg.prec s)
  | _, _, .ltReal a b, env => Carrier.sub s (eval cfg s b env) (eval cfg s a env)
  | _, _, .gtReal a b, env => Carrier.sub s (eval cfg s a env) (eval cfg s b env)
  | _, _, .sNot x, env => Carrier.neg s (eval cfg s x env)
  | _, _, .sAnd a b, env => Carrier.min s (eval cfg s a env) (eval cfg s b env)
  | _, _, .sOr a b, env => Carrier.max s (eval cfg s a env) (eval cfg s b env)
  | _, _, .deriv f x, env => evalDeriv cfg s 1 (eval cfg s f env) (eval cfg s x env)
  | _, _, .nthDeriv n f x, env => evalDeriv cfg s n (eval cfg s f env) (eval cfg s x env)
  | _, _, .integral01 f, env =>
      let vf := eval cfg s f env
      let res := evalIntegral01Raw cfg s vf
      if Carrier.isFullySmooth s res then res
      else Smooth.Optimize.nonsmoothValue s (Carrier.valInterval s res)
  | _, _, .max01 f, env =>
      let vf := eval cfg s f env
      let fI := fun I => Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))
      let f1 := fun I => Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I))
      Smooth.Optimize.nonsmoothValue s (Smooth.Optimize.max01 cfg.prec cfg.optSteps fI f1)
  | _, _, .min01 f, env =>
      let vf := eval cfg s f env
      let fI := fun I => Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))
      let f1 := fun I => Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I))
      Smooth.Optimize.nonsmoothValue s (Smooth.Optimize.min01 cfg.prec cfg.optSteps fI f1)
  | _, _, .argmax01 f, env =>
      let vf := eval cfg s f env
      let fI := fun I => Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))
      let f1 := fun I => Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I))
      Smooth.Optimize.nonsmoothValue s (Smooth.Optimize.argmax01 cfg.prec cfg.optSteps fI f1)
  | _, _, .argmin01 f, env =>
      let vf := eval cfg s f env
      let fI := fun I => Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))
      let f1 := fun I => Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I))
      Smooth.Optimize.nonsmoothValue s (Smooth.Optimize.argmin01 cfg.prec cfg.optSteps fI f1)
  | _, _, .forall01 p, env =>
      let vp := eval cfg s p env
      let pI := fun I => Carrier.valInterval s (vp [] (Carrier.ofSInterval s I))
      Smooth.Optimize.nonsmoothValue s (Smooth.Optimize.forall01 cfg.prec cfg.optSteps pI)
  | _, _, .exists01 p, env =>
      let vp := eval cfg s p env
      let pI := fun I => Carrier.valInterval s (vp [] (Carrier.ofSInterval s I))
      Smooth.Optimize.nonsmoothValue s (Smooth.Optimize.exists01 cfg.prec cfg.optSteps pI)
  | _, _, .cutRoot f, env =>
      let vf := eval cfg s f env
      let fI := fun I => Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))
      let dfI := fun I =>
        Carrier.extractDeriv cfg.prec 1
          (Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I)))
      let f0 := fI (SInterval.point 0)
      let res :=
        if Smooth.Root.isNonposInterval f0 then SInterval.zero
        else Smooth.Root.cutRoot cfg.prec cfg.rootSteps fI dfI
      Smooth.Optimize.nonsmoothValue s res
  | _, _, .firstRoot f, env =>
      let vf := eval cfg s f env
      let fI := fun I => Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))
      let dfI := fun I =>
        Carrier.extractDeriv cfg.prec 1
          (Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I)))
      let r := Smooth.Root.firstRoot cfg.prec (min cfg.rootSteps 12) cfg.rootSteps fI dfI
      let res := if r.status == .positive then SInterval.zero else r.bracket
      Smooth.Optimize.nonsmoothValue s res
  | _, _, .gaussianIntegral f, env => evalGaussianIntegral cfg s (eval cfg s f env)
  | _, _, .gammaExpectation α f, env =>
      evalGammaExpectation cfg s (eval cfg s α env) (eval cfg s f env)
  | _, _, .poissonExpectation rate f, env =>
      evalPoissonExpectation cfg s (eval cfg s rate env) (eval cfg s f env)

/-! ### 5. Fundamental Logical Relation (`ValSound`, `EnvSound`) -/

/-- Local `C^∞` smoothness guard attached to `d :: ds` real/sbool presheaf values. -/
def ValSmooth : (s : Shape) → Carrier s → DomPoint s → (DomPoint s → ℝ) → Prop
  | [], _, _, _ => True
  | d :: ds, c, x₀, f =>
      Carrier.isFullySmooth (d :: ds) c = true → LocalContDiff (d :: ds) x₀ f

/-- Kripke logical relation linking computable `Val cfg s τ` with `DomPoint s → τ.denote`. -/
def ValSound (cfg : EvalConfig) (p : Nat) :
    (s : Shape) → (τ : STy) → DomPoint s → Val cfg s τ → (DomPoint s → τ.denote) → Prop
  | _, .unit, _, _, _ => True
  | [], .real, x₀, c, f => SoundAt p [] c x₀ f
  | d :: ds, .real, x₀, c, f => SoundAt p (d :: ds) c x₀ f ∧ ValSmooth (d :: ds) c x₀ f
  | [], .sbool, x₀, c, f => SoundAt p [] c x₀ f
  | d :: ds, .sbool, x₀, c, f => SoundAt p (d :: ds) c x₀ f ∧ ValSmooth (d :: ds) c x₀ f
  | _, .int, x₀, n, f => f =ᶠ[nhds x₀] (fun _ => n)
  | _, .bool, x₀, b, f => f =ᶠ[nhds x₀] (fun _ => b)
  | s, .prod α β, x₀, v, f =>
      ValSound cfg p s α x₀ v.1 (fun y => (f y).1) ∧
      ValSound cfg p s β x₀ v.2 (fun y => (f y).2)
  | s, .fn α β, x₀, vf, f =>
      ∀ (ext : Shape) (y₀ : DomPoint (ext ++ s))
        (a : Val cfg (ext ++ s) α) (g : DomPoint (ext ++ s) → α.denote),
        DomPoint.dropPrefix ext s y₀ = x₀ →
        ValSound cfg p (ext ++ s) α y₀ a g →
        ValSound cfg p (ext ++ s) β y₀ (vf ext a)
          (fun y => (f (DomPoint.dropPrefix ext s y)) (g y))

theorem ValSound.soundAt_real {cfg : EvalConfig} {p : Nat} :
    {s : Shape} → {x₀ : DomPoint s} → {c : Carrier s} → {f : DomPoint s → ℝ} →
    ValSound cfg p s .real x₀ c f → SoundAt p s c x₀ f
  | [], _, _, _, h => h
  | _ :: _, _, _, _, h => h.1

theorem ValSound.soundAt_sbool {cfg : EvalConfig} {p : Nat} :
    {s : Shape} → {x₀ : DomPoint s} → {c : Carrier s} → {f : DomPoint s → ℝ} →
    ValSound cfg p s .sbool x₀ c f → SoundAt p s c x₀ f
  | [], _, _, _, h => h
  | _ :: _, _, _, _, h => h.1

theorem ValSound.contDiffOn_of_real {cfg : EvalConfig} {p : Nat} :
    {s : Shape} → {x₀ : DomPoint s} → {c : Carrier s} → {f : DomPoint s → ℝ} →
    ValSound cfg p s .real x₀ c f → Carrier.isFullySmooth s c = true → LocalContDiff s x₀ f
  | [], _, _, f, _, _ => localContDiff_of_nil f
  | _ :: _, _, _, _, h, hsm => h.2 hsm

theorem ValSound.contDiffOn_of_sbool {cfg : EvalConfig} {p : Nat} :
    {s : Shape} → {x₀ : DomPoint s} → {c : Carrier s} → {f : DomPoint s → ℝ} →
    ValSound cfg p s .sbool x₀ c f → Carrier.isFullySmooth s c = true → LocalContDiff s x₀ f
  | [], _, _, f, _, _ => localContDiff_of_nil f
  | _ :: _, _, _, _, h, hsm => h.2 hsm

private theorem valSound_of_real {cfg : EvalConfig} {p : Nat} :
    {s : Shape} → {x₀ : DomPoint s} → {c : Carrier s} → {f : DomPoint s → ℝ} →
    SoundAt p s c x₀ f → ValSmooth s c x₀ f → ValSound cfg p s .real x₀ c f
  | [], _, _, _, h1, _ => h1
  | _ :: _, _, _, _, h1, h2 => ⟨h1, h2⟩

private theorem valSound_of_sbool {cfg : EvalConfig} {p : Nat} :
    {s : Shape} → {x₀ : DomPoint s} → {c : Carrier s} → {f : DomPoint s → ℝ} →
    SoundAt p s c x₀ f → ValSmooth s c x₀ f → ValSound cfg p s .sbool x₀ c f
  | [], _, _, _, h1, _ => h1
  | _ :: _, _, _, _, h1, h2 => ⟨h1, h2⟩

private theorem valSmooth_nonsmoothValue {s : Shape} {I : SInterval}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} :
    ValSmooth s (Smooth.Optimize.nonsmoothValue s I) x₀ f := by
  cases s with
  | nil => trivial
  | cons d ds =>
      intro hsm
      rw [isFullySmooth_nonsmoothValue] at hsm
      exact Bool.noConfusion hsm

private theorem valSound_nonsmooth_real {cfg : EvalConfig} {p : Nat} {s : Shape} {I : SInterval}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} (h : SInterval.mem p (f x₀) I) :
    ValSound cfg p s .real x₀ (Smooth.Optimize.nonsmoothValue s I) f :=
  valSound_of_real (Smooth.Optimize.soundAt_nonsmoothValue h) valSmooth_nonsmoothValue

private theorem valSound_nonsmooth_sbool {cfg : EvalConfig} {p : Nat} {s : Shape} {I : SInterval}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} (h : SInterval.mem p (f x₀) I) :
    ValSound cfg p s .sbool x₀ (Smooth.Optimize.nonsmoothValue s I) f :=
  valSound_of_sbool (Smooth.Optimize.soundAt_nonsmoothValue h) valSmooth_nonsmoothValue

private theorem valSound_ofSInterval {cfg : EvalConfig} {p : Nat} {s : Shape} {I : SInterval} {c : ℝ}
    (hc : SInterval.mem p c I) (x₀ : DomPoint s) :
    ValSound cfg p s .real x₀ (Carrier.ofSInterval s I) (fun _ => c) := by
  refine valSound_of_real (Carrier.soundAt_ofSInterval hc x₀) ?_
  cases s with
  | nil => trivial
  | cons _ _ => intro _; exact localContDiff_const c

private theorem valSound_of_real_ext (cfg : EvalConfig) (p : Nat) :
    ∀ (s' : Shape) {x₀ : DomPoint s'} {c : Carrier s'} {f : DomPoint s' → ℝ},
    SoundAt p s' c x₀ f →
    (Carrier.isFullySmooth s' c = true → LocalContDiff s' x₀ f) →
    ValSound cfg p s' .real x₀ c f
  | [], _, _, _, h1, _ => h1
  | _ :: _, _, _, _, h1, h2 => ⟨h1, h2⟩

private theorem valSound_of_sbool_ext (cfg : EvalConfig) (p : Nat) :
    ∀ (s' : Shape) {x₀ : DomPoint s'} {c : Carrier s'} {f : DomPoint s' → ℝ},
    SoundAt p s' c x₀ f →
    (Carrier.isFullySmooth s' c = true → LocalContDiff s' x₀ f) →
    ValSound cfg p s' .sbool x₀ c f
  | [], _, _, _, h1, _ => h1
  | _ :: _, _, _, _, h1, h2 => ⟨h1, h2⟩

private theorem valSound_varBox {cfg : EvalConfig} {p : Nat} (d : Nat) {ds : Shape} {I : SInterval}
    {t₀ : ℝ} {y₀ : DomPoint ds} (ht : SInterval.mem p t₀ I) :
    ValSound cfg p (d :: ds) .real (t₀, y₀) (Carrier.varBox p d I) (fun (t, _) => t) := by
  refine ⟨Carrier.soundAt_varBox d ht, fun _ => ?_⟩
  exact localContDiff_of_open (@isOpen_univ _ (NormTop (d :: ds))) trivial
    (contDiff_fst.contDiffOn.congr (by rintro ⟨_, _⟩ _; rfl))

/-- Environment soundness: every de Bruijn variable satisfies `ValSound`. -/
def EnvSound (cfg : EvalConfig) (p : Nat) (s : Shape) (x₀ : DomPoint s)
    {Γ : List STy} (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ) : Prop :=
  ∀ {σ : STy} (m : Member σ Γ),
    ValSound cfg p s σ x₀ (env.lookup m) (fun y => (envDen y).lookup m)

theorem EnvSound.nil {cfg : EvalConfig} {p : Nat} {s : Shape} {x₀ : DomPoint s}
    (envDen : DomPoint s → DenoteEnv []) : EnvSound cfg p s x₀ .nil envDen :=
  fun m => nomatch m

theorem EnvSound.cons {cfg : EvalConfig} {p : Nat} {s : Shape} {x₀ : DomPoint s}
    {τ : STy} {Γ : List STy}
    {v : Val cfg s τ} {env : EvalEnv cfg s Γ}
    {vDen : DomPoint s → τ.denote} {envDen : DomPoint s → DenoteEnv Γ}
    (hv : ValSound cfg p s τ x₀ v vDen)
    (henv : EnvSound cfg p s x₀ env envDen) :
    EnvSound cfg p s x₀ (.cons v env) (fun y => .cons (vDen y) (envDen y)) := by
  intro σ m
  cases m with
  | here => exact hv
  | there m' => exact henv m'

private theorem valSound_congr {cfg : EvalConfig} {p : Nat} {s : Shape} {τ : STy}
    {x₀ : DomPoint s} {v : Val cfg s τ} {f g : DomPoint s → τ.denote}
    (hfg : f =ᶠ[nhds x₀] g) (hf : ValSound cfg p s τ x₀ v f) :
    ValSound cfg p s τ x₀ v g := by
  induction τ generalizing s with
  | unit => trivial
  | real =>
      cases s with
      | nil => exact soundAt_congr hfg hf
      | cons _ _ =>
          exact ⟨soundAt_congr hfg hf.1, fun hsm => localContDiff_congr hfg.symm (hf.2 hsm)⟩
  | sbool =>
      cases s with
      | nil => exact soundAt_congr hfg hf
      | cons _ _ =>
          exact ⟨soundAt_congr hfg hf.1, fun hsm => localContDiff_congr hfg.symm (hf.2 hsm)⟩
  | int => exact hfg.symm.trans hf
  | bool => exact hfg.symm.trans hf
  | prod α β iha ihb =>
      refine ⟨iha (hfg.mono fun _ h => congrArg Prod.fst h) hf.1,
              ihb (hfg.mono fun _ h => congrArg Prod.snd h) hf.2⟩
  | fn α β _ ihb =>
      intro ext y₀ a arg hdrop ha
      have hf' := hf ext y₀ a arg hdrop ha
      have hdrop_cont : ContinuousAt (DomPoint.dropPrefix ext s) y₀ :=
        (continuous_dropPrefix ext s).continuousAt
      have hev_drop : (fun y => f (DomPoint.dropPrefix ext s y)) =ᶠ[nhds y₀]
          (fun y => g (DomPoint.dropPrefix ext s y)) := by
        have hp : f =ᶠ[nhds (DomPoint.dropPrefix ext s y₀)] g := by
          rw [hdrop]
          exact hfg
        exact hdrop_cont.eventually hp
      exact ihb (hev_drop.mono fun y h => congrFun h (arg y)) hf'

private theorem valSound_castShape {cfg : EvalConfig} {p : Nat} {s₁ s₂ : Shape} (h : s₁ = s₂)
    {τ : STy} {x₀ : DomPoint s₂} {v : Val cfg s₁ τ} {f : DomPoint s₂ → τ.denote}
    (hv : ValSound cfg p s₁ τ (h.symm ▸ x₀) v (fun y => f (h ▸ y))) :
    ValSound cfg p s₂ τ x₀ (Val.castShape h v) f := by
  cases h
  exact hv

theorem valSound_liftPrefix {cfg : EvalConfig} {p : Nat} (ext s : Shape) {τ : STy}
    {x₀ : DomPoint (ext ++ s)} {v : Val cfg s τ} {f : DomPoint s → τ.denote}
    (hv : ValSound cfg p s τ (DomPoint.dropPrefix ext s x₀) v f) :
    ValSound cfg p (ext ++ s) τ x₀ (Val.liftPrefix ext s v)
      (fun y => f (DomPoint.dropPrefix ext s y)) := by
  induction τ with
  | unit => trivial
  | real =>
      refine valSound_of_real_ext cfg p (ext ++ s) (soundAt_liftPrefix ext s hv.soundAt_real) ?_
      intro hsm
      exact localContDiff_dropPrefix ext s
        (hv.contDiffOn_of_real (isFullySmooth_liftPrefix ext s v hsm))
  | sbool =>
      refine valSound_of_sbool_ext cfg p (ext ++ s) (soundAt_liftPrefix ext s hv.soundAt_sbool) ?_
      intro hsm
      exact localContDiff_dropPrefix ext s
        (hv.contDiffOn_of_sbool (isFullySmooth_liftPrefix ext s v hsm))
  | int =>
      have hcont : ContinuousAt (DomPoint.dropPrefix ext s) x₀ :=
        (continuous_dropPrefix ext s).continuousAt
      exact hcont.eventually hv
  | bool =>
      have hcont : ContinuousAt (DomPoint.dropPrefix ext s) x₀ :=
        (continuous_dropPrefix ext s).continuousAt
      exact hcont.eventually hv
  | prod α β iha ihb =>
      rcases v with ⟨va, vb⟩
      exact ⟨iha hv.1, ihb hv.2⟩
  | fn α β _ _ =>
      intro ext' y₀ arg g hdrop harg
      have hassoc : (ext' ++ ext) ++ s = ext' ++ (ext ++ s) := List.append_assoc ext' ext s
      have hdrop_assoc :
          DomPoint.dropPrefix (ext' ++ ext) s (hassoc.symm ▸ y₀) =
            DomPoint.dropPrefix ext s x₀ := by
        rw [dropPrefix_append_assoc ext' ext s y₀, hdrop]
      have harg' : ValSound cfg p ((ext' ++ ext) ++ s) α (hassoc.symm ▸ y₀)
          (Val.castShape hassoc.symm arg) (fun y => g (hassoc ▸ y)) := by
        refine valSound_castShape hassoc.symm ?_
        have heq_y0 : hassoc.symm.symm ▸ (hassoc.symm ▸ y₀) = y₀ :=
          domPoint_cast_cancel_l hassoc y₀
        have heq_fn : (fun y => g (hassoc ▸ (hassoc.symm ▸ y))) = g := by
          funext y
          rw [domPoint_cast_cancel_l hassoc y]
        simpa [heq_y0, heq_fn] using harg
      have hres := hv (ext' ++ ext) (hassoc.symm ▸ y₀)
        (Val.castShape hassoc.symm arg) (fun y => g (hassoc ▸ y)) hdrop_assoc harg'
      refine valSound_castShape hassoc ?_
      have heq_fn :
          (fun y : DomPoint ((ext' ++ ext) ++ s) =>
            (f (DomPoint.dropPrefix ext s (DomPoint.dropPrefix ext' (ext ++ s) (hassoc ▸ y))))
              (g (hassoc ▸ y))) =
            (fun y => (f (DomPoint.dropPrefix (ext' ++ ext) s y)) (g (hassoc ▸ y))) := by
        funext y
        have hdp := dropPrefix_append_assoc ext' ext s (hassoc ▸ y)
        have heq_y : (hassoc.symm ▸ (hassoc ▸ y)) = y :=
          domPoint_cast_cancel_r hassoc y
        rw [heq_y] at hdp
        rw [hdp]
      simpa [heq_fn] using hres

theorem envSound_liftPrefix {cfg : EvalConfig} {p : Nat} (ext s : Shape)
    {Γ : List STy} {x₀ : DomPoint (ext ++ s)} {y₀ : DomPoint s}
    (hdrop : DomPoint.dropPrefix ext s x₀ = y₀)
    {env : EvalEnv cfg s Γ} {envDen : DomPoint s → DenoteEnv Γ}
    (henv : EnvSound cfg p s y₀ env envDen) :
    EnvSound cfg p (ext ++ s) x₀ (env.liftPrefix ext s)
      (fun y => envDen (DomPoint.dropPrefix ext s y)) := by
  intro σ m
  rw [EvalEnv.lookup_liftPrefix]
  subst hdrop
  exact valSound_liftPrefix ext s (henv m)

theorem envSound_wk {cfg : EvalConfig} {p : Nat} {s : Shape} {x₀ : DomPoint s}
    {Γ Δ : List STy} (w : Wk Γ Δ) {env : EvalEnv cfg s Δ} {envDen : DomPoint s → DenoteEnv Δ}
    (henv : EnvSound cfg p s x₀ env envDen) :
    EnvSound cfg p s x₀ (env.wk w) (fun y => (envDen y).wk w) := by
  intro σ m
  rw [← EvalEnv.lookup_wk w m env]
  have hden : (fun y => ((envDen y).wk w).lookup m) =
      (fun y => (envDen y).lookup (Member.wk w m)) := by
    funext y
    exact (DenoteEnv.lookup_wk w m (envDen y)).symm
  rw [hden]
  exact henv (Member.wk w m)

/-! ### 6. Pure Fragment and Regularity Predicate (`IsPureTerm`, `TermRegular`) -/

/-- Decidable check identifying terms free of compact/root global primitives.
    All pure/elementary/higher-order-derivative/unbounded-expectation terms satisfy
    `TermRegular = True` unconditionally. -/
def IsPureTerm : {Γ : List STy} → {τ : STy} → Term Γ τ → Bool
  | _, _, .var _ => true
  | _, _, .lam body => IsPureTerm body
  | _, _, .app f a => IsPureTerm f && IsPureTerm a
  | _, _, .letE e body => IsPureTerm e && IsPureTerm body
  | _, _, .unitLit => true
  | _, _, .pair a b => IsPureTerm a && IsPureTerm b
  | _, _, .fst p => IsPureTerm p
  | _, _, .snd p => IsPureTerm p
  | _, _, .ratLit _ => true
  | _, _, .pi => true
  | _, _, .intLit _ => true
  | _, _, .intToReal e => IsPureTerm e
  | _, _, .intAdd a b => IsPureTerm a && IsPureTerm b
  | _, _, .intSub a b => IsPureTerm a && IsPureTerm b
  | _, _, .intMul a b => IsPureTerm a && IsPureTerm b
  | _, _, .intLe a b => IsPureTerm a && IsPureTerm b
  | _, _, .intEq a b => IsPureTerm a && IsPureTerm b
  | _, _, .boolLit _ => true
  | _, _, .ifBool c t e => IsPureTerm c && IsPureTerm t && IsPureTerm e
  | _, _, .natRec _ z step => IsPureTerm z && IsPureTerm step
  | _, _, .unaryOp _ e => IsPureTerm e
  | _, _, .binaryOp _ a b => IsPureTerm a && IsPureTerm b
  | _, _, .powNat _ e => IsPureTerm e
  | _, _, .sboolLit _ => true
  | _, _, .ltReal a b => IsPureTerm a && IsPureTerm b
  | _, _, .gtReal a b => IsPureTerm a && IsPureTerm b
  | _, _, .sNot x => IsPureTerm x
  | _, _, .sAnd a b => IsPureTerm a && IsPureTerm b
  | _, _, .sOr a b => IsPureTerm a && IsPureTerm b
  | _, _, .deriv f x => IsPureTerm f && IsPureTerm x
  | _, _, .nthDeriv _ f x => IsPureTerm f && IsPureTerm x
  | _, _, .gaussianIntegral f => IsPureTerm f
  | _, _, .gammaExpectation α f => IsPureTerm α && IsPureTerm f
  | _, _, .poissonExpectation rate f => IsPureTerm rate && IsPureTerm f
  | _, _, _ => false

/-- Parametric smoothness condition required when `evalIntegral01Raw` runs smoothly:
    at `s = []` only `ContinuousOn` on `A`; at `s = d :: ds` local `ContDiffOn ℝ ∞` on
    an open product `U_x ×ˢ U` covering `A × {y₀}`. -/
abbrev IntegralSmoothCond : (s : Shape) → (ℝ × DomPoint s → ℝ) → Set ℝ → DomPoint s → Prop
  | [], f, A, () => ContinuousOn (fun x => f (x, ())) A
  | d :: ds, f, A, y₀ =>
      ∃ U_x : Set ℝ, ∃ U : Set (DomPoint (d :: ds)),
        IsOpen U_x ∧ A ⊆ U_x ∧
        U ∈ @nhds (DomPoint (d :: ds)) (instTopologicalSpaceDomPoint (d :: ds)) y₀ ∧
        ContDiffOn ℝ ∞ f (U_x ×ˢ U)

private theorem paramSmoothOn_of_integralSmoothCond {s : Shape} {f : ℝ × DomPoint s → ℝ}
    {A : Set ℝ} {y₀ : DomPoint s} (h : IntegralSmoothCond s f A y₀) :
    Smooth.Integral.ParamSmoothOn s f A y₀ := by
  cases s with
  | nil => cases y₀; exact h
  | cons _ _ =>
      rcases h with ⟨_, _, _, hAx, hU, hcd⟩
      exact Smooth.Integral.paramSmoothOn_of_contDiffOn hU (hcd.mono (Set.prod_mono_left hAx))

private theorem paramTaylorSmoothOn_of_integralSmoothCond (n : Nat) {s : Shape}
    {f : ℝ × DomPoint s → ℝ} {A : Set ℝ} {y₀ : DomPoint s} (h : IntegralSmoothCond s f A y₀) :
    Smooth.Integral.ParamTaylorSmoothOn n s f A y₀ := by
  cases s with
  | nil => cases y₀; exact h
  | cons _ _ =>
      rcases h with ⟨U_x, _, hUx, hAx, hU, hcd⟩
      exact Smooth.Integral.paramTaylorSmoothOn_of_contDiffOn hUx hAx hU hcd

private theorem localContDiff_integral01_of_integralSmoothCond {d : Nat} {ds : Shape}
    {f : ℝ × DomPoint (d :: ds) → ℝ} {y₀ : DomPoint (d :: ds)}
    (h : IntegralSmoothCond (d :: ds) f (Set.Icc (0 : ℝ) 1) y₀) :
    LocalContDiff (d :: ds) y₀ (fun y => ∫ x in (0 : ℝ)..1, f (x, y)) := by
  rcases h with ⟨_, U, _, h01, hU, hcd⟩
  rw [← topologicalSpace_domPoint_eq (d :: ds)] at hU
  obtain ⟨V, hVsub, hVopen, hyV⟩ :=
    (@mem_nhds_iff (DomPoint (d :: ds)) (NormTop (d :: ds)) y₀ U).mp hU
  have hcd_swap : ContDiffOn ℝ ∞
      (Function.uncurry fun (y : DomPoint (d :: ds)) (x : ℝ) => f (x, y))
      (V ×ˢ Set.uIcc (0 : ℝ) 1) := by
    refine hcd.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn ?_
    rintro ⟨y, x⟩ ⟨hy, hx⟩
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact ⟨h01 hx, hVsub hy⟩
  have hint := ContDiffOn.parametric_intervalIntegral (μ := volume) (n := (⊤ : ℕ∞)) hVopen hcd_swap
  exact localContDiff_of_open hVopen hyV hint

/-- Domain restriction on a function's real argument. `none` means every sound argument. -/
def DomGuard : Option (Set ℝ) → (α : STy) → α.denote → Prop
  | some A, .real, v => v ∈ A
  | _, _, _ => True

/-- Soundness of a function on arguments whose value lies in `A`. Non-function types and
    non-real arguments keep the ordinary relation. -/
def RestrictedSound (cfg : EvalConfig) (p : Nat) (A : Set ℝ) :
    (s : Shape) → (τ : STy) → DomPoint s → Val cfg s τ → (DomPoint s → τ.denote) → Prop
  | s, .fn .real β, x₀, vf, f =>
      ∀ (ext : Shape) (y₀ : DomPoint (ext ++ s))
        (a : Val cfg (ext ++ s) .real) (g : DomPoint (ext ++ s) → ℝ),
        DomPoint.dropPrefix ext s y₀ = x₀ →
        ValSound cfg p (ext ++ s) .real y₀ a g →
        g y₀ ∈ A →
        ValSound cfg p (ext ++ s) β y₀ (vf ext a)
          (fun y => (f (DomPoint.dropPrefix ext s y)) (g y))
  | s, τ, x₀, v, f => ValSound cfg p s τ x₀ v f

/-- `ValSound`, optionally restricted to a domain for a function's real argument. -/
def ValSoundOn (cfg : EvalConfig) (p : Nat) :
    Option (Set ℝ) → (s : Shape) → (τ : STy) → DomPoint s → Val cfg s τ →
      (DomPoint s → τ.denote) → Prop
  | none, s, τ, x₀, v, f => ValSound cfg p s τ x₀ v f
  | some A, s, τ, x₀, v, f => RestrictedSound cfg p A s τ x₀ v f

theorem ValSoundOn.toValSound {cfg : EvalConfig} {p : Nat} {s : Shape} {τ : STy}
    {x₀ : DomPoint s} {v : Val cfg s τ} {f : DomPoint s → τ.denote}
    (h : ValSoundOn cfg p none s τ x₀ v f) : ValSound cfg p s τ x₀ v f := h

theorem ValSoundOn.of_valSound {cfg : EvalConfig} {p : Nat} {dom : Option (Set ℝ)} {s : Shape}
    {τ : STy} {x₀ : DomPoint s} {v : Val cfg s τ} {f : DomPoint s → τ.denote}
    (h : ValSound cfg p s τ x₀ v f) : ValSoundOn cfg p dom s τ x₀ v f := by
  cases dom with
  | none => exact h
  | some A =>
      cases τ with
      | fn α β =>
          cases α with
          | real =>
              intro ext y₀ a g hdrop ha _
              exact h ext y₀ a g hdrop ha
          | _ => exact h
      | _ => exact h

/-- Structural regularity side-condition predicate indexed by evaluation environment. -/
def TermRegularOn (cfg : EvalConfig) (s : Shape) (x₀ : DomPoint s) (dom : Option (Set ℝ)) :
    {Γ : List STy} → {τ : STy} → Term Γ τ → EvalEnv cfg s Γ → (DomPoint s → DenoteEnv Γ) → Prop
  | _, _, .var _, _, _ => True
  | _, _, .lam body, env, envDen =>
      ∀ (ext : Shape) (y₀ : DomPoint (ext ++ s))
        (varg : Val cfg (ext ++ s) _) (argDen : DomPoint (ext ++ s) → _),
        DomPoint.dropPrefix ext s y₀ = x₀ →
        ValSound cfg cfg.prec (ext ++ s) _ y₀ varg argDen →
        DomGuard dom _ (argDen y₀) →
        TermRegularOn cfg (ext ++ s) y₀ none body (.cons varg (env.liftPrefix ext s))
          (fun y => .cons (argDen y) (envDen (DomPoint.dropPrefix ext s y)))
  | _, _, .app f a, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧ TermRegularOn cfg s x₀ none a env envDen
  | _, _, .letE e body, env, envDen =>
      TermRegularOn cfg s x₀ none e env envDen ∧
      TermRegularOn cfg s x₀ none body (.cons (eval cfg s e env) env)
        (fun y => .cons (e.denote (envDen y)) (envDen y))
  | _, _, .unitLit, _, _ => True
  | _, _, .pair a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .fst p, env, envDen => TermRegularOn cfg s x₀ none p env envDen
  | _, _, .snd p, env, envDen => TermRegularOn cfg s x₀ none p env envDen
  | _, _, .ratLit _, _, _ => True
  | _, _, .pi, _, _ => True
  | _, _, .intLit _, _, _ => True
  | _, _, .intToReal e, env, envDen => TermRegularOn cfg s x₀ none e env envDen
  | _, _, .intAdd a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .intSub a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .intMul a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .intLe a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .intEq a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .boolLit _, _, _ => True
  | _, _, .ifBool c t e, env, envDen =>
      TermRegularOn cfg s x₀ none c env envDen ∧
      if eval cfg s c env then TermRegularOn cfg s x₀ none t env envDen
      else TermRegularOn cfg s x₀ none e env envDen
  | _, _, .natRec _ z step, env, envDen =>
      TermRegularOn cfg s x₀ none z env envDen ∧ TermRegularOn cfg s x₀ none step env envDen
  | _, _, .unaryOp _ e, env, envDen => TermRegularOn cfg s x₀ none e env envDen
  | _, _, .binaryOp _ a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .powNat _ e, env, envDen => TermRegularOn cfg s x₀ none e env envDen
  | _, _, .sboolLit _, _, _ => True
  | _, _, .ltReal a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .gtReal a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .sNot x, env, envDen => TermRegularOn cfg s x₀ none x env envDen
  | _, _, .sAnd a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .sOr a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .deriv f x, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧ TermRegularOn cfg s x₀ none x env envDen
  | _, _, .nthDeriv _ f x, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧ TermRegularOn cfg s x₀ none x env envDen
  | _, _, .integral01 f, env, envDen =>
      TermRegularOn cfg s x₀ (some (Set.Icc (0 : ℝ) 1)) f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1) ∧
      (Carrier.isFullySmooth s (evalIntegral01Raw cfg s (eval cfg s f env)) = true →
        IntegralSmoothCond s
          (fun q : ℝ × DomPoint s => (f.denote (envDen q.2)) q.1) (Set.Icc (0 : ℝ) 1) x₀)
  | _, _, .max01 f, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)
  | _, _, .min01 f, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)
  | _, _, .argmax01 f, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)
  | _, _, .argmin01 f, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)
  | _, _, .forall01 p, env, envDen =>
      TermRegularOn cfg s x₀ none p env envDen ∧
      ContinuousOn (fun t => (p.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)
  | _, _, .exists01 p, env, envDen =>
      TermRegularOn cfg s x₀ none p env envDen ∧
      ContinuousOn (fun t => (p.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)
  | _, _, .cutRoot f, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1) ∧
      DifferentiableOn ℝ (fun t => (f.denote (envDen x₀)) t) (Set.Ioo (0 : ℝ) 1) ∧
      (MonotoneOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1) ∨
       AntitoneOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)) ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, (f.denote (envDen x₀)) t ≤ 0
  | _, _, .firstRoot f, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1) ∧
      DifferentiableOn ℝ (fun t => (f.denote (envDen x₀)) t) (Set.Ioo (0 : ℝ) 1) ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, (f.denote (envDen x₀)) t ≤ 0
  | _, _, .gaussianIntegral f, env, envDen => TermRegularOn cfg s x₀ none f env envDen
  | _, _, .gammaExpectation α f, env, envDen =>
      TermRegularOn cfg s x₀ none α env envDen ∧ TermRegularOn cfg s x₀ none f env envDen
  | _, _, .poissonExpectation rate f, env, envDen =>
      TermRegularOn cfg s x₀ none rate env envDen ∧ TermRegularOn cfg s x₀ none f env envDen

/-- Regularity for every sound argument. -/
abbrev TermRegularWith (cfg : EvalConfig) (s : Shape) (x₀ : DomPoint s) {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ) : Prop :=
  TermRegularOn cfg s x₀ none t env envDen

/-- Regularity for every argument implies regularity on any restricted domain. -/
theorem TermRegularOn.of_with {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {dom : Option (Set ℝ)} {Γ : List STy} {τ : STy} {t : Term Γ τ}
    {env : EvalEnv cfg s Γ} {envDen : DomPoint s → DenoteEnv Γ}
    (h : TermRegularWith cfg s x₀ t env envDen) : TermRegularOn cfg s x₀ dom t env envDen := by
  cases t with
  | lam body =>
      intro ext y₀ varg argDen hdrop hv _
      exact h ext y₀ varg argDen hdrop hv trivial
  | _ => exact h

theorem termRegularWith_of_isPureTerm {cfg : EvalConfig} {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (hpure : IsPureTerm t = true) :
    ∀ (s : Shape) (x₀ : DomPoint s) (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ),
      TermRegularWith cfg s x₀ t env envDen := by
  induction t with
  | var _ => intros; trivial
  | lam body ih =>
      intro s x₀ env envDen ext y₀ varg argDen _ _ _
      exact ih hpure (ext ++ s) y₀ _ _
  | app f a ihf iha =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨ihf hpure.1 s x₀ env envDen, iha hpure.2 s x₀ env envDen⟩
  | letE e body ihe ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨ihe hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ _ _⟩
  | unitLit => intros; trivial
  | pair a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | fst p ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | snd p ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | ratLit _ => intros; trivial
  | pi => intros; trivial
  | intLit _ => intros; trivial
  | intToReal e ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | intAdd a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | intSub a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | intMul a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | intLe a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | intEq a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | boolLit _ => intros; trivial
  | ifBool c t e ihc iht ihe =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      refine ⟨ihc hpure.1.1 s x₀ env envDen, ?_⟩
      by_cases hcond : eval cfg s c env = true
      · simp only [hcond, ↓reduceIte]
        exact iht hpure.1.2 s x₀ env envDen
      · have hcond' : eval cfg s c env = false := Bool.eq_false_iff.mpr hcond
        simp only [hcond', Bool.false_eq_true, ↓reduceIte]
        exact ihe hpure.2 s x₀ env envDen
  | natRec _ z step ihz ihs =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨ihz hpure.1 s x₀ env envDen, ihs hpure.2 s x₀ env envDen⟩
  | unaryOp _ e ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | binaryOp _ a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | powNat _ e ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | sboolLit _ => intros; trivial
  | ltReal a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | gtReal a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | sNot x ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | sAnd a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | sOr a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | deriv f x ihf ihx =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨ihf hpure.1 s x₀ env envDen, ihx hpure.2 s x₀ env envDen⟩
  | nthDeriv _ f x ihf ihx =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨ihf hpure.1 s x₀ env envDen, ihx hpure.2 s x₀ env envDen⟩
  | integral01 _ => simp [IsPureTerm] at hpure
  | max01 _ => simp [IsPureTerm] at hpure
  | min01 _ => simp [IsPureTerm] at hpure
  | argmax01 _ => simp [IsPureTerm] at hpure
  | argmin01 _ => simp [IsPureTerm] at hpure
  | forall01 _ => simp [IsPureTerm] at hpure
  | exists01 _ => simp [IsPureTerm] at hpure
  | cutRoot _ => simp [IsPureTerm] at hpure
  | firstRoot _ => simp [IsPureTerm] at hpure
  | gaussianIntegral f ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | gammaExpectation α f iha ihf =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihf hpure.2 s x₀ env envDen⟩
  | poissonExpectation rate f ihr ihf =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨ihr hpure.1 s x₀ env envDen, ihf hpure.2 s x₀ env envDen⟩

/-- Clean term-level regularity predicate: identically `True` (`trivial`) for all pure terms
    (`IsPureTerm t = true`), and records minimal Mathlib conditions on global primitives. -/
def TermRegular (cfg : EvalConfig) (s : Shape) {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (envDen : DomPoint s → DenoteEnv Γ) : Prop :=
  if IsPureTerm t then True
  else ∀ (x₀ : DomPoint s) (env : EvalEnv cfg s Γ),
    EnvSound cfg cfg.prec s x₀ env envDen →
    TermRegularWith cfg s x₀ t env envDen

theorem termRegular_of_isPureTerm {cfg : EvalConfig} {s : Shape} {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (hpure : IsPureTerm t = true) (envDen : DomPoint s → DenoteEnv Γ) :
    TermRegular cfg s t envDen := by
  simp [TermRegular, hpure]

theorem termRegularWith_of_termRegular {cfg : EvalConfig} {s : Shape} {Γ : List STy} {τ : STy}
    {t : Term Γ τ} {x₀ : DomPoint s} {env : EvalEnv cfg s Γ} {envDen : DomPoint s → DenoteEnv Γ}
    (henv : EnvSound cfg cfg.prec s x₀ env envDen)
    (hreg : TermRegular cfg s t envDen) :
    TermRegularWith cfg s x₀ t env envDen := by
  unfold TermRegular at hreg
  by_cases hp : IsPureTerm t = true
  · exact termRegularWith_of_isPureTerm t hp s x₀ env envDen
  · have hpf : IsPureTerm t = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hreg
    exact hreg x₀ env henv

/-! ### 7. Proof Helpers for Calculus, Quadrature, Optimization, Roots, and Probability -/

private theorem soundAt_eval1DAtWork {cfg : EvalConfig} {s : Shape}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {fDen : DomPoint s → ℝ → ℝ} {y₀ : DomPoint s}
    (hvf : ValSound cfg cfg.prec s (.fn .real .real) y₀ vf fDen) :
    ∀ d (I : SInterval) (x : ℝ), SInterval.mem (cfg.prec + 32) x I →
      SoundAt (cfg.prec + 32) [d] (eval1DAtWork s vf d (Carrier.varBox (cfg.prec + 32) d I))
        (x, ()) (fun q => fDen y₀ q.1) := by
  intro d I x hx
  have hvb := Carrier.soundAt_varBox (p := cfg.prec + 32) (ds := ([] : Shape)) d (y₀ := ()) hx
  have hcoarsen := soundAt_coarsen (p := cfg.prec) (k := 32) hvb
  have hlt := soundAt_liftTail (s := s) (y₀ := y₀) hcoarsen
  have harg : ValSound cfg cfg.prec ([d] ++ s) .real (x, y₀)
      (Carrier.liftTail d s (Carrier.coarsen 32 [d] (Carrier.varBox (cfg.prec + 32) d I)))
      (fun (t, _) => t) := by
    refine ⟨hlt, fun _ => ?_⟩
    exact localContDiff_of_open (@isOpen_univ _ (NormTop ([d] ++ s))) trivial
      (contDiff_fst.contDiffOn.congr (by rintro ⟨_, _⟩ _; rfl))
  have hdrop : DomPoint.dropPrefix [d] s (x, y₀) = y₀ := rfl
  have hres := hvf [d] (x, y₀) _ (fun (t, _) => t) hdrop harg
  have hcol := soundAt_collapseTail hres.1
  have hsh := soundAt_shiftLeft (k := 32) hcol
  simpa [eval1DAtWork, DomPoint.dropPrefix] using hsh

private theorem nonneg_polyGrowth_of_nonneg_deriv_bound {d : Nat} {f : ℝ → ℝ} {M : ℝ}
    (hcd : ∀ t : ℝ, 0 ≤ t → ContDiffAt ℝ d f t)
    (hM : ∀ t : ℝ, 0 ≤ t → |iteratedDeriv d f t| ≤ M)
    (x : ℝ) (hx : 0 ≤ x) :
    |f x| ≤ ((∑ k ∈ Finset.range d, |taylorCoeff k f 0|) + M / (d.factorial : ℝ)) * (1 + x) ^ d := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
  cases d with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial_zero, Nat.cast_one,
        div_one, pow_zero, mul_one]
      simpa [iteratedDeriv_zero] using hM x hx
  | succ m =>
      have h1x : (1 : ℝ) ≤ 1 + x := le_add_of_nonneg_right hx
      have hpow_le : ∀ k : Nat, k ≤ m + 1 → x ^ k ≤ (1 + x) ^ (m + 1) := fun k hk =>
        (pow_le_pow_left₀ hx (by linarith : x ≤ 1 + x) k).trans
          (pow_le_pow_right₀ h1x hk)
      by_cases hx0 : x = 0
      · subst hx0
        have hzero : f 0 = taylorCoeff 0 f 0 := (taylorCoeff_zero f 0).symm
        have hle_sum : |f 0| ≤ ∑ k ∈ Finset.range (m + 1), |taylorCoeff k f 0| := by
          rw [Finset.sum_range_succ']
          have hnn : 0 ≤ ∑ k ∈ Finset.range m, |taylorCoeff (k + 1) f 0| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          rw [hzero]
          linarith
        have htail_nn : 0 ≤ M / ((m + 1).factorial : ℝ) := by positivity
        simpa using le_add_of_le_of_nonneg hle_sum htail_nn
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hcd_uicc : ContDiffOn ℝ (m + 1) f (Set.uIcc 0 x) := fun t ht => by
          rw [Set.uIcc_of_le hx] at ht
          exact (hcd t ht.1).contDiffWithinAt
        let P : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (m + 1), taylorCoeff k f 0 * t ^ k
        have hP_eq : P x = taylorWithinEval f m (Set.uIcc 0 x) 0 x := by
          rw [taylor_within_apply]
          simp only [P]
          apply Finset.sum_congr rfl
          intro k hk
          have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hu : UniqueDiffOn ℝ (Set.uIcc 0 x) := uniqueDiffOn_uIcc (Ne.symm hx0)
          have hcd_0 : ContDiffAt ℝ k f 0 :=
            (hcd 0 le_rfl).of_le (by exact_mod_cast Nat.le_succ_of_le hk_le)
          have hiter : iteratedDerivWithin k f (Set.uIcc 0 x) 0 = iteratedDeriv k f 0 := by
            rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
              iteratedFDerivWithin_eq_iteratedFDeriv hu hcd_0 Set.left_mem_uIcc]
          rw [hiter, smul_eq_mul, sub_zero, taylorCoeff, div_eq_inv_mul]
          ring
        obtain ⟨ξ, hξ_ioo, hlag⟩ :=
          taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm hx0) hcd_uicc
        have hξ_nn : 0 ≤ ξ := by
          have hξ_icc := Set.Ioo_subset_Icc_self hξ_ioo
          exact (le_min le_rfl hx).trans hξ_icc.1
        have hfx : f x = P x + (iteratedDeriv (m + 1) f ξ / ((m + 1).factorial : ℝ)) * x ^ (m + 1) := by
          simp only [sub_zero] at hlag
          have hlag' : f x - P x =
              (iteratedDeriv (m + 1) f ξ / ((m + 1).factorial : ℝ)) * x ^ (m + 1) := by
            rw [hP_eq, div_mul_eq_mul_div]
            exact hlag
          exact (eq_add_of_sub_eq hlag').trans (add_comm _ _)
        have habs : |f x| ≤ (∑ k ∈ Finset.range (m + 1), |taylorCoeff k f 0| * x ^ k) +
            (M / ((m + 1).factorial : ℝ)) * x ^ (m + 1) := by
          rw [hfx]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul, abs_of_nonneg (pow_nonneg hx k)]
          · rw [abs_mul, abs_div, Nat.abs_cast, abs_of_nonneg (pow_nonneg hx (m + 1))]
            gcongr
            exact hM ξ hξ_nn
        have hsum_bd : (∑ k ∈ Finset.range (m + 1), |taylorCoeff k f 0| * x ^ k) ≤
            (∑ k ∈ Finset.range (m + 1), |taylorCoeff k f 0|) * (1 + x) ^ (m + 1) := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro k hk
          have hk_le : k ≤ m + 1 := (Finset.mem_range.mp hk).le
          exact mul_le_mul_of_nonneg_left (hpow_le k hk_le) (abs_nonneg _)
        have htail_bd : (M / ((m + 1).factorial : ℝ)) * x ^ (m + 1) ≤
            (M / ((m + 1).factorial : ℝ)) * (1 + x) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left (hpow_le (m + 1) le_rfl) (by positivity)
        calc |f x|
            ≤ (∑ k ∈ Finset.range (m + 1), |taylorCoeff k f 0|) * (1 + x) ^ (m + 1) +
                (M / ((m + 1).factorial : ℝ)) * (1 + x) ^ (m + 1) :=
              habs.trans (add_le_add hsum_bd htail_bd)
          _ = ((∑ k ∈ Finset.range (m + 1), |taylorCoeff k f 0|) + M / ((m + 1).factorial : ℝ)) *
                (1 + x) ^ (m + 1) := by ring

private theorem tryPolyGrowthDeg_sound {pWork d : Nat} {f : ℝ → ℝ}
    {eval1D : (k : Nat) → Carrier [k] → Carrier [k]}
    (heval : ∀ k (I : SInterval) (x : ℝ), SInterval.mem pWork x I →
      SoundAt pWork [k] (eval1D k (Carrier.varBox pWork k I)) (x, ()) (fun q => f q.1))
    {cI : SInterval} {m : Nat}
    (hres : tryPolyGrowthDeg pWork d eval1D = some (cI, m)) :
    ∃ C : ℝ, SInterval.mem pWork C cI ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * (1 + x) ^ m := by
  unfold tryPolyGrowthDeg at hres
  dsimp only at hres
  set jNonneg := eval1D d (Carrier.varBox pWork d SInterval.nonnegRay)
  by_cases hsm : jNonneg.smooth = true
  · simp only [hsm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
    set dN := Carrier.extractDeriv pWork d jNonneg
    set absDN := SInterval.abs dN
    by_cases hbd : absDN.isBounded = true
    · simp only [hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
      have hmem_nonneg : ∀ t : ℝ, 0 ≤ t → SInterval.mem pWork t SInterval.nonnegRay := fun t ht =>
        ⟨by simp [SInterval.nonnegRay, BinaryGrid.value_zero]; exact_mod_cast ht, by simp [SInterval.nonnegRay]⟩
      have hcd : ∀ t : ℝ, 0 ≤ t → ContDiffAt ℝ d f t := fun t ht =>
        ((heval d SInterval.nonnegRay t (hmem_nonneg t ht)).2 hsm).2.1.self_of_nhds
      have hdN_mem : ∀ t : ℝ, 0 ≤ t → SInterval.mem pWork |iteratedDeriv d f t| absDN := fun t ht =>
        SInterval.mem_abs (Carrier.soundAt_extractDeriv (heval d SInterval.nonnegRay t (hmem_nonneg t ht)))
      rcases habs_eq : absDN with ⟨alo, ahi⟩
      cases ahi with
      | negInf =>
          have := (hdN_mem 0 le_rfl).2
          rw [habs_eq] at this
          simp at this
      | posInf =>
          simp [SInterval.isBounded, habs_eq] at hbd
      | finite mhi =>
          set M : ℝ := BinaryGrid.value pWork mhi
          have hM_mem : SInterval.mem pWork M absDN := by
            have h0 := hdN_mem 0 le_rfl
            rw [habs_eq] at h0 ⊢
            refine ⟨h0.1.trans h0.2, le_rfl⟩
          have hM : ∀ t : ℝ, 0 ≤ t → |iteratedDeriv d f t| ≤ M := fun t ht => by
            have := (hdN_mem t ht).2
            rw [habs_eq, EBound.toEReal_finite, EReal.coe_le_coe_iff] at this
            exact this
          have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
          cases d with
          | zero =>
              dsimp only at hres
              split at hres
              · simp only [Option.some.injEq, Prod.mk.injEq] at hres
                rcases hres with ⟨rfl, rfl⟩
                refine ⟨M, SInterval.mem_join hM_mem (hmem_nonneg M hM_nn), fun x hx => ?_⟩
                simpa [iteratedDeriv_zero] using hM x hx
              · simp at hres
          | succ d' =>
              dsimp only at hres
              set j0 := eval1D (d' + 1) (Carrier.varBox pWork (d' + 1) SInterval.zero)
              by_cases hsm0 : j0.smooth = true
              · simp only [hsm0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
                split at hres
                · simp only [Option.some.injEq, Prod.mk.injEq] at hres
                  rcases hres with ⟨rfl, rfl⟩
                  have hj0_mem : ∀ (k : Nat) (hk : k < d' + 1),
                      SInterval.mem pWork |taylorCoeff k f 0|
                        (SInterval.abs (j0.get ⟨k, by omega⟩)) := fun k hk => by
                    have hzero : SInterval.mem pWork 0 SInterval.zero := by simp [SInterval.mem_zero_iff]
                    have hc := ((heval (d' + 1) SInterval.zero 0 hzero).2 hsm0).2.2 ⟨k, by omega⟩
                    exact SInterval.mem_abs hc
                  have hsum_mem : ∀ r : Nat, r ≤ d' + 1 →
                      SInterval.mem pWork (∑ k ∈ Finset.range r, |taylorCoeff k f 0|)
                        ((List.range r).foldl (fun acc k =>
                          if hk : k < d' + 1 then
                            SInterval.add acc (SInterval.abs (j0.get ⟨k, by omega⟩))
                          else acc) SInterval.zero) := by
                    intro r hr
                    induction r with
                    | zero => simp [SInterval.mem_zero_iff]
                    | succ r ihr =>
                        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                          Finset.sum_range_succ]
                        have hlt : r < d' + 1 := hr
                        simp only [hlt, ↓reduceDIte]
                        exact SInterval.mem_add (ihr (Nat.le_of_succ_le hr)) (hj0_mem r hlt)
                  have htail_mem : SInterval.mem pWork (M / ((d' + 1).factorial : ℝ))
                      (SInterval.div pWork absDN (SInterval.ofInt pWork ((d' + 1).factorial : Int))) :=
                    SInterval.mem_div hM_mem (by simpa using SInterval.mem_ofInt pWork ((d' + 1).factorial : Int))
                  set C := (∑ k ∈ Finset.range (d' + 1), |taylorCoeff k f 0|) +
                    M / ((d' + 1).factorial : ℝ)
                  have hC_nn : 0 ≤ C := add_nonneg
                    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
                  have hraw_mem : SInterval.mem pWork C _ :=
                    SInterval.mem_add (hsum_mem (d' + 1) le_rfl) htail_mem
                  refine ⟨C, SInterval.mem_join hraw_mem (hmem_nonneg C hC_nn), fun x hx => ?_⟩
                  exact nonneg_polyGrowth_of_nonneg_deriv_bound hcd hM x hx
                · simp at hres
              · simp [hsm0] at hres
    · simp [hbd] at hres
  · simp [hsm] at hres

private theorem inferPolyGrowthAux_sound {pWork : Nat} {f : ℝ → ℝ}
    {eval1D : (k : Nat) → Carrier [k] → Carrier [k]}
    (heval : ∀ k (I : SInterval) (x : ℝ), SInterval.mem pWork x I →
      SoundAt pWork [k] (eval1D k (Carrier.varBox pWork k I)) (x, ()) (fun q => f q.1))
    {d fuel : Nat} {cI : SInterval} {m : Nat}
    (hres : inferPolyGrowthAux pWork eval1D d fuel = some (cI, m)) :
    ∃ C : ℝ, SInterval.mem pWork C cI ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * (1 + x) ^ m := by
  induction fuel generalizing d with
  | zero => simp [inferPolyGrowthAux] at hres
  | succ fuel ih =>
      unfold inferPolyGrowthAux at hres
      cases htry : tryPolyGrowthDeg pWork d eval1D with
      | some res =>
          rw [htry] at hres
          simp only [Option.some.injEq] at hres
          subst hres
          exact tryPolyGrowthDeg_sound heval htry
      | none =>
          rw [htry] at hres
          exact ih hres

private theorem inferPolyGrowth_sound {pWork maxDeg : Nat} {f : ℝ → ℝ}
    {eval1D : (k : Nat) → Carrier [k] → Carrier [k]}
    (heval : ∀ k (I : SInterval) (x : ℝ), SInterval.mem pWork x I →
      SoundAt pWork [k] (eval1D k (Carrier.varBox pWork k I)) (x, ()) (fun q => f q.1))
    {cI : SInterval} {m : Nat}
    (hres : inferPolyGrowth pWork maxDeg eval1D = some (cI, m)) :
    ∃ C : ℝ, SInterval.mem pWork C cI ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * (1 + x) ^ m :=
  inferPolyGrowthAux_sound heval (by simpa [inferPolyGrowth] using hres)

private theorem soundAt_evalGaussianIntegral {cfg : EvalConfig} {s : Shape} {y₀ : DomPoint s}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {fDen : DomPoint s → ℝ → ℝ}
    (hvf : ValSound cfg cfg.prec s (.fn .real .real) y₀ vf fDen) :
    SoundAt cfg.prec s (evalGaussianIntegral cfg s vf) y₀
      (fun y => ∫ x : ℝ, fDen y x ∂(ProbabilityTheory.gaussianReal 0 1)) := by
  unfold evalGaussianIntegral
  dsimp only
  apply Smooth.Optimize.soundAt_nonsmoothValue
  set p := cfg.prec
  set pWork := p + 32
  set eval1D := eval1DAtWork s vf
  set n := cfg.gaussOrder
  have heval := soundAt_eval1DAtWork hvf
  by_cases hsm : (eval1D n (Carrier.varBox pWork n SInterval.realLine)).smooth = true
  · simp only [hsm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcd_at : ∀ x : ℝ, ContDiffAt ℝ n (fDen y₀) x := fun x =>
      ((heval n SInterval.realLine x (SInterval.mem_realLine pWork x)).2 hsm).2.1.self_of_nhds
    have hcd : ContDiff ℝ n (fDen y₀) := contDiff_iff_contDiffAt.mpr hcd_at
    have hj0 := heval n SInterval.zero 0 (by simp [SInterval.mem_zero_iff])
    have hdN : ∀ x : ℝ, SInterval.mem pWork (iteratedDeriv n (fDen y₀) x)
        (Carrier.extractDeriv pWork n (eval1D n (Carrier.varBox pWork n SInterval.realLine))) :=
      fun x => Carrier.soundAt_extractDeriv (heval n SInterval.realLine x (SInterval.mem_realLine pWork x))
    refine Smooth.Probability.mem_gaussianIntegralWith hcd hj0 hdN ?_ ?_
    · intro c _
      have hmid_mem : SInterval.mem pWork
          ((BinaryGrid.value pWork c.1 + BinaryGrid.value pWork c.2) / 2)
          (SInterval.mulPow2 (-1) (SInterval.point (c.1 + c.2))) := by
        have hm := SInterval.mem_mulPow2 (p := pWork) (-1 : Int)
          (x := BinaryGrid.value pWork (c.1 + c.2))
          (I := SInterval.point (c.1 + c.2)) (by rw [SInterval.mem_point_iff])
        have heq : BinaryGrid.value pWork (c.1 + c.2) * (2 : ℝ) ^ (-1 : Int) =
            (BinaryGrid.value pWork c.1 + BinaryGrid.value pWork c.2) / 2 := by
          rw [BinaryGrid.value_add, show (2 : ℝ) ^ (-1 : Int) = 2⁻¹ by norm_num]; ring
        rwa [heq] at hm
      exact heval _ _ _ hmid_mem
    · intro c _ t ht
      have hmem : SInterval.mem pWork t ⟨.finite c.1, .finite c.2⟩ :=
        ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.1,
         by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.2⟩
      exact heval _ _ _ hmem
  · simp only [hsm, Bool.not_false, ↓reduceIte]
    exact SInterval.mem_realLine p _

private theorem soundAt_evalPoissonExpectation {cfg : EvalConfig} {s : Shape} {y₀ : DomPoint s}
    {vlam : Carrier s} {lamDen : DomPoint s → ℝ}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {fDen : DomPoint s → ℝ → ℝ}
    (hlam : SoundAt cfg.prec s vlam y₀ lamDen)
    (hvf : ValSound cfg cfg.prec s (.fn .real .real) y₀ vf fDen) :
    SoundAt cfg.prec s (evalPoissonExpectation cfg s vlam vf) y₀
      (fun y => ∑' k : ℕ, Real.exp (-(lamDen y)) * (lamDen y) ^ k / (k.factorial : ℝ) *
        fDen y (k : ℝ)) := by
  unfold evalPoissonExpectation
  dsimp only
  apply Smooth.Optimize.soundAt_nonsmoothValue
  set p := cfg.prec
  set pWork := p + 32
  set eval1D := eval1DAtWork s vf
  set lamI := (Carrier.valInterval s vlam).shiftLeft 32
  have hlam_mem : SInterval.mem pWork (lamDen y₀) lamI :=
    SInterval.mem_shiftLeft (Carrier.mem_valInterval hlam)
  have heval := soundAt_eval1DAtWork hvf
  cases hhi : lamI.hi with
  | negInf => exact SInterval.mem_realLine p _
  | posInf => exact SInterval.mem_realLine p _
  | finite u =>
      dsimp only
      by_cases hbad : (!lamI.lo.isNonneg || lamI.isEmpty) = true
      · simp only [hbad, ↓reduceIte]
        exact SInterval.mem_realLine p _
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        cases hgr : inferPolyGrowth pWork cfg.gaussOrder eval1D with
        | none => exact SInterval.mem_realLine p _
        | some gr =>
            rcases gr with ⟨cI, m⟩
            dsimp only
            obtain ⟨C, hC_mem, hbound⟩ := inferPolyGrowth_sound heval hgr
            have hfI : ∀ k : ℕ, SInterval.mem pWork (fDen y₀ (k : ℝ))
                ((Carrier.valInterval s
                  (vf [] (Carrier.ofSInterval s (SInterval.ofInt p k)))).shiftLeft 32) := by
              intro k
              have hk_arg := valSound_ofSInterval (cfg := cfg) (p := p) (s := s)
                (by simpa using SInterval.mem_ofInt p k) y₀
              have hres := (hvf [] y₀ _ (fun _ => (k : ℝ)) rfl hk_arg).soundAt_real
              exact SInterval.mem_shiftLeft (Carrier.mem_valInterval hres)
            have hpmf := Smooth.Probability.mem_poissonExpectationWith
              (N := max cfg.poissonTerms (4 * ⌈BinaryGrid.toRat pWork u⌉.toNat + 2 * m + 16))
              hlam_mem hC_mem hfI (fun k => hbound (k : ℝ) (Nat.cast_nonneg k))
            simpa [Smooth.Probability.poissonPMF] using hpmf

private theorem soundAt_evalGammaExpectation {cfg : EvalConfig} {s : Shape} {y₀ : DomPoint s}
    {vα : Carrier s} {αDen : DomPoint s → ℝ}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {fDen : DomPoint s → ℝ → ℝ}
    (hα : SoundAt cfg.prec s vα y₀ αDen)
    (hvf : ValSound cfg cfg.prec s (.fn .real .real) y₀ vf fDen) :
    SoundAt cfg.prec s (evalGammaExpectation cfg s vα vf) y₀
      (fun y => (Real.Gamma (αDen y))⁻¹ *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (αDen y - 1) * Real.exp (-x) * fDen y x) := by
  unfold evalGammaExpectation
  dsimp only
  apply Smooth.Optimize.soundAt_nonsmoothValue
  set p := cfg.prec
  set pWork := p + 32
  set eval1D := eval1DAtWork s vf
  set αI := (Carrier.valInterval s vα).shiftLeft 32
  have hα_mem : SInterval.mem pWork (αDen y₀) αI :=
    SInterval.mem_shiftLeft (Carrier.mem_valInterval hα)
  have heval := soundAt_eval1DAtWork hvf
  by_cases hbad : (!αI.isPos || !αI.isBounded) = true
  · simp only [hbad, ↓reduceIte]
    exact SInterval.mem_realLine p _
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    have hαBd : αI.isBounded = true := by
      cases h : αI.isBounded <;> simp_all
    set jNonneg := eval1D 0 (Carrier.varBox pWork 0 SInterval.nonnegRay)
    by_cases hsm : jNonneg.smooth = true
    · simp only [hsm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hf_cont : ContinuousOn (fDen y₀) (Set.Ioi 0) := fun x hx => by
        have hmem : SInterval.mem pWork x SInterval.nonnegRay :=
          ⟨by simp [SInterval.nonnegRay, BinaryGrid.value_zero]
              exact_mod_cast (Set.mem_Ioi.mp hx).le,
           by simp [SInterval.nonnegRay]⟩
        have hc := ((heval 0 SInterval.nonnegRay x hmem).2 hsm).1
        exact (ContinuousAt.comp (f := fun t : ℝ => ((t, ()) : DomPoint [0])) hc
          (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
      cases hgr : inferPolyGrowth pWork cfg.gaussOrder eval1D with
      | none => exact SInterval.mem_realLine p _
      | some gr =>
          rcases gr with ⟨cI, m⟩
          dsimp only
          obtain ⟨C, hC_mem, hbound⟩ := inferPolyGrowth_sound heval hgr
          cases hα_hi : αI.hi with
          | negInf =>
              exfalso
              rcases αI with ⟨alo, ahi⟩
              simp only at hα_hi
              rw [hα_hi] at hαBd
              cases alo <;> simp [SInterval.isBounded] at hαBd
          | posInf =>
              exfalso
              rcases αI with ⟨alo, ahi⟩
              simp only at hα_hi
              rw [hα_hi] at hαBd
              cases alo <;> simp [SInterval.isBounded] at hαBd
          | finite aHi =>
              dsimp only
              have hK : αDen y₀ + (m : ℝ) - 1 ≤
                  ((⌈BinaryGrid.toRat pWork aHi⌉.toNat + m : ℕ) : ℝ) := by
                have h1 : αDen y₀ ≤ BinaryGrid.value pWork aHi := by
                  have h := hα_mem.2
                  rw [hα_hi, EBound.toEReal_finite, EReal.coe_le_coe_iff] at h
                  exact h
                have h2 : BinaryGrid.value pWork aHi = (BinaryGrid.toRat pWork aHi : ℝ) :=
                  (BinaryGrid.cast_toRat pWork aHi).symm
                have h3 : (BinaryGrid.toRat pWork aHi : ℝ) ≤ (⌈BinaryGrid.toRat pWork aHi⌉ : ℝ) := by
                  exact_mod_cast Int.le_ceil (BinaryGrid.toRat pWork aHi)
                have h4 : (⌈BinaryGrid.toRat pWork aHi⌉ : ℝ) ≤
                    (⌈BinaryGrid.toRat pWork aHi⌉.toNat : ℝ) := by
                  exact_mod_cast Int.self_le_toNat ⌈BinaryGrid.toRat pWork aHi⌉
                push_cast
                linarith
              refine Smooth.Probability.mem_gammaExpectationWith
                (rCut := max cfg.gammaRadius (2 * (⌈BinaryGrid.toRat pWork aHi⌉.toNat + m) + 16))
                (depth := cfg.gammaDepth)
                hα_mem hC_mem hK hf_cont (fun x hx => hbound x (Set.mem_Ioi.mp hx).le)
                ?_ ?_ ?_ ?_
              · have hzero : SInterval.mem pWork 0 SInterval.zero := by simp [SInterval.mem_zero_iff]
                exact Carrier.soundAt_mul
                  (Carrier.soundAt_exp (terms := SInterval.defaultTerms pWork)
                    (Carrier.soundAt_neg (Carrier.soundAt_varBox (if p ≤ 24 then 12 else 20) hzero)))
                  (heval (if p ≤ 24 then 12 else 20) SInterval.zero 0 hzero)
              · intro x hx
                have hmem : SInterval.mem pWork x ⟨.finite 0, .finite (BinaryGrid.scale (p + 29))⟩ :=
                  ⟨by simpa [EBound.toEReal_finite, BinaryGrid.value_zero] using hx.1,
                   by simpa [EBound.toEReal_finite] using hx.2⟩
                exact Carrier.soundAt_mul
                  (Carrier.soundAt_exp (terms := SInterval.defaultTerms pWork)
                    (Carrier.soundAt_neg (Carrier.soundAt_varBox _ hmem)))
                  (heval _ ⟨.finite 0, .finite (BinaryGrid.scale (p + 29))⟩ x hmem)
              · intro c _
                have hmid_mem : SInterval.mem pWork
                    ((BinaryGrid.value pWork c.1 + BinaryGrid.value pWork c.2) / 2)
                    (SInterval.mulPow2 (-1) (SInterval.point (c.1 + c.2))) := by
                  have hm := SInterval.mem_mulPow2 (p := pWork) (-1 : Int)
                    (x := BinaryGrid.value pWork (c.1 + c.2))
                    (I := SInterval.point (c.1 + c.2)) (by rw [SInterval.mem_point_iff])
                  have heq : BinaryGrid.value pWork (c.1 + c.2) * (2 : ℝ) ^ (-1 : Int) =
                      (BinaryGrid.value pWork c.1 + BinaryGrid.value pWork c.2) / 2 := by
                    rw [BinaryGrid.value_add, show (2 : ℝ) ^ (-1 : Int) = 2⁻¹ by norm_num]; ring
                  rwa [heq] at hm
                exact heval _ _ _ hmid_mem
              · intro c _ t ht
                have hmem : SInterval.mem pWork t ⟨.finite c.1, .finite c.2⟩ :=
                  ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.1,
                   by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.2⟩
                exact heval _ _ _ hmem
    · simp only [hsm, Bool.not_false, ↓reduceIte]
      exact SInterval.mem_realLine p _

private theorem isOpen_inter_norm {s : Shape} {U V : Set (DomPoint s)}
    (hU : @IsOpen (DomPoint s) (NormTop s) U) (hV : @IsOpen (DomPoint s) (NormTop s) V) :
    @IsOpen (DomPoint s) (NormTop s) (U ∩ V) :=
  @IsOpen.inter (DomPoint s) (NormTop s) _ _ hU hV

private theorem continuousAt_norm_of_contDiffOn {s : Shape} {x₀ : DomPoint s}
    {f : DomPoint s → ℝ} {U : Set (DomPoint s)}
    (hU : @IsOpen (DomPoint s) (NormTop s) U) (hx : x₀ ∈ U) (hcd : ContDiffOn ℝ ∞ f U) :
    @ContinuousAt (DomPoint s) ℝ (NormTop s) _ f x₀ := by
  have h1 : @ContinuousOn (DomPoint s) ℝ (NormTop s) _ f U := hcd.continuousOn
  have h2 : U ∈ @nhds (DomPoint s) (NormTop s) x₀ :=
    @IsOpen.mem_nhds (DomPoint s) (NormTop s) _ _ hU hx
  unfold NormTop at h1 h2 ⊢
  rw [topologicalSpace_domPoint_eq s] at h1 h2 ⊢
  exact h1.continuousAt h2

private theorem continuousAt_sub_norm {s : Shape} {x₀ : DomPoint s} {f g : DomPoint s → ℝ}
    (hf : @ContinuousAt (DomPoint s) ℝ (NormTop s) _ f x₀)
    (hg : @ContinuousAt (DomPoint s) ℝ (NormTop s) _ g x₀) :
    @ContinuousAt (DomPoint s) ℝ (NormTop s) _ (fun y => f y - g y) x₀ := by
  unfold NormTop at hf hg ⊢
  rw [topologicalSpace_domPoint_eq s] at hf hg ⊢
  exact hf.sub hg

private theorem open_nhds_mem_of_continuousAt {s : Shape} {x₀ : DomPoint s} {φ : DomPoint s → ℝ}
    (hφ : @ContinuousAt (DomPoint s) ℝ (NormTop s) _ φ x₀)
    {S : Set ℝ} (hS : IsOpen S) (hx : φ x₀ ∈ S) :
    ∃ U : Set (DomPoint s), @IsOpen (DomPoint s) (NormTop s) U ∧ x₀ ∈ U ∧ ∀ y ∈ U, φ y ∈ S := by
  obtain ⟨U, hUsub, hUopen, hxU⟩ :=
    (@mem_nhds_iff (DomPoint s) (NormTop s) x₀ (φ ⁻¹' S)).mp
      (@ContinuousAt.preimage_mem_nhds (DomPoint s) ℝ (NormTop s) _ φ x₀ S hφ (hS.mem_nhds hx))
  exact ⟨U, hUopen, hxU, fun y hy => hUsub hy⟩

private theorem localContDiff_max_of_carrier {p d : Nat} {ds : Shape}
    {a b : Carrier (d :: ds)} {x₀ : DomPoint (d :: ds)} {f g : DomPoint (d :: ds) → ℝ}
    (ha_s : SoundAt p (d :: ds) a x₀ f) (hb_s : SoundAt p (d :: ds) b x₀ g)
    (ha_l : Carrier.isFullySmooth (d :: ds) a = true → LocalContDiff (d :: ds) x₀ f)
    (hb_l : Carrier.isFullySmooth (d :: ds) b = true → LocalContDiff (d :: ds) x₀ g)
    (hsm : Carrier.isFullySmooth (d :: ds) (Carrier.max (d :: ds) a b) = true) :
    LocalContDiff (d :: ds) x₀ (fun y => max (f y) (g y)) := by
  rcases isFullySmooth_max_cases hsm with ⟨_, hbsm, hpos, hfa⟩ | ⟨hasm, _, hpos, hfb⟩
  · obtain ⟨U₁, hU₁open, hxU₁, hcd₁⟩ := localContDiff_open (ha_l hfa)
    have hcont_f := continuousAt_norm_of_contDiffOn hU₁open hxU₁ hcd₁
    have hcont_g : @ContinuousAt (DomPoint (d :: ds)) ℝ (NormTop (d :: ds)) _ g x₀ := by
      unfold NormTop
      rw [topologicalSpace_domPoint_eq (d :: ds)]
      exact continuousAt_of_soundAt_isSmooth hb_s hbsm
    have hcont_sub := continuousAt_sub_norm hcont_f hcont_g
    have hdiff_pos : 0 < f x₀ - g x₀ :=
      SInterval.pos_of_isPos hpos
        (SInterval.mem_sub (Carrier.mem_valInterval ha_s) (Carrier.mem_valInterval hb_s))
    obtain ⟨U₂, hU₂open, hxU₂, hU₂pos⟩ :=
      open_nhds_mem_of_continuousAt hcont_sub isOpen_Ioi hdiff_pos
    refine localContDiff_of_open (isOpen_inter_norm hU₁open hU₂open) ⟨hxU₁, hxU₂⟩ ?_
    exact (hcd₁.mono Set.inter_subset_left).congr fun y hy =>
      max_eq_left (sub_pos.mp (hU₂pos y hy.2)).le
  · obtain ⟨U₁, hU₁open, hxU₁, hcd₁⟩ := localContDiff_open (hb_l hfb)
    have hcont_g := continuousAt_norm_of_contDiffOn hU₁open hxU₁ hcd₁
    have hcont_f : @ContinuousAt (DomPoint (d :: ds)) ℝ (NormTop (d :: ds)) _ f x₀ := by
      unfold NormTop
      rw [topologicalSpace_domPoint_eq (d :: ds)]
      exact continuousAt_of_soundAt_isSmooth ha_s hasm
    have hcont_sub := continuousAt_sub_norm hcont_g hcont_f
    have hdiff_pos : 0 < g x₀ - f x₀ :=
      SInterval.pos_of_isPos hpos
        (SInterval.mem_sub (Carrier.mem_valInterval hb_s) (Carrier.mem_valInterval ha_s))
    obtain ⟨U₂, hU₂open, hxU₂, hU₂pos⟩ :=
      open_nhds_mem_of_continuousAt hcont_sub isOpen_Ioi hdiff_pos
    refine localContDiff_of_open (isOpen_inter_norm hU₁open hU₂open) ⟨hxU₁, hxU₂⟩ ?_
    exact (hcd₁.mono Set.inter_subset_left).congr fun y hy =>
      max_eq_right (sub_pos.mp (hU₂pos y hy.2)).le

private theorem localContDiff_min_of_carrier {p d : Nat} {ds : Shape}
    {a b : Carrier (d :: ds)} {x₀ : DomPoint (d :: ds)} {f g : DomPoint (d :: ds) → ℝ}
    (ha_s : SoundAt p (d :: ds) a x₀ f) (hb_s : SoundAt p (d :: ds) b x₀ g)
    (ha_l : Carrier.isFullySmooth (d :: ds) a = true → LocalContDiff (d :: ds) x₀ f)
    (hb_l : Carrier.isFullySmooth (d :: ds) b = true → LocalContDiff (d :: ds) x₀ g)
    (hsm : Carrier.isFullySmooth (d :: ds) (Carrier.min (d :: ds) a b) = true) :
    LocalContDiff (d :: ds) x₀ (fun y => min (f y) (g y)) := by
  rcases isFullySmooth_min_cases hsm with ⟨_, hbsm, hpos, hfa⟩ | ⟨hasm, _, hpos, hfb⟩
  · obtain ⟨U₁, hU₁open, hxU₁, hcd₁⟩ := localContDiff_open (ha_l hfa)
    have hcont_f := continuousAt_norm_of_contDiffOn hU₁open hxU₁ hcd₁
    have hcont_g : @ContinuousAt (DomPoint (d :: ds)) ℝ (NormTop (d :: ds)) _ g x₀ := by
      unfold NormTop
      rw [topologicalSpace_domPoint_eq (d :: ds)]
      exact continuousAt_of_soundAt_isSmooth hb_s hbsm
    have hcont_sub := continuousAt_sub_norm hcont_g hcont_f
    have hdiff_pos : 0 < g x₀ - f x₀ :=
      SInterval.pos_of_isPos hpos
        (SInterval.mem_sub (Carrier.mem_valInterval hb_s) (Carrier.mem_valInterval ha_s))
    obtain ⟨U₂, hU₂open, hxU₂, hU₂pos⟩ :=
      open_nhds_mem_of_continuousAt hcont_sub isOpen_Ioi hdiff_pos
    refine localContDiff_of_open (isOpen_inter_norm hU₁open hU₂open) ⟨hxU₁, hxU₂⟩ ?_
    exact (hcd₁.mono Set.inter_subset_left).congr fun y hy =>
      min_eq_left (sub_pos.mp (hU₂pos y hy.2)).le
  · obtain ⟨U₁, hU₁open, hxU₁, hcd₁⟩ := localContDiff_open (hb_l hfb)
    have hcont_g := continuousAt_norm_of_contDiffOn hU₁open hxU₁ hcd₁
    have hcont_f : @ContinuousAt (DomPoint (d :: ds)) ℝ (NormTop (d :: ds)) _ f x₀ := by
      unfold NormTop
      rw [topologicalSpace_domPoint_eq (d :: ds)]
      exact continuousAt_of_soundAt_isSmooth ha_s hasm
    have hcont_sub := continuousAt_sub_norm hcont_f hcont_g
    have hdiff_pos : 0 < f x₀ - g x₀ :=
      SInterval.pos_of_isPos hpos
        (SInterval.mem_sub (Carrier.mem_valInterval ha_s) (Carrier.mem_valInterval hb_s))
    obtain ⟨U₂, hU₂open, hxU₂, hU₂pos⟩ :=
      open_nhds_mem_of_continuousAt hcont_sub isOpen_Ioi hdiff_pos
    refine localContDiff_of_open (isOpen_inter_norm hU₁open hU₂open) ⟨hxU₁, hxU₂⟩ ?_
    exact (hcd₁.mono Set.inter_subset_left).congr fun y hy =>
      min_eq_right (sub_pos.mp (hU₂pos y hy.2)).le

private theorem soundAt_evalUnaryOpRaw {cfg : EvalConfig} {s : Shape} {op : UnaryOp}
    {a : Carrier s} {x₀ : DomPoint s} {g : DomPoint s → ℝ}
    (ha : SoundAt cfg.prec s a x₀ g) :
    SoundAt cfg.prec s (evalUnaryOpRaw cfg s op a) x₀ (fun x => op.denote (g x)) := by
  cases op with
  | neg => exact Carrier.soundAt_neg ha
  | recip => exact Carrier.soundAt_recip ha
  | exp => exact Carrier.soundAt_exp ha
  | log => exact Carrier.soundAt_log ha
  | sqrt => exact Carrier.soundAt_sqrt ha
  | sin => exact Carrier.soundAt_sin ha
  | cos => exact Carrier.soundAt_cos ha
  | tan => exact Carrier.soundAt_tan ha
  | atan => exact Carrier.soundAt_atan ha
  | asin => exact soundAt_liftUnaryInterval SInterval.mem_asin ha
  | acos => exact soundAt_liftUnaryInterval SInterval.mem_acos ha
  | sinh => exact Carrier.soundAt_sinh ha
  | cosh => exact Carrier.soundAt_cosh ha
  | tanh => exact Carrier.soundAt_tanh ha
  | asinh => exact soundAt_liftUnaryInterval SInterval.mem_asinh ha
  | acosh => exact soundAt_liftUnaryInterval SInterval.mem_acosh ha
  | atanh => exact soundAt_liftUnaryInterval SInterval.mem_atanh ha
  | abs => exact Carrier.soundAt_abs ha
  | relu => exact Carrier.soundAt_max (Carrier.soundAt_zero cfg.prec s x₀) ha
  | erf => exact Smooth.Probability.soundAt_erf ha
  | gamma => exact soundAt_liftUnaryInterval Smooth.Probability.mem_gammaFn ha
  | logGamma => exact soundAt_liftUnaryInterval Smooth.Probability.mem_logGamma ha

private theorem valSound_evalUnaryOp {cfg : EvalConfig} {s : Shape} {op : UnaryOp}
    {a : Carrier s} {x₀ : DomPoint s} {g : DomPoint s → ℝ}
    (ha : ValSound cfg cfg.prec s .real x₀ a g) :
    ValSound cfg cfg.prec s .real x₀ (evalUnaryOp cfg s op a) (fun x => op.denote (g x)) := by
  have hs0 : SoundAt cfg.prec s (evalUnaryOpRaw cfg s op a) x₀ (fun x => op.denote (g x)) :=
    soundAt_evalUnaryOpRaw ha.soundAt_real
  cases s with
  | nil => exact hs0
  | cons d ds =>
      unfold evalUnaryOp
      dsimp only
      by_cases hsm_a : Carrier.isFullySmooth (d :: ds) a = true
      · simp only [hsm_a, ↓reduceIte]
        refine ⟨hs0, fun hsm => ?_⟩
        have hsmooth0 := Carrier.isSmooth_of_isFullySmooth hsm
        obtain ⟨U, hUopen, hxU, hcd⟩ := localContDiff_open (ha.2 hsm_a)
        have hcont := continuousAt_norm_of_contDiffOn hUopen hxU hcd
        cases op with
        | neg => exact localContDiff_of_open hUopen hxU hcd.neg
        | exp => exact localContDiff_of_open hUopen hxU (Real.contDiff_exp.comp_contDiffOn hcd)
        | sin => exact localContDiff_of_open hUopen hxU (Real.contDiff_sin.comp_contDiffOn hcd)
        | cos => exact localContDiff_of_open hUopen hxU (Real.contDiff_cos.comp_contDiffOn hcd)
        | atan => exact localContDiff_of_open hUopen hxU (Real.contDiff_arctan.comp_contDiffOn hcd)
        | sinh => exact localContDiff_of_open hUopen hxU (Real.contDiff_sinh.comp_contDiffOn hcd)
        | cosh => exact localContDiff_of_open hUopen hxU (Real.contDiff_cosh.comp_contDiffOn hcd)
        | tanh =>
            refine localContDiff_of_open hUopen hxU ?_
            exact ((Real.contDiff_sinh.comp_contDiffOn hcd).div
              (Real.contDiff_cosh.comp_contDiffOn hcd) (fun _ _ => (Real.cosh_pos _).ne')).congr
              (fun y _ => Real.tanh_eq_sinh_div_cosh (g y))
        | erf =>
            have hcd_erf : ContDiff ℝ ∞ Smooth.Probability.erfReal :=
              contDiff_infty.mpr Smooth.Probability.contDiff_erfReal
            exact localContDiff_of_open hUopen hxU (hcd_erf.comp_contDiffOn hcd)
        | asin | acos | asinh | acosh | atanh | gamma | logGamma =>
            simp [evalUnaryOpRaw, Carrier.liftUnaryInterval, Carrier.isSmooth,
              Smooth.Optimize.nonsmoothValue, Jet.smooth_ofFn] at hsmooth0
        | recip =>
            have hv0 : ((Carrier.valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)).isPos ||
                (Carrier.valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)).isNeg) = true := by
              by_contra hnot
              rcases Bool.or_eq_false_iff.1 (Bool.eq_false_iff.mpr hnot) with ⟨hp', hn'⟩
              have hp : (Carrier.valInterval ds (a.get 0)).isPos = false := hp'
              have hn : (Carrier.valInterval ds (a.get 0)).isNeg = false := hn'
              simp [evalUnaryOpRaw, Carrier.recip, hp, hn, Carrier.isSmooth,
                Jet.smooth_ofFn] at hsmooth0
            have hmem : SInterval.mem cfg.prec (g x₀)
                (Carrier.valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)) :=
              Carrier.mem_valInterval ha.1
            have hne : g x₀ ≠ 0 := by
              rcases Bool.or_eq_true_iff.1 hv0 with hp | hn
              · exact (SInterval.pos_of_isPos hp hmem).ne'
              · exact (SInterval.neg_of_isNeg hn hmem).ne
            obtain ⟨V, hVopen, hxV, hVne⟩ :=
              open_nhds_mem_of_continuousAt hcont isOpen_compl_singleton hne
            refine localContDiff_of_open (isOpen_inter_norm hUopen hVopen) ⟨hxU, hxV⟩ ?_
            exact (hcd.mono Set.inter_subset_left).inv (fun y hy => hVne y hy.2)
        | log =>
            have hv0 : (Carrier.valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)).isPos = true := by
              by_contra hnot
              have hp : (Carrier.valInterval ds (a.get 0)).isPos = false := Bool.eq_false_iff.mpr hnot
              simp [evalUnaryOpRaw, Carrier.log, hp, Carrier.isSmooth, Jet.smooth_ofFn] at hsmooth0
            have hpos : 0 < g x₀ := SInterval.pos_of_isPos hv0 (Carrier.mem_valInterval ha.1)
            obtain ⟨V, hVopen, hxV, hVpos⟩ := open_nhds_mem_of_continuousAt hcont isOpen_Ioi hpos
            refine localContDiff_of_open (isOpen_inter_norm hUopen hVopen) ⟨hxU, hxV⟩ ?_
            exact (hcd.mono Set.inter_subset_left).log (fun y hy => (hVpos y hy.2).ne')
        | sqrt =>
            have hv0 : (Carrier.valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)).isPos = true := by
              by_contra hnot
              have hp : (Carrier.valInterval ds (a.get 0)).isPos = false := Bool.eq_false_iff.mpr hnot
              simp [evalUnaryOpRaw, Carrier.sqrt, hp, Carrier.isSmooth,
                Jet.smooth_ofFn] at hsmooth0
            have hpos : 0 < g x₀ := SInterval.pos_of_isPos hv0 (Carrier.mem_valInterval ha.1)
            obtain ⟨V, hVopen, hxV, hVpos⟩ := open_nhds_mem_of_continuousAt hcont isOpen_Ioi hpos
            have hUV := isOpen_inter_norm hUopen hVopen
            refine localContDiff_of_open hUV ⟨hxU, hxV⟩ ?_
            have hcd' : ContDiffOn ℝ ∞ g (U ∩ V) := hcd.mono Set.inter_subset_left
            exact fun y hy =>
              ((Real.contDiffAt_sqrt (hVpos y hy.2).ne').comp y
                (hcd'.contDiffAt (@IsOpen.mem_nhds (DomPoint (d :: ds)) (NormTop (d :: ds))
                  _ _ hUV hy))).contDiffWithinAt
        | tan =>
            set cosJ := (Carrier.sinCos cfg.prec (SInterval.defaultTerms cfg.prec) (d :: ds) a).2
            have hcos_rec : (Carrier.recip cfg.prec (d :: ds) cosJ).smooth = true := by
              have htan : (Carrier.mul cfg.prec (d :: ds)
                  (Carrier.sinCos cfg.prec (SInterval.defaultTerms cfg.prec) (d :: ds) a).1
                  (Carrier.recip cfg.prec (d :: ds) cosJ)).smooth = true := hsmooth0
              simp only [Carrier.mul, Jet.smooth_ofFn, Bool.and_eq_true] at htan
              exact htan.2
            have hv0 : ((Carrier.valInterval ds (cosJ.get ⟨0, Nat.zero_lt_succ d⟩)).isPos ||
                (Carrier.valInterval ds (cosJ.get ⟨0, Nat.zero_lt_succ d⟩)).isNeg) = true := by
              by_contra hnot
              rcases Bool.or_eq_false_iff.1 (Bool.eq_false_iff.mpr hnot) with ⟨hp', hn'⟩
              have hp : (Carrier.valInterval ds (cosJ.get 0)).isPos = false := hp'
              have hn : (Carrier.valInterval ds (cosJ.get 0)).isNeg = false := hn'
              simp [Carrier.recip, hp, hn, Jet.smooth_ofFn] at hcos_rec
            have hcos_s := (Carrier.soundAt_sinCos (terms := SInterval.defaultTerms cfg.prec) ha.1).2
            have hmem : SInterval.mem cfg.prec (Real.cos (g x₀))
                (Carrier.valInterval ds (cosJ.get ⟨0, Nat.zero_lt_succ d⟩)) :=
              Carrier.mem_valInterval hcos_s
            have hne : Real.cos (g x₀) ≠ 0 := by
              rcases Bool.or_eq_true_iff.1 hv0 with hp | hn
              · exact (SInterval.pos_of_isPos hp hmem).ne'
              · exact (SInterval.neg_of_isNeg hn hmem).ne
            have hcont_cos : @ContinuousAt (DomPoint (d :: ds)) ℝ (NormTop (d :: ds)) _
                (fun y => Real.cos (g y)) x₀ :=
              @ContinuousAt.comp (DomPoint (d :: ds)) ℝ ℝ (NormTop (d :: ds)) _ _ _ _ _
                Real.continuous_cos.continuousAt hcont
            obtain ⟨V, hVopen, hxV, hVne⟩ :=
              open_nhds_mem_of_continuousAt hcont_cos isOpen_compl_singleton hne
            refine localContDiff_of_open (isOpen_inter_norm hUopen hVopen) ⟨hxU, hxV⟩ ?_
            have hcd' : ContDiffOn ℝ ∞ g (U ∩ V) := hcd.mono Set.inter_subset_left
            exact ((Real.contDiff_sin.comp_contDiffOn hcd').div
              (Real.contDiff_cos.comp_contDiffOn hcd') (fun y hy => hVne y hy.2)).congr
              (fun y _ => Real.tan_eq_sin_div_cos (g y))
        | abs =>
            rcases (isFullySmooth_abs_cases hsm).1 with hp | hn
            · have hpos : 0 < g x₀ := SInterval.pos_of_isPos hp (Carrier.mem_valInterval ha.1)
              obtain ⟨V, hVopen, hxV, hVpos⟩ := open_nhds_mem_of_continuousAt hcont isOpen_Ioi hpos
              refine localContDiff_of_open (isOpen_inter_norm hUopen hVopen) ⟨hxU, hxV⟩ ?_
              exact (hcd.mono Set.inter_subset_left).congr fun y hy => abs_of_pos (hVpos y hy.2)
            · have hneg : g x₀ < 0 := SInterval.neg_of_isNeg hn (Carrier.mem_valInterval ha.1)
              obtain ⟨V, hVopen, hxV, hVneg⟩ := open_nhds_mem_of_continuousAt hcont isOpen_Iio hneg
              refine localContDiff_of_open (isOpen_inter_norm hUopen hVopen) ⟨hxU, hxV⟩ ?_
              exact (hcd.mono Set.inter_subset_left).neg.congr fun y hy => abs_of_neg (hVneg y hy.2)
        | relu =>
            exact localContDiff_max_of_carrier (Carrier.soundAt_zero cfg.prec (d :: ds) x₀) ha.1
              (fun _ => localContDiff_const 0) ha.2 hsm
      · have hsm_af : Carrier.isFullySmooth (d :: ds) a = false := Bool.eq_false_iff.mpr hsm_a
        simp only [hsm_af, Bool.false_eq_true, ↓reduceIte]
        exact valSound_nonsmooth_real (Carrier.mem_valInterval hs0)

private theorem soundAt_evalBinaryOpRaw {cfg : EvalConfig} {s : Shape} {op : BinaryOp}
    {a b : Carrier s} {x₀ : DomPoint s} {f g : DomPoint s → ℝ}
    (ha : SoundAt cfg.prec s a x₀ f) (hb : SoundAt cfg.prec s b x₀ g) :
    SoundAt cfg.prec s (evalBinaryOpRaw cfg s op a b) x₀ (fun x => op.denote (f x) (g x)) := by
  cases op with
  | add => exact Carrier.soundAt_add ha hb
  | sub => exact Carrier.soundAt_sub ha hb
  | mul => exact Carrier.soundAt_mul ha hb
  | div => exact Carrier.soundAt_div ha hb
  | max => exact Carrier.soundAt_max ha hb
  | min => exact Carrier.soundAt_min ha hb
  | positivePow => exact Smooth.Probability.soundAt_positivePow ha hb

private theorem valSound_evalBinaryOp {cfg : EvalConfig} {s : Shape} {op : BinaryOp}
    {a b : Carrier s} {x₀ : DomPoint s} {f g : DomPoint s → ℝ}
    (ha : ValSound cfg cfg.prec s .real x₀ a f)
    (hb : ValSound cfg cfg.prec s .real x₀ b g) :
    ValSound cfg cfg.prec s .real x₀ (evalBinaryOp cfg s op a b) (fun x => op.denote (f x) (g x)) := by
  have hs0 : SoundAt cfg.prec s (evalBinaryOpRaw cfg s op a b) x₀ (fun x => op.denote (f x) (g x)) :=
    soundAt_evalBinaryOpRaw ha.soundAt_real hb.soundAt_real
  cases s with
  | nil => exact hs0
  | cons d ds =>
      cases op with
      | max =>
          exact ⟨hs0, fun hsm => localContDiff_max_of_carrier ha.1 hb.1 ha.2 hb.2 hsm⟩
      | min =>
          exact ⟨hs0, fun hsm => localContDiff_min_of_carrier ha.1 hb.1 ha.2 hb.2 hsm⟩
      | add | sub | mul | div | positivePow =>
          unfold evalBinaryOp
          dsimp only
          by_cases hsm_ab : (Carrier.isFullySmooth (d :: ds) a &&
              Carrier.isFullySmooth (d :: ds) b) = true
          · simp only [hsm_ab, ↓reduceIte]
            refine ⟨hs0, fun hsm => ?_⟩
            rcases Bool.and_eq_true_iff.1 hsm_ab with ⟨hsm_a, hsm_b⟩
            obtain ⟨U₁, hU₁open, hxU₁, hcd₁⟩ := localContDiff_open (ha.2 hsm_a)
            obtain ⟨U₂, hU₂open, hxU₂, hcd₂⟩ := localContDiff_open (hb.2 hsm_b)
            have hUopen := isOpen_inter_norm hU₁open hU₂open
            have hxU : x₀ ∈ U₁ ∩ U₂ := ⟨hxU₁, hxU₂⟩
            have hcd₁' : ContDiffOn ℝ ∞ f (U₁ ∩ U₂) := hcd₁.mono Set.inter_subset_left
            have hcd₂' : ContDiffOn ℝ ∞ g (U₁ ∩ U₂) := hcd₂.mono Set.inter_subset_right
            first
            | exact localContDiff_of_open hUopen hxU (hcd₁'.add hcd₂')
            | exact localContDiff_of_open hUopen hxU (hcd₁'.sub hcd₂')
            | exact localContDiff_of_open hUopen hxU (hcd₁'.mul hcd₂')
            | (have hsm0 := Carrier.isSmooth_of_isFullySmooth hsm
               have hrec : (Carrier.recip cfg.prec (d :: ds) b).smooth = true := by
                 have hdiv : (Carrier.mul cfg.prec (d :: ds) a
                     (Carrier.recip cfg.prec (d :: ds) b)).smooth = true := hsm0
                 simp only [Carrier.mul, Jet.smooth_ofFn, Bool.and_eq_true] at hdiv
                 exact hdiv.2
               have hv0 : ((Carrier.valInterval ds (b.get ⟨0, Nat.zero_lt_succ d⟩)).isPos ||
                   (Carrier.valInterval ds (b.get ⟨0, Nat.zero_lt_succ d⟩)).isNeg) = true := by
                 by_contra hnot
                 rcases Bool.or_eq_false_iff.1 (Bool.eq_false_iff.mpr hnot) with ⟨hp', hn'⟩
                 have hp : (Carrier.valInterval ds (b.get 0)).isPos = false := hp'
                 have hn : (Carrier.valInterval ds (b.get 0)).isNeg = false := hn'
                 simp [Carrier.recip, hp, hn, Jet.smooth_ofFn] at hrec
               have hmem : SInterval.mem cfg.prec (g x₀)
                   (Carrier.valInterval ds (b.get ⟨0, Nat.zero_lt_succ d⟩)) :=
                 Carrier.mem_valInterval hb.1
               have hne : g x₀ ≠ 0 := by
                 rcases Bool.or_eq_true_iff.1 hv0 with hp | hn
                 · exact (SInterval.pos_of_isPos hp hmem).ne'
                 · exact (SInterval.neg_of_isNeg hn hmem).ne
               have hcont_g := continuousAt_norm_of_contDiffOn hUopen hxU hcd₂'
               obtain ⟨V, hVopen, hxV, hVne⟩ :=
                 open_nhds_mem_of_continuousAt hcont_g isOpen_compl_singleton hne
               refine localContDiff_of_open (isOpen_inter_norm hUopen hVopen) ⟨hxU, hxV⟩ ?_
               exact (hcd₁'.mono Set.inter_subset_left).div
                 (hcd₂'.mono Set.inter_subset_left) (fun y hy => hVne y hy.2))
            | (have hsm0 := Carrier.isSmooth_of_isFullySmooth hsm
               have hv0 : (Carrier.valInterval (d :: ds) a).isPos = true := by
                 unfold evalBinaryOpRaw Smooth.Probability.positivePow at hsm0
                 dsimp only at hsm0
                 by_cases hp : (Carrier.valInterval (d :: ds) a).isPos = true
                 · exact hp
                 · have hpf : _ = false := Bool.eq_false_iff.mpr hp
                   simp [hpf, Carrier.isSmooth, Carrier.realLine, Jet.smooth_ofFn] at hsm0
               have hpos : 0 < f x₀ := SInterval.pos_of_isPos hv0 (Carrier.mem_valInterval ha.1)
               have hcont_f := continuousAt_norm_of_contDiffOn hUopen hxU hcd₁'
               obtain ⟨V, hVopen, hxV, hVpos⟩ :=
                 open_nhds_mem_of_continuousAt hcont_f isOpen_Ioi hpos
               refine localContDiff_of_open (isOpen_inter_norm hUopen hVopen) ⟨hxU, hxV⟩ ?_
               have h1 : ContDiffOn ℝ ∞ f ((U₁ ∩ U₂) ∩ V) := hcd₁'.mono Set.inter_subset_left
               have h2 : ContDiffOn ℝ ∞ g ((U₁ ∩ U₂) ∩ V) := hcd₂'.mono Set.inter_subset_left
               have hexp := Real.contDiff_exp.comp_contDiffOn
                 ((h1.log fun y hy => (hVpos y hy.2).ne').mul h2)
               exact hexp.congr fun y hy => Real.rpow_def_of_pos (hVpos y hy.2) (g y))
          · have hsm_abf : (Carrier.isFullySmooth (d :: ds) a &&
                Carrier.isFullySmooth (d :: ds) b) = false := Bool.eq_false_iff.mpr hsm_ab
            simp only [hsm_abf, Bool.false_eq_true, ↓reduceIte]
            exact valSound_nonsmooth_real (Carrier.mem_valInterval hs0)

private theorem valSound_evalPowNat {cfg : EvalConfig} {s : Shape} {a : Carrier s} {n : Nat}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ}
    (ha : ValSound cfg cfg.prec s .real x₀ a f) :
    ValSound cfg cfg.prec s .real x₀ (evalPowNat cfg.prec s a n) (fun x => (f x) ^ n) := by
  have hs0 : SoundAt cfg.prec s (Carrier.pow cfg.prec s a n) x₀ (fun x => (f x) ^ n) :=
    Carrier.soundAt_pow ha.soundAt_real n
  cases s with
  | nil => exact hs0
  | cons d ds =>
      cases n with
      | zero =>
          refine ⟨hs0, fun _ => ?_⟩
          simpa using localContDiff_const (s := d :: ds) (x₀ := x₀) (1 : ℝ)
      | succ m =>
          unfold evalPowNat
          dsimp only
          by_cases hsm : Carrier.isFullySmooth (d :: ds) a = true
          · simp only [hsm, ↓reduceIte]
            refine ⟨hs0, fun _ => ?_⟩
            obtain ⟨U, hUopen, hxU, hcd⟩ := localContDiff_open (ha.2 hsm)
            exact localContDiff_of_open hUopen hxU (hcd.pow (m + 1))
          · have hsmf : Carrier.isFullySmooth (d :: ds) a = false := Bool.eq_false_iff.mpr hsm
            simp only [hsmf, Bool.false_eq_true, ↓reduceIte]
            exact valSound_nonsmooth_real (Carrier.mem_valInterval hs0)

private theorem valSound_varAt' {cfg : EvalConfig} {d : Nat} {s : Shape} {vx : Carrier s}
    {x₀ : DomPoint s} {g : DomPoint s → ℝ}
    (hx : ValSound cfg cfg.prec s .real x₀ vx g) :
    ValSound cfg cfg.prec (d :: s) .real (0, x₀) (Carrier.varAt' cfg.prec d s vx)
      (fun (t, y) => g y + t) := by
  refine ⟨soundAt_varAt' hx.soundAt_real, fun hsm => ?_⟩
  unfold Carrier.varAt' at hsm
  by_cases hsm0 : Carrier.isSmooth s vx = true
  · simp only [hsm0, ↓reduceIte] at hsm
    have hvx : Carrier.isFullySmooth s vx = true := by
      have h0 := ((isFullySmooth_iff _).1 hsm).2 ⟨0, Nat.zero_lt_succ d⟩
      simpa [Carrier.varAt, Jet.get_ofFn] using h0
    obtain ⟨U, hUopen, hxU, hcd⟩ := localContDiff_open (hx.contDiffOn_of_real hvx)
    have hprod : @IsOpen (DomPoint (d :: s)) (NormTop (d :: s)) (Set.univ ×ˢ U) :=
      @IsOpen.prod ℝ (DomPoint s) _ (NormTop s) Set.univ U isOpen_univ hUopen
    refine localContDiff_of_open hprod ⟨trivial, hxU⟩ ?_
    exact ((hcd.comp contDiffOn_snd (fun (q : ℝ × DomPoint s) (hq : q ∈ Set.univ ×ˢ U) => hq.2)).add
      contDiffOn_fst).congr (by rintro ⟨_, _⟩ _; rfl)
  · have hsm0f : Carrier.isSmooth s vx = false := Bool.eq_false_iff.mpr hsm0
    simp only [hsm0f, Bool.false_eq_true, ↓reduceIte] at hsm
    have hf := Carrier.isSmooth_of_isFullySmooth hsm
    simp [Carrier.isSmooth, Jet.smooth_ofFn] at hf

private theorem valSound_evalDeriv {cfg : EvalConfig} {s : Shape} (n : Nat)
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {fDen : DomPoint s → ℝ → ℝ}
    {vx : Carrier s} {xDen : DomPoint s → ℝ} {x₀ : DomPoint s}
    (hvf : ValSound cfg cfg.prec s (.fn .real .real) x₀ vf fDen)
    (hx : ValSound cfg cfg.prec s .real x₀ vx xDen) :
    ValSound cfg cfg.prec s .real x₀ (evalDeriv cfg s n vf vx)
      (fun y => iteratedDeriv n (fDen y) (xDen y)) := by
  have harg := valSound_varAt' (cfg := cfg) (d := n) hx
  have hres := hvf [n] (0, x₀) (Carrier.varAt' cfg.prec n s vx)
    (fun (t, y) => xDen y + t) rfl harg
  have hex := Carrier.soundAt_extractDeriv hres.1
  have hex' : SoundAt cfg.prec s (Carrier.extractDeriv cfg.prec n
      (vf [n] (Carrier.varAt' cfg.prec n s vx))) x₀
      (fun y => iteratedDeriv n (fDen y) (xDen y)) := by
    refine soundAt_congr (Filter.Eventually.of_forall fun y => ?_) hex
    dsimp only [DomPoint.dropPrefix]
    rw [iteratedDeriv_comp_const_add_eq, add_zero]
  cases s with
  | nil => exact hex'
  | cons d ds =>
      unfold evalDeriv
      dsimp only
      by_cases hsm : Carrier.isFullySmooth (n :: d :: ds)
          (vf [n] (Carrier.varAt' cfg.prec n (d :: ds) vx)) = true
      · simp only [hsm, ↓reduceIte]
        refine ⟨hex', fun _ => ?_⟩
        exact localContDiff_iteratedDeriv_comp_add (hres.2 hsm)
      · have hsmf : Carrier.isFullySmooth (n :: d :: ds)
            (vf [n] (Carrier.varAt' cfg.prec n (d :: ds) vx)) = false :=
          Bool.eq_false_iff.mpr hsm
        simp only [hsmf, Bool.false_eq_true, ↓reduceIte]
        exact valSound_nonsmooth_real (Carrier.mem_valInterval hex')

private theorem valSound_evalIntegral01 {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {fDen : DomPoint s → ℝ → ℝ}
    (hvf : ValSoundOn cfg cfg.prec (some (Set.Icc (0 : ℝ) 1)) s (.fn .real .real) x₀ vf fDen)
    (hcont : ContinuousOn (fun t => fDen x₀ t) (Set.Icc (0 : ℝ) 1))
    (hsmooth_cond : Carrier.isFullySmooth s (evalIntegral01Raw cfg s vf) = true →
      IntegralSmoothCond s (fun q : ℝ × DomPoint s => fDen q.2 q.1) (Set.Icc (0 : ℝ) 1) x₀) :
    ValSound cfg cfg.prec s .real x₀
      (let res := evalIntegral01Raw cfg s vf
       if Carrier.isFullySmooth s res then res
       else Smooth.Optimize.nonsmoothValue s (Carrier.valInterval s res))
      (fun y => ∫ t in (0 : ℝ)..1, fDen y t) := by
  dsimp only
  set res := evalIntegral01Raw cfg s vf
  have hgrid : ∀ {a b : Int} {x : ℝ}, 0 ≤ a → b ≤ BinaryGrid.scale cfg.prec →
      x ∈ Set.Icc (BinaryGrid.value cfg.prec a) (BinaryGrid.value cfg.prec b) →
      x ∈ Set.Icc (0 : ℝ) 1 := by
    intro a b x ha hb hx
    have h0 := (BinaryGrid.value_le_value_iff cfg.prec 0 a).2 ha
    have h1 := (BinaryGrid.value_le_value_iff cfg.prec b (BinaryGrid.scale cfg.prec)).2 hb
    rw [BinaryGrid.value_zero] at h0
    rw [BinaryGrid.value_scale] at h1
    exact ⟨h0.trans hx.1, hx.2.trans h1⟩
  have hfC : ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I → x ∈ Set.Icc (0 : ℝ) 1 →
      SoundAt cfg.prec s (vf [] (Carrier.ofSInterval s I)) x₀ (fun y => fDen y x) :=
    fun I x hx hx01 =>
    (hvf [] x₀ (Carrier.ofSInterval s I) (fun _ => x) rfl
      (valSound_ofSInterval hx x₀) hx01).soundAt_real
  have hfMid : ∀ (m : Nat) (a b : Int), 0 ≤ a → a ≤ b → b ≤ BinaryGrid.scale cfg.prec →
      SoundAt cfg.prec (m :: s)
        (vf [m] (Carrier.varBox cfg.prec m (Smooth.Integral.midInterval a b)))
        ((BinaryGrid.value cfg.prec a + BinaryGrid.value cfg.prec b) / 2, x₀)
        (fun q : ℝ × DomPoint s => fDen q.2 q.1) := by
    intro m a b ha hab hb
    have harg := valSound_varBox (cfg := cfg) (p := cfg.prec) (ds := s) m
      (Smooth.Integral.mem_midInterval cfg.prec a b) (y₀ := x₀)
    have hle := (BinaryGrid.value_le_value_iff cfg.prec a b).2 hab
    exact (hvf [m] (_, x₀) _ (fun (t, _) => t) rfl harg
      (hgrid ha hb ⟨by linarith, by linarith⟩)).1
  have hfCell : ∀ (m : Nat) (a b : Int), 0 ≤ a → a ≤ b → b ≤ BinaryGrid.scale cfg.prec →
      ∀ x ∈ Set.Icc (BinaryGrid.value cfg.prec a) (BinaryGrid.value cfg.prec b),
        SoundAt cfg.prec (m :: s)
          (vf [m] (Carrier.varBox cfg.prec m ⟨.finite a, .finite b⟩))
          (x, x₀) (fun q : ℝ × DomPoint s => fDen q.2 q.1) := by
    intro m a b ha _ hb x hx
    have hxI : SInterval.mem cfg.prec x ⟨.finite a, .finite b⟩ :=
      ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.1,
       by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.2⟩
    have harg := valSound_varBox (cfg := cfg) (p := cfg.prec) (ds := s) m hxI (y₀ := x₀)
    exact (hvf [m] (x, x₀) _ (fun (t, _) => t) rfl harg (hgrid ha hb hx)).1
  by_cases hsm : Carrier.isFullySmooth s res = true
  · simp only [hsm, ↓reduceIte]
    have hsound : SoundAt cfg.prec s res x₀ (fun y => ∫ t in (0 : ℝ)..1, fDen y t) := by
      cases hqo : cfg.quadOrder with
      | zero =>
          rw [show res = evalIntegral01Raw cfg s vf from rfl, evalIntegral01Raw_zero hqo]
          exact Smooth.Integral.soundAt_integral01Carrier hfC
            (paramSmoothOn_of_integralSmoothCond (hsmooth_cond hsm))
      | succ m =>
          rw [show res = evalIntegral01Raw cfg s vf from rfl, evalIntegral01Raw_succ hqo]
          exact Smooth.Integral.soundAt_integral01TaylorCarrier
            (hfMid (m + 1)) (hfCell (m + 1 + 1))
            (paramTaylorSmoothOn_of_integralSmoothCond (m + 1) (hsmooth_cond hsm))
    refine valSound_of_real hsound ?_
    cases s with
    | nil => trivial
    | cons d ds =>
        intro _
        exact localContDiff_integral01_of_integralSmoothCond (hsmooth_cond hsm)
  · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
    have hmem : SInterval.mem cfg.prec (∫ t in (0 : ℝ)..1, fDen x₀ t)
        (Carrier.valInterval s res) := by
      cases hqo : cfg.quadOrder with
      | zero =>
          rw [show res = evalIntegral01Raw cfg s vf from rfl, evalIntegral01Raw_zero hqo]
          exact Smooth.Integral.mem_valInterval_integral01Carrier
            (f := fun q : ℝ × DomPoint s => fDen q.2 q.1) hfC hcont
      | succ m =>
          rw [show res = evalIntegral01Raw cfg s vf from rfl, evalIntegral01Raw_succ hqo]
          exact Smooth.Integral.mem_valInterval_integral01TaylorCarrier
            (hfMid (m + 1)) (hfCell (m + 1 + 1)) hcont
    exact valSound_nonsmooth_real hmem

private theorem valSound_real_sub_sbool {cfg : EvalConfig} {s : Shape}
    {a b : Carrier s} {x₀ : DomPoint s} {f g : DomPoint s → ℝ}
    (ha : ValSound cfg cfg.prec s .real x₀ a f)
    (hb : ValSound cfg cfg.prec s .real x₀ b g) :
    ValSound cfg cfg.prec s .sbool x₀ (Carrier.sub s a b) (fun y => f y - g y) := by
  refine valSound_of_sbool (Carrier.soundAt_sub ha.soundAt_real hb.soundAt_real) ?_
  cases s with
  | nil => trivial
  | cons d ds =>
      intro hsm
      obtain ⟨hsma, hsmb⟩ := isFullySmooth_sub hsm
      obtain ⟨U₁, hU₁open, hxU₁, hcd₁⟩ := localContDiff_open (ha.2 hsma)
      obtain ⟨U₂, hU₂open, hxU₂, hcd₂⟩ := localContDiff_open (hb.2 hsmb)
      exact localContDiff_of_open (isOpen_inter_norm hU₁open hU₂open) ⟨hxU₁, hxU₂⟩
        ((hcd₁.mono Set.inter_subset_left).sub (hcd₂.mono Set.inter_subset_right))

private theorem valSound_neg_sbool {cfg : EvalConfig} {s : Shape}
    {a : Carrier s} {x₀ : DomPoint s} {f : DomPoint s → ℝ}
    (ha : ValSound cfg cfg.prec s .sbool x₀ a f) :
    ValSound cfg cfg.prec s .sbool x₀ (Carrier.neg s a) (fun y => -f y) := by
  refine valSound_of_sbool (Carrier.soundAt_neg ha.soundAt_sbool) ?_
  cases s with
  | nil => trivial
  | cons d ds =>
      intro hsm
      obtain ⟨U, hUopen, hxU, hcd⟩ := localContDiff_open (ha.2 (isFullySmooth_neg hsm))
      exact localContDiff_of_open hUopen hxU hcd.neg

private theorem valSound_min_sbool {cfg : EvalConfig} {s : Shape}
    {a b : Carrier s} {x₀ : DomPoint s} {f g : DomPoint s → ℝ}
    (ha : ValSound cfg cfg.prec s .sbool x₀ a f)
    (hb : ValSound cfg cfg.prec s .sbool x₀ b g) :
    ValSound cfg cfg.prec s .sbool x₀ (Carrier.min s a b) (fun y => min (f y) (g y)) := by
  refine valSound_of_sbool (Carrier.soundAt_min ha.soundAt_sbool hb.soundAt_sbool) ?_
  cases s with
  | nil => trivial
  | cons d ds =>
      intro hsm
      exact localContDiff_min_of_carrier ha.1 hb.1 ha.2 hb.2 hsm

private theorem valSound_max_sbool {cfg : EvalConfig} {s : Shape}
    {a b : Carrier s} {x₀ : DomPoint s} {f g : DomPoint s → ℝ}
    (ha : ValSound cfg cfg.prec s .sbool x₀ a f)
    (hb : ValSound cfg cfg.prec s .sbool x₀ b g) :
    ValSound cfg cfg.prec s .sbool x₀ (Carrier.max s a b) (fun y => max (f y) (g y)) := by
  refine valSound_of_sbool (Carrier.soundAt_max ha.soundAt_sbool hb.soundAt_sbool) ?_
  cases s with
  | nil => trivial
  | cons d ds =>
      intro hsm
      exact localContDiff_max_of_carrier ha.1 hb.1 ha.2 hb.2 hsm

private theorem mem_valInterval_eval0 {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {fDen : DomPoint s → ℝ → ℝ}
    (hvf : ValSound cfg cfg.prec s (.fn .real .real) x₀ vf fDen) :
    ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I →
      SInterval.mem cfg.prec (fDen x₀ x)
        (Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))) := fun I x hx =>
  Carrier.mem_valInterval
    ((hvf [] x₀ (Carrier.ofSInterval s I) (fun _ => x) rfl
      (valSound_ofSInterval hx x₀)).soundAt_real)

private theorem mem_valInterval_eval0_sbool {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {vp : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {pDen : DomPoint s → ℝ → ℝ}
    (hvp : ValSound cfg cfg.prec s (.fn .real .sbool) x₀ vp pDen) :
    ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I →
      SInterval.mem cfg.prec (pDen x₀ x)
        (Carrier.valInterval s (vp [] (Carrier.ofSInterval s I))) := fun I x hx =>
  Carrier.mem_valInterval
    ((hvp [] x₀ (Carrier.ofSInterval s I) (fun _ => x) rfl
      (valSound_ofSInterval hx x₀)).soundAt_sbool)

private theorem soundAt_collapseTail_eval1 {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {fDen : DomPoint s → ℝ → ℝ}
    (hvf : ValSound cfg cfg.prec s (.fn .real .real) x₀ vf fDen) :
    ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem cfg.prec t₀ I →
      SoundAt cfg.prec [1] (Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I)))
        (t₀, ()) (fun q => fDen x₀ q.1) := fun I t₀ ht =>
  soundAt_collapseTail ((hvf [1] (t₀, x₀) (Carrier.varBox cfg.prec 1 I) (fun (t, _) => t) rfl
    (valSound_varBox 1 ht)).1)

private theorem valSmooth_evalGaussianIntegral {cfg : EvalConfig} {s : Shape}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} :
    ValSmooth s (evalGaussianIntegral cfg s vf) x₀ f := by
  unfold evalGaussianIntegral
  exact valSmooth_nonsmoothValue

private theorem valSmooth_evalGammaExpectation {cfg : EvalConfig} {s : Shape}
    {vα : Carrier s} {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} :
    ValSmooth s (evalGammaExpectation cfg s vα vf) x₀ f := by
  unfold evalGammaExpectation
  exact valSmooth_nonsmoothValue

private theorem valSmooth_evalPoissonExpectation {cfg : EvalConfig} {s : Shape}
    {vlam : Carrier s} {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} :
    ValSmooth s (evalPoissonExpectation cfg s vlam vf) x₀ f := by
  unfold evalPoissonExpectation
  exact valSmooth_nonsmoothValue

/-! ### 8. Main Soundness Theorems (`eval_sound`, `eval_sound_pure`) -/

/-- Fundamental soundness theorem, restricted to the domain carried by the regularity proof. -/
theorem eval_sound_on (cfg : EvalConfig) (s : Shape) {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (x₀ : DomPoint s)
    (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (henv : EnvSound cfg cfg.prec s x₀ env envDen)
    {dom : Option (Set ℝ)} (hreg : TermRegularOn cfg s x₀ dom t env envDen) :
    ValSoundOn cfg cfg.prec dom s τ x₀ (eval cfg s t env) (fun y => t.denote (envDen y)) := by
  induction t generalizing s dom with
  | var m =>
      refine ValSoundOn.of_valSound ?_
      exact henv m
  | @lam Γ α β body ih =>
      have hbody : ∀ (ext : Shape) (y₀ : DomPoint (ext ++ s)) (varg : Val cfg (ext ++ s) α)
          (argDen : DomPoint (ext ++ s) → α.denote),
          DomPoint.dropPrefix ext s y₀ = x₀ → ValSound cfg cfg.prec (ext ++ s) α y₀ varg argDen →
          DomGuard dom α (argDen y₀) →
          ValSound cfg cfg.prec (ext ++ s) β y₀
            (eval cfg (ext ++ s) body (.cons varg (env.liftPrefix ext s)))
            (fun y => body.denote (.cons (argDen y) (envDen (DomPoint.dropPrefix ext s y)))) :=
        fun ext y₀ varg argDen hdrop harg hguard =>
          ih (ext ++ s) y₀ (.cons varg (env.liftPrefix ext s))
            (fun y => .cons (argDen y) (envDen (DomPoint.dropPrefix ext s y)))
            (EnvSound.cons harg (envSound_liftPrefix ext s hdrop henv))
            (hreg ext y₀ varg argDen hdrop harg hguard)
      cases dom with
      | none =>
          intro ext y₀ varg argDen hdrop harg
          exact hbody ext y₀ varg argDen hdrop harg trivial
      | some A =>
          cases α with
          | real =>
              intro ext y₀ varg argDen hdrop harg hA
              exact hbody ext y₀ varg argDen hdrop harg hA
          | _ =>
              intro ext y₀ varg argDen hdrop harg
              exact hbody ext y₀ varg argDen hdrop harg trivial
  | app f a ihf iha =>
      refine ValSoundOn.of_valSound ?_
      have hf := (ihf s x₀ env envDen henv hreg.1).toValSound
      have ha := (iha s x₀ env envDen henv hreg.2).toValSound
      exact hf [] x₀ (eval cfg s a env) (fun y => a.denote (envDen y)) rfl ha
  | letE e body ihe ihb =>
      refine ValSoundOn.of_valSound ?_
      have he := (ihe s x₀ env envDen henv hreg.1).toValSound
      exact ihb s x₀ (.cons (eval cfg s e env) env)
        (fun y => .cons (e.denote (envDen y)) (envDen y))
        (EnvSound.cons he henv) hreg.2
  | unitLit =>
      refine ValSoundOn.of_valSound ?_
      trivial
  | pair a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      exact ⟨(iha s x₀ env envDen henv hreg.1).toValSound, (ihb s x₀ env envDen henv hreg.2).toValSound⟩
  | fst p ih =>
      refine ValSoundOn.of_valSound ?_
      exact ((ih s x₀ env envDen henv hreg).toValSound).1
  | snd p ih =>
      refine ValSoundOn.of_valSound ?_
      exact ((ih s x₀ env envDen henv hreg).toValSound).2
  | ratLit q =>
      refine ValSoundOn.of_valSound ?_
      refine valSound_of_real (Carrier.soundAt_ofRat cfg.prec s q x₀) ?_
      cases s with
      | nil => trivial
      | cons _ _ => intro _; exact localContDiff_const _
  | pi =>
      refine ValSoundOn.of_valSound ?_
      refine valSound_of_real
        (Carrier.soundAt_pi cfg.prec (SInterval.defaultTerms cfg.prec) s x₀) ?_
      cases s with
      | nil => trivial
      | cons _ _ => intro _; exact localContDiff_const _
  | intLit n =>
      refine ValSoundOn.of_valSound ?_
      exact Filter.EventuallyEq.rfl
  | intToReal e ih =>
      refine ValSoundOn.of_valSound ?_
      have he := (ih s x₀ env envDen henv hreg).toValSound
      have heCast : (fun _ : DomPoint s => ((eval cfg s e env : Int) : ℝ)) =ᶠ[nhds x₀]
          (fun y => (Term.intToReal e).denote (envDen y)) :=
        he.mono fun y hy => by
          dsimp only [Term.denote]
          exact congrArg (Int.cast : Int → ℝ) hy.symm
      refine valSound_congr (τ := .real) heCast ?_
      exact valSound_ofSInterval
        (by simpa using SInterval.mem_ofInt cfg.prec (eval cfg s e env)) x₀
  | intAdd a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      have ha := (iha s x₀ env envDen henv hreg.1).toValSound
      have hb := (ihb s x₀ env envDen henv hreg.2).toValSound
      filter_upwards [ha, hb] with y hya hyb
      simp [Term.denote, eval, hya, hyb]
  | intSub a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      have ha := (iha s x₀ env envDen henv hreg.1).toValSound
      have hb := (ihb s x₀ env envDen henv hreg.2).toValSound
      filter_upwards [ha, hb] with y hya hyb
      simp [Term.denote, eval, hya, hyb]
  | intMul a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      have ha := (iha s x₀ env envDen henv hreg.1).toValSound
      have hb := (ihb s x₀ env envDen henv hreg.2).toValSound
      filter_upwards [ha, hb] with y hya hyb
      simp [Term.denote, eval, hya, hyb]
  | intLe a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      have ha := (iha s x₀ env envDen henv hreg.1).toValSound
      have hb := (ihb s x₀ env envDen henv hreg.2).toValSound
      filter_upwards [ha, hb] with y hya hyb
      simp [Term.denote, eval, hya, hyb]
  | intEq a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      have ha := (iha s x₀ env envDen henv hreg.1).toValSound
      have hb := (ihb s x₀ env envDen henv hreg.2).toValSound
      filter_upwards [ha, hb] with y hya hyb
      simp [Term.denote, eval, hya, hyb]
  | boolLit b =>
      refine ValSoundOn.of_valSound ?_
      exact Filter.EventuallyEq.rfl
  | ifBool c t e ihc iht ihe =>
      refine ValSoundOn.of_valSound ?_
      have hc := (ihc s x₀ env envDen henv hreg.1).toValSound
      rcases hreg with ⟨_, hbr⟩
      dsimp only [eval]
      by_cases hcond : eval cfg s c env = true
      · simp only [hcond, ↓reduceIte] at hbr ⊢
        have ht := iht s x₀ env envDen henv hbr
        have heq : (fun y => t.denote (envDen y)) =ᶠ[nhds x₀]
            (fun y => if c.denote (envDen y) then t.denote (envDen y) else e.denote (envDen y)) := by
          filter_upwards [hc] with y hy
          simp [hy, hcond]
        exact valSound_congr heq ht
      · have hcond' : eval cfg s c env = false := Bool.eq_false_iff.mpr hcond
        simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hbr ⊢
        have he := ihe s x₀ env envDen henv hbr
        have heq : (fun y => e.denote (envDen y)) =ᶠ[nhds x₀]
            (fun y => if c.denote (envDen y) then t.denote (envDen y) else e.denote (envDen y)) := by
          filter_upwards [hc] with y hy
          simp [hy, hcond']
        exact valSound_congr heq he
  | natRec n z step ihz ihs =>
      refine ValSoundOn.of_valSound ?_
      have hz := (ihz s x₀ env envDen henv hreg.1).toValSound
      have hstep := (ihs s x₀ env envDen henv hreg.2).toValSound
      clear hreg
      dsimp only [eval, Term.denote]
      induction n with
      | zero => exact hz
      | succ k ihk =>
          exact (hstep [] x₀ (k : Int) (fun _ => (k : Int)) rfl Filter.EventuallyEq.rfl)
            [] x₀ _ _ rfl ihk
  | unaryOp op e ih =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_evalUnaryOp ((ih s x₀ env envDen henv hreg).toValSound)
  | binaryOp op a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_evalBinaryOp
        ((iha s x₀ env envDen henv hreg.1).toValSound) ((ihb s x₀ env envDen henv hreg.2).toValSound)
  | powNat n e ih =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_evalPowNat ((ih s x₀ env envDen henv hreg).toValSound)
  | sboolLit b =>
      refine ValSoundOn.of_valSound ?_
      cases b
      · refine valSound_neg_sbool (valSound_of_sbool (Carrier.soundAt_one cfg.prec s x₀) ?_)
        cases s with
        | nil => trivial
        | cons _ _ => intro _; exact localContDiff_const _
      · refine valSound_of_sbool (Carrier.soundAt_one cfg.prec s x₀) ?_
        cases s with
        | nil => trivial
        | cons _ _ => intro _; exact localContDiff_const _
  | ltReal a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_real_sub_sbool
        ((ihb s x₀ env envDen henv hreg.2).toValSound) ((iha s x₀ env envDen henv hreg.1).toValSound)
  | gtReal a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_real_sub_sbool
        ((iha s x₀ env envDen henv hreg.1).toValSound) ((ihb s x₀ env envDen henv hreg.2).toValSound)
  | sNot x ih =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_neg_sbool ((ih s x₀ env envDen henv hreg).toValSound)
  | sAnd a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_min_sbool
        ((iha s x₀ env envDen henv hreg.1).toValSound) ((ihb s x₀ env envDen henv hreg.2).toValSound)
  | sOr a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_max_sbool
        ((iha s x₀ env envDen henv hreg.1).toValSound) ((ihb s x₀ env envDen henv hreg.2).toValSound)
  | deriv f x ihf ihx =>
      refine ValSoundOn.of_valSound ?_
      have hdv := valSound_evalDeriv (cfg := cfg) 1
        ((ihf s x₀ env envDen henv hreg.1).toValSound) ((ihx s x₀ env envDen henv hreg.2).toValSound)
      refine valSound_congr (τ := .real) (Filter.Eventually.of_forall fun y => ?_) hdv
      simp only [Term.denote, iteratedDeriv_one]
  | nthDeriv n f x ihf ihx =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_evalDeriv (cfg := cfg) n
        ((ihf s x₀ env envDen henv hreg.1).toValSound) ((ihx s x₀ env envDen henv hreg.2).toValSound)
  | integral01 f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont, hsmooth_cond⟩
      exact valSound_evalIntegral01 (ih s x₀ env envDen henv hreg_f) hcont hsmooth_cond
  | max01 f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont⟩
      have hf := (ih s x₀ env envDen henv hreg_f).toValSound
      exact valSound_nonsmooth_real
        (Smooth.Optimize.mem_max01 (mem_valInterval_eval0 hf) (soundAt_collapseTail_eval1 hf) hcont)
  | min01 f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont⟩
      have hf := (ih s x₀ env envDen henv hreg_f).toValSound
      exact valSound_nonsmooth_real
        (Smooth.Optimize.mem_min01 (mem_valInterval_eval0 hf) (soundAt_collapseTail_eval1 hf) hcont)
  | argmax01 f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont⟩
      have hf := (ih s x₀ env envDen henv hreg_f).toValSound
      exact valSound_nonsmooth_real
        (Smooth.Optimize.mem_sInf_argmax01 (mem_valInterval_eval0 hf) (soundAt_collapseTail_eval1 hf) hcont)
  | argmin01 f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont⟩
      have hf := (ih s x₀ env envDen henv hreg_f).toValSound
      exact valSound_nonsmooth_real
        (Smooth.Optimize.mem_sInf_argmin01 (mem_valInterval_eval0 hf) (soundAt_collapseTail_eval1 hf) hcont)
  | forall01 p ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_p, hcont⟩
      have hp := (ih s x₀ env envDen henv hreg_p).toValSound
      exact valSound_nonsmooth_sbool
        (Smooth.Optimize.mem_forall01 (mem_valInterval_eval0_sbool hp) hcont)
  | exists01 p ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_p, hcont⟩
      have hp := (ih s x₀ env envDen henv hreg_p).toValSound
      exact valSound_nonsmooth_sbool
        (Smooth.Optimize.mem_exists01 (mem_valInterval_eval0_sbool hp) hcont)
  | cutRoot f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont, hdiff, hmono, hroot⟩
      have hf := (ih s x₀ env envDen henv hreg_f).toValSound
      have hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I →
          SInterval.mem cfg.prec ((f.denote (envDen x₀)) x)
            (Carrier.valInterval s ((eval cfg s f env) [] (Carrier.ofSInterval s I))) :=
        mem_valInterval_eval0 hf
      have hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I →
          SInterval.mem cfg.prec (_root_.deriv (f.denote (envDen x₀)) x)
            (Carrier.extractDeriv cfg.prec 1
              (Carrier.collapseTail 1 s ((eval cfg s f env) [1] (Carrier.varBox cfg.prec 1 I)))) := by
        intro I x hx
        have hex := Carrier.soundAt_extractDeriv (soundAt_collapseTail_eval1 hf I x hx)
        simpa [SoundAt, DomPoint.dropPrefix, iteratedDeriv_one] using hex
      apply valSound_nonsmooth_real
      dsimp only [eval, Term.denote]
      set fDen := f.denote (envDen x₀)
      set fI := fun I => Carrier.valInterval s ((eval cfg s f env) [] (Carrier.ofSInterval s I))
      set dfI := fun I =>
        Carrier.extractDeriv cfg.prec 1
          (Carrier.collapseTail 1 s ((eval cfg s f env) [1] (Carrier.varBox cfg.prec 1 I)))
      set S : Set ℝ := { x ∈ Set.Icc (0 : ℝ) 1 | fDen x ≤ 0 }
      set rStar : ℝ := sInf S
      change SInterval.mem cfg.prec rStar
        (if Smooth.Root.isNonposInterval (fI (SInterval.point 0)) then SInterval.zero
         else Smooth.Root.cutRoot cfg.prec cfg.rootSteps fI dfI)
      have hf0_mem : SInterval.mem cfg.prec (fDen 0) (fI (SInterval.point 0)) := by
        have h0 := BinaryGrid.value_zero cfg.prec
        rw [← h0]
        exact hfI (SInterval.point 0) (BinaryGrid.value cfg.prec 0)
          ((SInterval.mem_point_iff cfg.prec (BinaryGrid.value cfg.prec 0) 0).2 rfl)
      by_cases hnp0 : Smooth.Root.isNonposInterval (fI (SInterval.point 0)) = true
      · simp only [hnp0, ↓reduceIte]
        have hf0 : fDen 0 ≤ 0 := Smooth.Root.nonpos_of_isNonposInterval hnp0 hf0_mem
        have hr0 : rStar = 0 :=
          le_antisymm (csInf_le ⟨0, fun _ hx => hx.1.1⟩ ⟨⟨le_rfl, zero_le_one⟩, hf0⟩)
            (le_csInf ⟨0, ⟨le_rfl, zero_le_one⟩, hf0⟩ fun _ hx => hx.1.1)
        rw [hr0]
        simp [SInterval.mem_zero_iff]
      · simp only [hnp0, Bool.false_eq_true, ↓reduceIte]
        by_cases hf0_pos : 0 < fDen 0
        · have hS_closed : IsClosed S := by
            have hEq : S = Set.Icc 0 1 ∩ fDen ⁻¹' Set.Iic 0 := by ext x; simp [S]
            rw [hEq]
            exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          have hr_mem_S : rStar ∈ S := hS_closed.csInf_mem hroot ⟨0, fun _ hx => hx.1.1⟩
          have hr_icc : rStar ∈ Set.Icc (0 : ℝ) 1 := hr_mem_S.1
          have hr_le : fDen rStar ≤ 0 := hr_mem_S.2
          have hr_lt : ∀ x ∈ Set.Ico (0 : ℝ) rStar, 0 < fDen x := by
            intro x hx
            by_contra hnot
            have hle : rStar ≤ x := csInf_le ⟨0, fun _ hx => hx.1.1⟩
              ⟨⟨hx.1, hx.2.le.trans hr_icc.2⟩, not_lt.mp hnot⟩
            linarith [hx.2]
          have hr_pos : 0 < rStar := by
            by_contra hnot
            have hr0 : rStar = 0 := le_antisymm (not_lt.mp hnot) hr_icc.1
            rw [hr0] at hr_le
            linarith
          have hr_ge : 0 ≤ fDen rStar := by
            have hsub : nhdsWithin rStar (Set.Iio rStar) ≤ nhdsWithin rStar (Set.Icc (0 : ℝ) 1) := by
              rw [nhdsWithin_le_iff]
              exact Filter.mem_of_superset (Ioo_mem_nhdsLT hr_pos)
                (fun x hx => ⟨hx.1.le, hx.2.le.trans hr_icc.2⟩)
            have htend : Filter.Tendsto fDen (nhdsWithin rStar (Set.Iio rStar)) (nhds (fDen rStar)) :=
              (hcont rStar hr_icc).tendsto.mono_left hsub
            have hev : ∀ᶠ x in nhdsWithin rStar (Set.Iio rStar), 0 ≤ fDen x := by
              filter_upwards [Ioo_mem_nhdsLT hr_pos] with x hx
              exact (hr_lt x ⟨hx.1.le, hx.2⟩).le
            exact ge_of_tendsto htend hev
          exact Smooth.Root.mem_cutRoot_of_monotone hr_icc (le_antisymm hr_le hr_ge)
            hcont hdiff hfI hdfI hmono
        · have hf0_le : fDen 0 ≤ 0 := not_lt.mp hf0_pos
          have hr0 : rStar = 0 :=
            le_antisymm (csInf_le ⟨0, fun _ hx => hx.1.1⟩ ⟨⟨le_rfl, zero_le_one⟩, hf0_le⟩)
              (le_csInf ⟨0, ⟨le_rfl, zero_le_one⟩, hf0_le⟩ fun _ hx => hx.1.1)
          rw [hr0]
          by_cases hf0_eq : fDen 0 = 0
          · exact Smooth.Root.mem_cutRoot_of_monotone ⟨le_rfl, zero_le_one⟩ hf0_eq
              hcont hdiff hfI hdfI hmono
          · have hf0_lt : fDen 0 < 0 := lt_of_le_of_ne hf0_le hf0_eq
            have hneg_false : Smooth.Root.isStrictNeg (fI (SInterval.point 0)) = false := by
              by_contra hneg
              have hneg' : Smooth.Root.isStrictNeg (fI (SInterval.point 0)) = true := by
                cases h : Smooth.Root.isStrictNeg (fI (SInterval.point 0)) <;> simp_all
              simp only [Smooth.Root.isStrictNeg, SInterval.isNeg, Bool.and_eq_true] at hneg'
              have hnp' : Smooth.Root.isNonposInterval (fI (SInterval.point 0)) = true := by
                simp only [Smooth.Root.isNonposInterval, Bool.and_eq_true, hneg'.1, true_and]
                cases hhi' : (fI (SInterval.point 0)).hi with
                | negInf => simp [EBound.isNonpos]
                | posInf =>
                    have h2 := hneg'.2
                    rw [hhi'] at h2
                    simp [EBound.isNeg] at h2
                | finite b =>
                    have h2 := hneg'.2
                    rw [hhi'] at h2
                    have hb : b < 0 := by simpa [EBound.isNeg] using h2
                    simp [EBound.isNonpos, hb.le]
              exact hnp0 hnp'
            have hpos_false : Smooth.Root.isStrictPos (fI (SInterval.point 0)) = false := by
              by_contra hpos
              have hpos' : Smooth.Root.isStrictPos (fI (SInterval.point 0)) = true := by
                cases h : Smooth.Root.isStrictPos (fI (SInterval.point 0)) <;> simp_all
              have h0gt := Smooth.Root.pos_of_isStrictPos hpos' hf0_mem
              linarith
            have hcut_eq : Smooth.Root.cutRoot cfg.prec cfg.rootSteps fI dfI =
                ⟨.finite 0, .finite (BinaryGrid.scale cfg.prec)⟩ := by
              unfold Smooth.Root.cutRoot Smooth.Root.cutRootOn
              have hnot : ¬ (BinaryGrid.scale cfg.prec < 0) :=
                not_lt.mpr (BinaryGrid.scale_pos cfg.prec).le
              simp only [hnot, ↓reduceIte, hneg_false, Bool.false_and, hpos_false, Bool.false_eq_true]
            rw [hcut_eq]
            exact SInterval.mem_unitInterval le_rfl zero_le_one
  | firstRoot f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont, hdiff, hroot⟩
      have hf := (ih s x₀ env envDen henv hreg_f).toValSound
      have hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I →
          SInterval.mem cfg.prec ((f.denote (envDen x₀)) x)
            (Carrier.valInterval s ((eval cfg s f env) [] (Carrier.ofSInterval s I))) :=
        mem_valInterval_eval0 hf
      have hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I →
          SInterval.mem cfg.prec (_root_.deriv (f.denote (envDen x₀)) x)
            (Carrier.extractDeriv cfg.prec 1
              (Carrier.collapseTail 1 s ((eval cfg s f env) [1] (Carrier.varBox cfg.prec 1 I)))) := by
        intro I x hx
        have hex := Carrier.soundAt_extractDeriv (soundAt_collapseTail_eval1 hf I x hx)
        simpa [SoundAt, DomPoint.dropPrefix, iteratedDeriv_one] using hex
      apply valSound_nonsmooth_real
      dsimp only [eval, Term.denote]
      have hm := Smooth.Root.mem_firstRoot (p := cfg.prec) (scanDepth := min cfg.rootSteps 12)
        (refineSteps := cfg.rootSteps) hcont hdiff hfI hdfI
      set r := Smooth.Root.firstRoot cfg.prec (min cfg.rootSteps 12) cfg.rootSteps
        (fun I => Carrier.valInterval s ((eval cfg s f env) [] (Carrier.ofSInterval s I)))
        (fun I => Carrier.extractDeriv cfg.prec 1
          (Carrier.collapseTail 1 s ((eval cfg s f env) [1] (Carrier.varBox cfg.prec 1 I))))
      change SInterval.mem cfg.prec _ (if r.status == .positive then SInterval.zero else r.bracket)
      have hnotpos : r.status ≠ .positive := by
        intro hpos
        rcases hroot with ⟨x, hx_icc, hx_le⟩
        have := hm.1 hpos x hx_icc
        linarith
      have hiff : (r.status == .positive) = false := by
        cases hst : r.status <;> simp_all
      simp only [hiff, Bool.false_eq_true, ↓reduceIte] at *
      exact hm.2.2.2 hroot hnotpos
  | gaussianIntegral f ih =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_of_real
        (soundAt_evalGaussianIntegral ((ih s x₀ env envDen henv hreg).toValSound))
        valSmooth_evalGaussianIntegral
  | gammaExpectation α f iha ihf =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_of_real
        (soundAt_evalGammaExpectation
          ((iha s x₀ env envDen henv hreg.1).toValSound).soundAt_real ((ihf s x₀ env envDen henv hreg.2).toValSound))
        valSmooth_evalGammaExpectation
  | poissonExpectation rate f ihr ihf =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_of_real
        (soundAt_evalPoissonExpectation
          ((ihr s x₀ env envDen henv hreg.1).toValSound).soundAt_real ((ihf s x₀ env envDen henv hreg.2).toValSound))
        valSmooth_evalPoissonExpectation

/-- Fundamental soundness theorem with explicit `TermRegularWith` regularity hypothesis. -/
theorem eval_sound_with (cfg : EvalConfig) (s : Shape) {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (x₀ : DomPoint s)
    (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (henv : EnvSound cfg cfg.prec s x₀ env envDen)
    (hreg : TermRegularWith cfg s x₀ t env envDen) :
    ValSound cfg cfg.prec s τ x₀ (eval cfg s t env) (fun y => t.denote (envDen y)) :=
  eval_sound_on cfg s t x₀ env envDen henv hreg

/-- Fundamental soundness theorem for `Smooth.Lang.eval` against `Term.denote`. -/
theorem eval_sound (cfg : EvalConfig) (s : Shape) {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (x₀ : DomPoint s)
    (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (henv : EnvSound cfg cfg.prec s x₀ env envDen)
    (hreg : TermRegular cfg s t envDen) :
    ValSound cfg cfg.prec s τ x₀ (eval cfg s t env) (fun y => t.denote (envDen y)) :=
  eval_sound_with cfg s t x₀ env envDen henv (termRegularWith_of_termRegular henv hreg)

/-- Unconditional soundness for pure/elementary/higher-order-derivative/expectation terms,
    requiring zero regularity side conditions. -/
theorem eval_sound_pure (cfg : EvalConfig) (s : Shape) {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (hpure : IsPureTerm t = true) (x₀ : DomPoint s)
    (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (henv : EnvSound cfg cfg.prec s x₀ env envDen) :
    ValSound cfg cfg.prec s τ x₀ (eval cfg s t env) (fun y => t.denote (envDen y)) :=
  eval_sound cfg s t x₀ env envDen henv (termRegular_of_isPureTerm t hpure envDen)

/-! ### 9. Closed-Term Regularity Helpers & Reflection API -/

theorem termRegular_integral01_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.integral01 f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  refine ⟨.of_with (termRegularWith_of_isPureTerm f hpure [] () env _), hcont, fun _ => ?_⟩
  simpa [Smooth.Integral.ParamSmoothOn] using hcont

theorem termRegular_max01_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.max01 f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm f hpure [] () env _, hcont⟩

theorem termRegular_min01_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.min01 f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm f hpure [] () env _, hcont⟩

theorem termRegular_argmax01_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.argmax01 f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm f hpure [] () env _, hcont⟩

theorem termRegular_argmin01_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.argmin01 f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm f hpure [] () env _, hcont⟩

theorem termRegular_forall01_closed {cfg : EvalConfig} {p : Term [] (.fn .real .sbool)}
    (hpure : IsPureTerm p = true)
    (hcont : ContinuousOn (p.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.forall01 p) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm p hpure [] () env _, hcont⟩

theorem termRegular_exists01_closed {cfg : EvalConfig} {p : Term [] (.fn .real .sbool)}
    (hpure : IsPureTerm p = true)
    (hcont : ContinuousOn (p.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.exists01 p) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm p hpure [] () env _, hcont⟩

theorem termRegular_cutRoot_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1))
    (hdiff : DifferentiableOn ℝ (f.denote .nil) (Set.Ioo (0 : ℝ) 1))
    (hmono : MonotoneOn (f.denote .nil) (Set.Icc (0 : ℝ) 1) ∨
      AntitoneOn (f.denote .nil) (Set.Icc (0 : ℝ) 1))
    (hroot : ∃ t ∈ Set.Icc (0 : ℝ) 1, (f.denote .nil) t ≤ 0) :
    TermRegular cfg [] (.cutRoot f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm f hpure [] () env _, hcont, hdiff, hmono, hroot⟩

theorem termRegular_firstRoot_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1))
    (hdiff : DifferentiableOn ℝ (f.denote .nil) (Set.Ioo (0 : ℝ) 1))
    (hroot : ∃ t ∈ Set.Icc (0 : ℝ) 1, (f.denote .nil) t ≤ 0) :
    TermRegular cfg [] (.firstRoot f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm f hpure [] () env _, hcont, hdiff, hroot⟩

/-- Evaluate a closed `.real` term to an enclosing `SInterval`. -/
def evalClosed (cfg : EvalConfig) (t : Term [] .real) : SInterval :=
  eval cfg [] t .nil

/-- Evaluate a closed `.sbool` term to an enclosing `SInterval`. -/
def evalClosedSBool (cfg : EvalConfig) (t : Term [] .sbool) : SInterval :=
  eval cfg [] t .nil

/-- Computable kernel-checkable bound checker for closed `.real` terms. -/
def checkClosedBound (cfg : EvalConfig) (t : Term [] .real) (lo hi : Rat) : Bool :=
  Smooth.Cert.checkRealBound cfg.prec (evalClosed cfg t) lo hi

/-- Computable kernel-checkable strict positivity checker for closed `.real` terms. -/
def checkClosedPos (cfg : EvalConfig) (t : Term [] .real) : Bool :=
  Smooth.Cert.checkRealPos (evalClosed cfg t)

/-- Computable kernel-checkable strict positivity checker for closed `.sbool` terms. -/
def checkClosedSBoolPos (cfg : EvalConfig) (t : Term [] .sbool) : Bool :=
  Smooth.Cert.checkRealPos (evalClosedSBool cfg t)

theorem mem_Icc_of_checkClosedBound {cfg : EvalConfig} {t : Term [] .real} {lo hi : Rat}
    (hreg : TermRegular cfg [] t (fun _ => .nil))
    (hchk : checkClosedBound cfg t lo hi = true) :
    t.denote .nil ∈ Set.Icc (lo : ℝ) (hi : ℝ) :=
  Smooth.Cert.mem_Icc_of_checkRealBound hchk
    (eval_sound cfg [] t () .nil (fun _ => .nil) (EnvSound.nil _) hreg)

theorem mem_Icc_of_checkClosedBound_pure {cfg : EvalConfig} {t : Term [] .real} {lo hi : Rat}
    (hpure : IsPureTerm t = true)
    (hchk : checkClosedBound cfg t lo hi = true) :
    t.denote .nil ∈ Set.Icc (lo : ℝ) (hi : ℝ) :=
  mem_Icc_of_checkClosedBound (termRegular_of_isPureTerm t hpure _) hchk

theorem pos_of_checkClosedPos {cfg : EvalConfig} {t : Term [] .real}
    (hreg : TermRegular cfg [] t (fun _ => .nil))
    (hpos : checkClosedPos cfg t = true) :
    0 < t.denote .nil :=
  Smooth.Cert.pos_of_checkRealPos hpos
    (eval_sound cfg [] t () .nil (fun _ => .nil) (EnvSound.nil _) hreg)

theorem pos_of_checkClosedPos_pure {cfg : EvalConfig} {t : Term [] .real}
    (hpure : IsPureTerm t = true)
    (hpos : checkClosedPos cfg t = true) :
    0 < t.denote .nil :=
  pos_of_checkClosedPos (termRegular_of_isPureTerm t hpure _) hpos

theorem pos_of_checkClosedSBoolPos {cfg : EvalConfig} {t : Term [] .sbool}
    (hreg : TermRegular cfg [] t (fun _ => .nil))
    (hpos : checkClosedSBoolPos cfg t = true) :
    0 < t.denote .nil :=
  Smooth.Cert.pos_of_checkRealPos hpos
    (eval_sound cfg [] t () .nil (fun _ => .nil) (EnvSound.nil _) hreg)

theorem pos_of_checkClosedSBoolPos_pure {cfg : EvalConfig} {t : Term [] .sbool}
    (hpure : IsPureTerm t = true)
    (hpos : checkClosedSBoolPos cfg t = true) :
    0 < t.denote .nil :=
  pos_of_checkClosedSBoolPos (termRegular_of_isPureTerm t hpure _) hpos

/-! ### 10. Concrete Kernel-Checked Reflection Examples -/

/-- Closed term computing `Real.sqrt 2`. -/
def termSqrt2 : Term [] .real :=
  .unaryOp .sqrt (.ratLit 2)

theorem check_termSqrt2 :
    checkClosedBound { prec := 24 } termSqrt2 (141 / 100) (142 / 100) = true := by
  decide +kernel

theorem termSqrt2_mem_Icc :
    termSqrt2.denote .nil ∈ Set.Icc ((141 / 100 : Rat) : ℝ) ((142 / 100 : Rat) : ℝ) :=
  mem_Icc_of_checkClosedBound_pure (by decide) check_termSqrt2

/-- Closed term computing the 3rd derivative of `fun x => Real.sin (Real.exp x)` at `0`. -/
def termThirdDerivSinExp : Term [] .real :=
  .nthDeriv 3 (.lam (.unaryOp .sin (.unaryOp .exp (.var .here)))) (.ratLit 0)

theorem check_termThirdDerivSinExp :
    checkClosedBound { prec := 24 } termThirdDerivSinExp (-253 / 100) (-252 / 100) = true := by
  decide +kernel

theorem termThirdDerivSinExp_mem_Icc :
    termThirdDerivSinExp.denote .nil ∈
      Set.Icc ((-253 / 100 : Rat) : ℝ) ((-252 / 100 : Rat) : ℝ) :=
  mem_Icc_of_checkClosedBound_pure (by decide) check_termThirdDerivSinExp

/-- Closed term computing the 1st derivative of `fun x => x ^ 3` at `2`. -/
def termDerivCube : Term [] .real :=
  .deriv (.lam (.powNat 3 (.var .here))) (.ratLit 2)

theorem check_termDerivCube :
    checkClosedBound { prec := 24 } termDerivCube (1199 / 100) (1201 / 100) = true := by
  decide +kernel

theorem termDerivCube_mem_Icc :
    termDerivCube.denote .nil ∈ Set.Icc ((1199 / 100 : Rat) : ℝ) ((1201 / 100 : Rat) : ℝ) :=
  mem_Icc_of_checkClosedBound_pure (by decide) check_termDerivCube

/-- Closed term computing `∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2)`. -/
def termIntegralExpNegSq : Term [] .real :=
  .integral01 (.lam (.unaryOp .exp (.unaryOp .neg (.powNat 2 (.var .here)))))

theorem check_termIntegralExpNegSq :
    checkClosedBound { prec := 16, quadDepth := 3 } termIntegralExpNegSq (70 / 100) (79 / 100) = true := by
  decide +kernel

theorem termIntegralExpNegSq_mem_Icc :
    termIntegralExpNegSq.denote .nil ∈
      Set.Icc ((70 / 100 : Rat) : ℝ) ((79 / 100 : Rat) : ℝ) := by
  refine mem_Icc_of_checkClosedBound (termRegular_integral01_closed (by decide) ?_)
    check_termIntegralExpNegSq
  have hfun :
      (Term.lam (.unaryOp .exp (.unaryOp .neg (.powNat 2 (.var .here)))) : Term [] (.fn .real .real)).denote
        .nil = fun x => Real.exp (-(x ^ 2)) := by
    funext x
    simp [Term.denote, UnaryOp.denote, DenoteEnv.lookup]
  rw [hfun]
  fun_prop

/-- Closed `.sbool` term asserting `∀ x ∈ [0, 1], x < Real.exp x`. -/
def termForallExpGtId : Term [] .sbool :=
  .forall01 (.lam (.gtReal (.unaryOp .exp (.var .here)) (.var .here)))

theorem check_termForallExpGtId :
    checkClosedSBoolPos { prec := 16, optSteps := 16 } termForallExpGtId = true := by
  decide +kernel

theorem termForallExpGtId_pos : 0 < termForallExpGtId.denote .nil := by
  refine pos_of_checkClosedSBoolPos (termRegular_forall01_closed (by decide) ?_)
    check_termForallExpGtId
  have hfun :
      (Term.lam (.gtReal (.unaryOp .exp (.var .here)) (.var .here)) : Term [] (.fn .real .sbool)).denote
        .nil = fun x => Real.exp x - x := by
    funext x
    simp [Term.denote, UnaryOp.denote, DenoteEnv.lookup]
  rw [hfun]
  fun_prop

theorem check_termIntegralExpNegSq_tight :
    checkClosedBound { prec := 24, quadDepth := 3, quadOrder := 6 }
      termIntegralExpNegSq (7468 / 10000) (7469 / 10000) = true := by
  decide +kernel

theorem termIntegralExpNegSq_tight_mem_Icc :
    (∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2))) ∈
      Set.Icc (7468 / 10000 : ℝ) (7469 / 10000) := by
  have hmem : termIntegralExpNegSq.denote .nil ∈
      Set.Icc ((7468 / 10000 : Rat) : ℝ) ((7469 / 10000 : Rat) : ℝ) :=
    mem_Icc_of_checkClosedBound
      (termRegular_integral01_closed (by decide) (by
        have hfun :
            (Term.lam (.unaryOp .exp (.unaryOp .neg (.powNat 2 (.var .here)))) :
              Term [] (.fn .real .real)).denote .nil = fun x => Real.exp (-(x ^ 2)) := by
          funext x
          simp [Term.denote, UnaryOp.denote, DenoteEnv.lookup]
        rw [hfun]
        fun_prop))
      check_termIntegralExpNegSq_tight
  have hden : termIntegralExpNegSq.denote .nil = ∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2)) := by
    simp [termIntegralExpNegSq, Term.denote, UnaryOp.denote, DenoteEnv.lookup]
  rw [hden] at hmem
  norm_num at hmem ⊢
  exact hmem

/-- Closed term computing `iteratedDeriv 2 (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1`. -/
def termSecondDerivIntegralExpMul : Term [] .real :=
  .nthDeriv 2
    (.lam (.integral01 (.lam (.unaryOp .exp (.binaryOp .mul (.var (.there .here)) (.var .here))))))
    (.ratLit 1)

theorem check_termSecondDerivIntegralExpMul :
    checkClosedBound { prec := 24, quadDepth := 2, quadOrder := 4 }
      termSecondDerivIntegralExpMul (718 / 1000) (719 / 1000) = true := by
  decide +kernel

theorem termSecondDerivIntegralExpMul_mem_Icc :
    iteratedDeriv 2 (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1 ∈
      Set.Icc (718 / 1000 : ℝ) (719 / 1000) := by
  let cfg : EvalConfig := { prec := 24, quadDepth := 2, quadOrder := 4 }
  have hreg : TermRegular cfg [] termSecondDerivIntegralExpMul (fun _ => .nil) := by
    intro x₀ env _
    cases x₀
    dsimp only [termSecondDerivIntegralExpMul, TermRegularWith]
    refine ⟨?_, trivial⟩
    intro ext y₀ varg argDen _ harg _
    refine ⟨fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩, ?_, ?_⟩
    · simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
      fun_prop
    · cases ext with
      | nil =>
          intro _
          cases y₀
          simp only [List.nil_append, IntegralSmoothCond, Term.denote, UnaryOp.denote,
            BinaryOp.denote, DenoteEnv.lookup]
          fun_prop
      | cons d ds =>
          intro hsm
          have hvarg : Carrier.isFullySmooth (d :: ds ++ []) varg = true := by
            by_contra hnot
            have hstep : ∀ (m : Nat) (a : Carrier (m :: (d :: ds ++ []))),
                let res := eval cfg (m :: (d :: ds ++ []))
                  (.unaryOp .exp (.binaryOp .mul (.var (.there .here)) (.var .here)))
                  (.cons a (EvalEnv.liftPrefix [m] (d :: ds ++ [])
                    (.cons varg (env.liftPrefix (d :: ds) []))))
                res.smooth = false ∧
                (res.get ⟨0, Nat.zero_lt_succ m⟩).smooth = false := by
              intro m a
              have hlft : Carrier.isFullySmooth (m :: (d :: ds ++ []))
                  (Carrier.liftPrefix [m] (d :: ds ++ []) varg) = false := by
                by_contra hlt
                exact hnot (isFullySmooth_liftPrefix [m] (d :: ds ++ []) varg
                  (by cases h : Carrier.isFullySmooth _ _ <;> simp_all))
              have hmul : Carrier.isFullySmooth (m :: (d :: ds ++ []))
                  (evalBinaryOp cfg (m :: (d :: ds ++ [])) .mul
                    (Carrier.liftPrefix [m] (d :: ds ++ []) varg) a) = false := by
                simp only [evalBinaryOp, hlft, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  isFullySmooth_nonsmoothValue]
              dsimp only
              simp only [eval, EvalEnv.lookup, EvalEnv.liftPrefix, Val.liftPrefix,
                evalUnaryOp, hmul, Bool.false_eq_true, ↓reduceIte,
                Smooth.Optimize.nonsmoothValue, Jet.smooth_ofFn, Jet.get_ofFn]
              exact ⟨trivial, rfl⟩
            have hpart_ne := uniformPartition_ne_nil cfg.prec cfg.quadDepth
            have hres_sm : (evalIntegral01Raw cfg (d :: ds ++ [])
                (eval cfg (d :: ds ++ [])
                  (.lam (.unaryOp .exp (.binaryOp .mul (.var (.there .here)) (.var .here))))
                  (.cons varg (env.liftPrefix (d :: ds) [])))).smooth = false := by
              rw [evalIntegral01Raw_succ (m := 3) rfl]
              dsimp only [cfg, Smooth.Integral.integral01TaylorCarrier]
              refine sumTaylorCellsCarrier_smooth_false hpart_ne (fun c _ => ?_)
              have h1 := hstep 4 (Carrier.varBox 24 4 (Smooth.Integral.midInterval c.1 c.2))
              have h2 := hstep 5 (Carrier.varBox 24 5 ⟨.finite c.1, .finite c.2⟩)
              exact ⟨h1.1, h2.1, h2.2⟩
            have hs0 : (evalIntegral01Raw cfg (d :: ds ++ [])
                (eval cfg (d :: ds ++ [])
                  (.lam (.unaryOp .exp (.binaryOp .mul (.var (.there .here)) (.var .here))))
                  (.cons varg (env.liftPrefix (d :: ds) [])))).smooth = true :=
              Carrier.isSmooth_of_isFullySmooth hsm
            rw [hres_sm] at hs0
            exact Bool.noConfusion hs0
          obtain ⟨U, hUopen, hxU, hcd⟩ := localContDiff_open (harg.2 hvarg)
          refine ⟨Set.univ, U, isOpen_univ, Set.subset_univ _, ?_, ?_⟩
          · have hUmem : U ∈ @nhds (DomPoint (d :: ds ++ [])) (NormTop (d :: ds ++ [])) y₀ :=
              @IsOpen.mem_nhds (DomPoint (d :: ds ++ [])) (NormTop (d :: ds ++ [])) _ _ hUopen hxU
            unfold NormTop at hUmem
            rw [topologicalSpace_domPoint_eq (d :: ds ++ [])] at hUmem
            exact hUmem
          · dsimp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
            exact Real.contDiff_exp.comp_contDiffOn
              ((hcd.comp (contDiffOn_snd (s := Set.univ ×ˢ U)) fun _ h => h.2).mul
                (contDiffOn_fst (s := Set.univ ×ˢ U)))
  have hmem := mem_Icc_of_checkClosedBound hreg check_termSecondDerivIntegralExpMul
  have hden : termSecondDerivIntegralExpMul.denote .nil =
      iteratedDeriv 2 (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1 := by
    simp [termSecondDerivIntegralExpMul, Term.denote, UnaryOp.denote, BinaryOp.denote,
      DenoteEnv.lookup]
  rw [hden] at hmem
  norm_num at hmem ⊢
  exact hmem

end Smooth.Lang
