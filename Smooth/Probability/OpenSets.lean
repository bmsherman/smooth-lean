module

public import Smooth.Lang.Eval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

public section

/-!
# Valuations on Open Sets and One-Sided Event Probabilities (`Smooth.Probability.OpenSets`)

Probability is presented as a *valuation* on the lattice of opens. A smooth Boolean
`p : ℝ → SBool` denotes a real number whose sign is the truth value, so it carries two disjoint
open events, `{x | 0 < p x}` and `{x | p x < 0}`. Their common complement `{x | p x = 0}` is the
boundary, which no check in this file ever decides.

- `Valuation`, `Valuation.ofMeasure`, `Valuation.map`: valuations, the one induced by a Borel
  measure on a second-countable space (second countability gives Scott continuity for uncountable
  directed families), and pushforward along continuous maps.
- `trueEvent`, `falseEvent`, `compl_trueEvent_sup_falseEvent`: the events of a smooth Boolean.
- `checkEventLower`, `checkEventUpper`: kernel-reducible checkers. The first certifies `p > 0`
  on sorted grid cells and yields a lower bound on the event's mass. The second certifies
  `p < 0` on cells and yields an upper bound. Cells only ever witness a strict sign.
- `unitValuation_event_lower`, `unitValuation_event_upper`, `pushforward_valuation_lower`,
  `pushforward_valuation_upper`, `pushforward_event_lower`, `pushforward_event_upper`:
  one-sided valuation and measure bounds for `U ~ Uniform[0, 1]` and pushforward laws `f U`.
-/

namespace Smooth.Probability.OpenSets

open Smooth Smooth.Lang
open FloatLib.Numerics.Interval
open MeasureTheory TopologicalSpace Set
open scoped ENNReal

/-! ### Valuations -/

/-- A valuation on the opens of `X`: strict, monotone, modular and Scott-continuous.
Values lie in `ℝ≥0∞`, where suprema of directed families always exist. -/
structure Valuation (X : Type*) [TopologicalSpace X] where
  /-- The mass of an open set. -/
  toFun : Opens X → ℝ≥0∞
  strict : toFun ⊥ = 0
  mono : Monotone toFun
  modular : ∀ U V : Opens X, toFun (U ⊔ V) + toFun (U ⊓ V) = toFun U + toFun V
  scott : ∀ S : Set (Opens X), DirectedOn (· ≤ ·) S → toFun (sSup S) = ⨆ U ∈ S, toFun U

instance {X : Type*} [TopologicalSpace X] : CoeFun (Valuation X) (fun _ => Opens X → ℝ≥0∞) :=
  ⟨Valuation.toFun⟩

/-- A measure is continuous along arbitrary directed families of opens of a second-countable
space: a countable subfamily has the same union, and its finite unions are directed. -/
theorem measure_sSup_opens {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) (S : Set (Opens X)) (hS : DirectedOn (· ≤ ·) S) :
    μ ((sSup S : Opens X) : Set X) = ⨆ U ∈ S, μ (U : Set X) := by
  classical
  apply le_antisymm
  · rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · simp
    obtain ⟨T, hTc, hT⟩ :=
      isOpen_iUnion_countable (fun U : S => (U.1 : Set X)) (fun U => U.1.isOpen)
    have : Countable T := hTc.to_subtype
    have hunion : ((sSup S : Opens X) : Set X) =
        ⋃ F : Finset T, ⋃ i ∈ F, ((i.1.1 : Opens X) : Set X) := by
      rw [Opens.coe_sSup]
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨U, hU, hx⟩
        have hx' : x ∈ ⋃ i : S, ((i.1 : Opens X) : Set X) := mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩
        rw [← hT] at hx'
        simp only [mem_iUnion] at hx'
        obtain ⟨i, hi, hxi⟩ := hx'
        exact ⟨{⟨i, hi⟩}, ⟨i, hi⟩, by simp, hxi⟩
      · rintro ⟨_, i, _, hx⟩
        exact ⟨i.1.1, i.1.2, hx⟩
    have hdir : Directed (· ⊆ ·)
        (fun F : Finset T => ⋃ i ∈ F, ((i.1.1 : Opens X) : Set X)) := by
      intro F G
      refine ⟨F ∪ G, ?_, ?_⟩
      · exact biUnion_subset_biUnion_left (fun i hi => Finset.mem_union_left _ hi)
      · exact biUnion_subset_biUnion_left (fun i hi => Finset.mem_union_right _ hi)
    rw [hunion, hdir.measure_iUnion]
    refine iSup_le fun F => ?_
    obtain ⟨u, hu, huF⟩ : ∃ u ∈ S, ∀ i ∈ F, (i.1.1 : Opens X) ≤ u := by
      induction F using Finset.induction_on with
      | empty => exact ⟨u₀, hu₀, by simp⟩
      | insert a F _ ih =>
          obtain ⟨u, hu, huF⟩ := ih
          obtain ⟨w, hw, huw, haw⟩ := hS u hu a.1.1 a.1.2
          refine ⟨w, hw, fun i hi => ?_⟩
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact haw
          · exact (huF i hi).trans huw
    refine (measure_mono (iUnion₂_subset fun i hi => ?_)).trans (le_iSup₂_of_le u hu le_rfl)
    exact SetLike.coe_subset_coe.2 (huF i hi)
  · exact iSup₂_le fun U hU => measure_mono (SetLike.coe_subset_coe.2 (le_sSup hU))

/-- The valuation induced by a Borel measure on a second-countable space. -/
noncomputable def Valuation.ofMeasure {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) : Valuation X where
  toFun U := μ (U : Set X)
  strict := by simp
  mono _ _ h := measure_mono (SetLike.coe_subset_coe.2 h)
  modular U V := by
    simpa using measure_union_add_inter (μ := μ) (U : Set X) V.isOpen.measurableSet
  scott S hS := measure_sSup_opens μ S hS

@[simp] theorem Valuation.ofMeasure_apply {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (U : Opens X) : Valuation.ofMeasure μ U = μ (U : Set X) := by
  rfl

/-- Pushforward of a valuation along a continuous map `f : X → Y`. -/
noncomputable def Valuation.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ν : Valuation X) (f : X → Y) (hf : Continuous f) : Valuation Y where
  toFun U := ν ⟨f ⁻¹' (U : Set Y), U.isOpen.preimage hf⟩
  strict := by simpa using ν.strict
  mono U V h := ν.mono (fun _ hx => h hx)
  modular U V := by
    have hsup : (⟨f ⁻¹' ((U ⊔ V : Opens Y) : Set Y), (U ⊔ V).isOpen.preimage hf⟩ : Opens X) =
        ⟨f ⁻¹' (U : Set Y), U.isOpen.preimage hf⟩ ⊔ ⟨f ⁻¹' (V : Set Y), V.isOpen.preimage hf⟩ := by
      ext x; simp
    have hinf : (⟨f ⁻¹' ((U ⊓ V : Opens Y) : Set Y), (U ⊓ V).isOpen.preimage hf⟩ : Opens X) =
        ⟨f ⁻¹' (U : Set Y), U.isOpen.preimage hf⟩ ⊓ ⟨f ⁻¹' (V : Set Y), V.isOpen.preimage hf⟩ := by
      ext x; simp
    rw [hsup, hinf]
    exact ν.modular _ _
  scott S hS := by
    let g : Opens Y → Opens X := fun U => ⟨f ⁻¹' (U : Set Y), U.isOpen.preimage hf⟩
    have hg_mono : Monotone g := fun _ _ h _ hx => h hx
    have hdir : DirectedOn (· ≤ ·) (g '' S) := by
      rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
      obtain ⟨W, hW, hUW, hVW⟩ := hS U hU V hV
      exact ⟨g W, ⟨W, hW, rfl⟩, hg_mono hUW, hg_mono hVW⟩
    have hsup : g (sSup S) = sSup (g '' S) := by
      ext x
      change f x ∈ ((sSup S : Opens Y) : Set Y) ↔ x ∈ ((sSup (g '' S) : Opens X) : Set X)
      simp only [Opens.coe_sSup, mem_iUnion, SetLike.mem_coe]
      constructor
      · rintro ⟨U, hU, hx⟩
        exact ⟨g U, ⟨U, hU, rfl⟩, hx⟩
      · rintro ⟨_, ⟨U, hU, rfl⟩, hx⟩
        exact ⟨U, hU, hx⟩
    change ν (g (sSup S)) = _
    rw [hsup, ν.scott (g '' S) hdir, iSup_image]

@[simp] theorem Valuation.map_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ν : Valuation X) (f : X → Y) (hf : Continuous f) (U : Opens Y) :
    ν.map f hf U = ν ⟨f ⁻¹' (U : Set Y), U.isOpen.preimage hf⟩ := by
  rfl

/-- Uniform law on `[0, 1]`, as a measure on `ℝ`. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw]⟩

/-- The valuation of the uniform law on `[0, 1]`. -/
noncomputable def unitValuation : Valuation ℝ := Valuation.ofMeasure unitLaw

/-! ### Events of a Smooth Boolean -/

/-- The real function denoted by a closed smooth predicate. -/
noncomputable abbrev predFn (p : Term [] (.fn .real .sbool)) : ℝ → ℝ := p.denote .nil

/-- The open event where a continuous smooth predicate is true. -/
noncomputable def trueEvent (p : Term [] (.fn .real .sbool)) (hc : Continuous (predFn p)) :
    Opens ℝ :=
  ⟨{x | 0 < predFn p x}, isOpen_lt continuous_const hc⟩

/-- The open event where a continuous smooth predicate is false. -/
noncomputable def falseEvent (p : Term [] (.fn .real .sbool)) (hc : Continuous (predFn p)) :
    Opens ℝ :=
  ⟨{x | predFn p x < 0}, isOpen_lt hc continuous_const⟩

@[simp] theorem mem_trueEvent {p : Term [] (.fn .real .sbool)} {hc : Continuous (predFn p)}
    {x : ℝ} : x ∈ trueEvent p hc ↔ 0 < predFn p x := Iff.rfl

@[simp] theorem mem_falseEvent {p : Term [] (.fn .real .sbool)} {hc : Continuous (predFn p)}
    {x : ℝ} : x ∈ falseEvent p hc ↔ predFn p x < 0 := Iff.rfl

/-- True and false events are disjoint opens. -/
theorem disjoint_trueEvent_falseEvent (p : Term [] (.fn .real .sbool))
    (hc : Continuous (predFn p)) :
    Disjoint ((trueEvent p hc : Opens ℝ) : Set ℝ) (falseEvent p hc : Opens ℝ) :=
  Set.disjoint_left.2 fun _ ht hf => lt_asymm (show 0 < predFn p _ from ht) hf

/-- The complement of the two events is exactly the undecidable boundary `{x | p x = 0}`. -/
theorem compl_trueEvent_sup_falseEvent (p : Term [] (.fn .real .sbool))
    (hc : Continuous (predFn p)) :
    (((trueEvent p hc ⊔ falseEvent p hc : Opens ℝ) : Set ℝ))ᶜ = {x | predFn p x = 0} := by
  ext x
  simp only [Opens.coe_sup, mem_compl_iff, mem_union, SetLike.mem_coe, mem_trueEvent,
    mem_falseEvent, not_or, not_lt, mem_ofPred_eq]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-! ### Grid Cells -/

/-- Cells are sorted, have `a ≤ b`, do not overlap, and lie in `[cur, hi]`. -/
@[expose] def cellChain (cur hi : Int) : List (Int × Int) → Bool
  | [] => decide (cur ≤ hi)
  | (a, b) :: rest => decide (cur ≤ a) && decide (a ≤ b) && cellChain b hi rest

/-- Total integer length of the cells, in units of `2^(-p)`. -/
@[expose] def cellMass : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => (b - a) + cellMass rest

/-- The union of the half-open cells `(a / 2^p, b / 2^p]`. -/
private noncomputable def cellSet (p : Nat) : List (Int × Int) → Set ℝ
  | [] => ∅
  | (a, b) :: rest => Ioc (BinaryGrid.value p a) (BinaryGrid.value p b) ∪ cellSet p rest

private theorem measurableSet_cellSet (p : Nat) (cells : List (Int × Int)) :
    MeasurableSet (cellSet p cells) := by
  induction cells with
  | nil => exact MeasurableSet.empty
  | cons c rest ih =>
      rcases c with ⟨a, b⟩
      exact measurableSet_Ioc.union ih

private theorem exists_mem_of_mem_cellSet {p : Nat} {cells : List (Int × Int)} {x : ℝ}
    (hx : x ∈ cellSet p cells) :
    ∃ c ∈ cells, x ∈ Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) := by
  induction cells with
  | nil => exact absurd hx (by simp [cellSet])
  | cons c rest ih =>
      rcases c with ⟨a, b⟩
      rcases hx with hx | hx
      · exact ⟨(a, b), by simp, hx.1.le, hx.2⟩
      · obtain ⟨c, hc, hxc⟩ := ih hx
        exact ⟨c, List.mem_cons_of_mem _ hc, hxc⟩

private theorem value_sub_value (p : Nat) (a b : Int) :
    BinaryGrid.value p b - BinaryGrid.value p a =
      ((b - a : Int) : ℝ) / (BinaryGrid.scale p : ℝ) := by
  simp only [BinaryGrid.value]
  push_cast
  ring

/-- A valid chain lies in `(cur, hi]` and its Lebesgue measure is exactly its grid length. -/
private theorem cellChain_spec {p : Nat} {cur hi : Int} {cells : List (Int × Int)}
    (h : cellChain cur hi cells = true) :
    cur ≤ hi ∧ 0 ≤ cellMass cells ∧
      cellSet p cells ⊆ Ioc (BinaryGrid.value p cur) (BinaryGrid.value p hi) ∧
      volume (cellSet p cells) =
        ENNReal.ofReal ((cellMass cells : ℝ) / (BinaryGrid.scale p : ℝ)) := by
  have hsc : (0 : ℝ) < (BinaryGrid.scale p : ℝ) := by exact_mod_cast BinaryGrid.scale_pos p
  induction cells generalizing cur with
  | nil =>
      simp only [cellChain, decide_eq_true_eq] at h
      simp [cellSet, cellMass, h]
  | cons c rest ih =>
      rcases c with ⟨a, b⟩
      simp only [cellChain, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hca, hab⟩, hrest⟩ := h
      obtain ⟨hbh, hm, hsub, hvol⟩ := ih hrest
      have hvca := (BinaryGrid.value_le_value_iff p cur a).2 hca
      have hvab := (BinaryGrid.value_le_value_iff p a b).2 hab
      have hvbh := (BinaryGrid.value_le_value_iff p b hi).2 hbh
      refine ⟨by omega, by simp only [cellMass]; omega, ?_, ?_⟩
      · refine union_subset ?_ (hsub.trans ?_)
        · exact Ioc_subset_Ioc hvca hvbh
        · exact Ioc_subset_Ioc (hvca.trans hvab) le_rfl
      · have hdisj : Disjoint (Ioc (BinaryGrid.value p a) (BinaryGrid.value p b))
            (cellSet p rest) :=
          Set.disjoint_left.2 fun x hx hx' => absurd (hsub hx').1 (not_lt.2 hx.2)
        have hba : (0 : ℝ) ≤ ((b - a : Int) : ℝ) / (BinaryGrid.scale p : ℝ) := by
          apply div_nonneg _ hsc.le
          exact_mod_cast sub_nonneg.2 hab
        have hmr : (0 : ℝ) ≤ (cellMass rest : ℝ) / (BinaryGrid.scale p : ℝ) :=
          div_nonneg (by exact_mod_cast hm) hsc.le
        simp only [cellSet]
        rw [measure_union hdisj (measurableSet_cellSet p rest), Real.volume_Ioc, hvol,
          value_sub_value, ← ENNReal.ofReal_add hba hmr]
        congr 1
        simp only [cellMass]
        push_cast
        ring

/-! ### Interval Evaluation of a Predicate -/

/-- Evaluate a closed predicate on an interval argument. -/
@[expose] def evalPred (cfg : EvalConfig) (p : Term [] (.fn .real .sbool)) (I : SInterval) : SInterval :=
  eval cfg [] p .nil [] I

private theorem evalPred_mem {cfg : EvalConfig} {p : Term [] (.fn .real .sbool)}
    (hreg : TermRegular cfg [] p (fun _ => .nil)) {I : SInterval} {x : ℝ}
    (hx : SInterval.mem cfg.prec x I) :
    SInterval.mem cfg.prec (predFn p x) (evalPred cfg p I) :=
  (eval_sound cfg [] p () .nil (fun _ => .nil) (EnvSound.nil _) hreg) [] () I (fun _ => x) rfl hx

/-- Check that an interval is nonempty and strictly negative. -/
@[expose] def checkRealNeg (I : SInterval) : Bool := !I.isEmpty && I.isNeg

private theorem neg_of_checkRealNeg {p : Nat} {x : ℝ} {I : SInterval}
    (h : checkRealNeg I = true) (hx : SInterval.mem p x I) : x < 0 := by
  simp only [checkRealNeg, Bool.and_eq_true] at h
  exact SInterval.neg_of_isNeg h.2 hx

/-! ### One-Sided Checkers -/

/-- Certify `p > 0` on sorted cells of `[0, 1]` whose total length is at least `q`. -/
@[expose] def checkEventLower (cfg : EvalConfig) (p : Term [] (.fn .real .sbool))
    (cells : List (Int × Int)) (q : Rat) : Bool :=
  cellChain 0 (BinaryGrid.scale cfg.prec) cells &&
    cells.all (fun c =>
      Smooth.Cert.checkRealPos (evalPred cfg p (Smooth.Optimize.cellInterval c.1 c.2))) &&
    decide (q.num * BinaryGrid.scale cfg.prec ≤ cellMass cells * (q.den : Int))

/-- Certify `p < 0` on sorted cells of `[0, 1]` whose uncovered length is at most `q`. -/
@[expose] def checkEventUpper (cfg : EvalConfig) (p : Term [] (.fn .real .sbool))
    (cells : List (Int × Int)) (q : Rat) : Bool :=
  cellChain 0 (BinaryGrid.scale cfg.prec) cells &&
    cells.all (fun c =>
      checkRealNeg (evalPred cfg p (Smooth.Optimize.cellInterval c.1 c.2))) &&
    decide ((BinaryGrid.scale cfg.prec - cellMass cells) * (q.den : Int) ≤
      q.num * BinaryGrid.scale cfg.prec)

private theorem cellSet_subset_Icc {p : Nat} {cells : List (Int × Int)}
    (h : cellChain 0 (BinaryGrid.scale p) cells = true) :
    cellSet p cells ⊆ Icc (0 : ℝ) 1 := by
  have hsub := (cellChain_spec (p := p) h).2.2.1
  intro x hx
  have hx' := hsub hx
  rw [BinaryGrid.value_zero, BinaryGrid.value_scale] at hx'
  exact ⟨hx'.1.le, hx'.2⟩

/-- **Lower bound.** Cells certified positive give `q ≤ μ {x ∈ [0, 1] | 0 < p x}`. -/
theorem event_lower {cfg : EvalConfig} {p : Term [] (.fn .real .sbool)}
    {cells : List (Int × Int)} {q : Rat}
    (hreg : TermRegular cfg [] p (fun _ => .nil))
    (hchk : checkEventLower cfg p cells q = true) :
    ENNReal.ofReal (q : ℝ) ≤ volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 0 < predFn p x} := by
  simp only [checkEventLower, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hchain, hall⟩, hq⟩ := hchk
  obtain ⟨-, -, -, hvol⟩ := cellChain_spec (p := cfg.prec) hchain
  have hsc : (0 : ℝ) < (BinaryGrid.scale cfg.prec : ℝ) := by
    exact_mod_cast BinaryGrid.scale_pos cfg.prec
  have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hqle : (q : ℝ) ≤ (cellMass cells : ℝ) / (BinaryGrid.scale cfg.prec : ℝ) := by
    rw [Rat.cast_def, div_le_div_iff₀ hden hsc]
    exact_mod_cast hq
  have hsub : cellSet cfg.prec cells ⊆ {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 0 < predFn p x} := by
    intro x hx
    refine ⟨cellSet_subset_Icc hchain hx, ?_⟩
    obtain ⟨c, hc, hxc⟩ := exists_mem_of_mem_cellSet hx
    exact Smooth.Cert.pos_of_checkRealPos (List.all_eq_true.1 hall c hc)
      (evalPred_mem hreg ((Smooth.Optimize.mem_cellInterval_iff _ _ _ _).2 hxc))
  calc ENNReal.ofReal (q : ℝ)
      ≤ ENNReal.ofReal ((cellMass cells : ℝ) / (BinaryGrid.scale cfg.prec : ℝ)) :=
        ENNReal.ofReal_le_ofReal hqle
    _ = volume (cellSet cfg.prec cells) := hvol.symm
    _ ≤ _ := measure_mono hsub

/-- **Upper bound.** Cells certified negative give `μ {x ∈ [0, 1] | 0 < p x} ≤ q`. -/
theorem event_upper {cfg : EvalConfig} {p : Term [] (.fn .real .sbool)}
    {cells : List (Int × Int)} {q : Rat}
    (hreg : TermRegular cfg [] p (fun _ => .nil))
    (hchk : checkEventUpper cfg p cells q = true) :
    volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 0 < predFn p x} ≤ ENNReal.ofReal (q : ℝ) := by
  simp only [checkEventUpper, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hchain, hall⟩, hq⟩ := hchk
  obtain ⟨-, hm, -, hvol⟩ := cellChain_spec (p := cfg.prec) hchain
  have hsc : (0 : ℝ) < (BinaryGrid.scale cfg.prec : ℝ) := by
    exact_mod_cast BinaryGrid.scale_pos cfg.prec
  have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hmass0 : (0 : ℝ) ≤ (cellMass cells : ℝ) / (BinaryGrid.scale cfg.prec : ℝ) :=
    div_nonneg (by exact_mod_cast hm) hsc.le
  have hqge : 1 - (cellMass cells : ℝ) / (BinaryGrid.scale cfg.prec : ℝ) ≤ (q : ℝ) := by
    have hq' : ((BinaryGrid.scale cfg.prec : ℝ) - (cellMass cells : ℝ)) * (q.den : ℝ) ≤
        (q.num : ℝ) * (BinaryGrid.scale cfg.prec : ℝ) := by exact_mod_cast hq
    rw [Rat.cast_def, one_sub_div hsc.ne', div_le_div_iff₀ hsc hden]
    exact hq'
  have hsub : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 0 < predFn p x} ⊆
      Icc (0 : ℝ) 1 \ cellSet cfg.prec cells := by
    rintro x ⟨hxI, hpos⟩
    refine ⟨hxI, fun hx => ?_⟩
    obtain ⟨c, hc, hxc⟩ := exists_mem_of_mem_cellSet hx
    exact lt_asymm hpos (neg_of_checkRealNeg (List.all_eq_true.1 hall c hc)
      (evalPred_mem hreg ((Smooth.Optimize.mem_cellInterval_iff _ _ _ _).2 hxc)))
  have hfin : volume (cellSet cfg.prec cells) ≠ ∞ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  calc volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 0 < predFn p x}
      ≤ volume (Icc (0 : ℝ) 1 \ cellSet cfg.prec cells) := measure_mono hsub
    _ = volume (Icc (0 : ℝ) 1) - volume (cellSet cfg.prec cells) :=
        measure_sdiff (cellSet_subset_Icc hchain)
          (measurableSet_cellSet _ _).nullMeasurableSet hfin
    _ = ENNReal.ofReal (1 - (cellMass cells : ℝ) / (BinaryGrid.scale cfg.prec : ℝ)) := by
        rw [hvol, Real.volume_Icc, sub_zero, ENNReal.ofReal_sub _ hmass0]
    _ ≤ ENNReal.ofReal (q : ℝ) := ENNReal.ofReal_le_ofReal hqge

/-- The uniform valuation of the true event is the Lebesgue mass of its part in `[0, 1]`. -/
theorem unitValuation_trueEvent (p : Term [] (.fn .real .sbool)) (hc : Continuous (predFn p)) :
    unitValuation (trueEvent p hc) =
      volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 0 < predFn p x} := by
  change unitLaw ((trueEvent p hc : Opens ℝ) : Set ℝ) = _
  rw [unitLaw, Measure.restrict_apply (trueEvent p hc).isOpen.measurableSet]
  congr 1
  ext x
  exact and_comm

/-- Lower bound on `unitValuation (trueEvent p hc)` certified by `checkEventLower`. -/
theorem unitValuation_event_lower {cfg : EvalConfig} {p : Term [] (.fn .real .sbool)}
    {cells : List (Int × Int)} {q : Rat}
    (hc : Continuous (predFn p))
    (hreg : TermRegular cfg [] p (fun _ => .nil))
    (hchk : checkEventLower cfg p cells q = true) :
    ENNReal.ofReal (q : ℝ) ≤ unitValuation (trueEvent p hc) := by
  rw [unitValuation_trueEvent]
  exact event_lower hreg hchk

/-- Upper bound on `unitValuation (trueEvent p hc)` certified by `checkEventUpper`. -/
theorem unitValuation_event_upper {cfg : EvalConfig} {p : Term [] (.fn .real .sbool)}
    {cells : List (Int × Int)} {q : Rat}
    (hc : Continuous (predFn p))
    (hreg : TermRegular cfg [] p (fun _ => .nil))
    (hchk : checkEventUpper cfg p cells q = true) :
    unitValuation (trueEvent p hc) ≤ ENNReal.ofReal (q : ℝ) := by
  rw [unitValuation_trueEvent]
  exact event_upper hreg hchk

/-! ### Pushforward Laws -/

/-- The event of `p` under the law of `f U` is the event of any term denoting `p ∘ f`. -/
theorem map_unitLaw_event {p pf : Term [] (.fn .real .sbool)} {f : ℝ → ℝ}
    (hf : Measurable f) (hc : Continuous (predFn p))
    (hcomp : ∀ x, predFn pf x = predFn p (f x)) :
    (unitLaw.map f) ((trueEvent p hc : Opens ℝ) : Set ℝ) =
      volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 0 < predFn pf x} := by
  have hm := (trueEvent p hc).isOpen.measurableSet
  rw [Measure.map_apply hf hm, unitLaw, Measure.restrict_apply (hf hm)]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, SetLike.mem_coe, mem_trueEvent, mem_ofPred_eq, hcomp]
  exact and_comm

/-- The pushforward valuation of `unitValuation` along a continuous map agrees with `unitLaw.map`. -/
theorem unitValuation_map_trueEvent {p pf : Term [] (.fn .real .sbool)} {f : ℝ → ℝ}
    (hf : Continuous f) (hc : Continuous (predFn p))
    (hcomp : ∀ x, predFn pf x = predFn p (f x)) :
    unitValuation.map f hf (trueEvent p hc) =
      volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ 0 < predFn pf x} := by
  rw [Valuation.map_apply, unitValuation, Valuation.ofMeasure_apply, unitLaw, Opens.coe_mk,
    Measure.restrict_apply ((trueEvent p hc).isOpen.preimage hf).measurableSet]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, SetLike.mem_coe, mem_trueEvent,
    mem_ofPred_eq, hcomp]
  exact and_comm

/-- Lower bound on an open event under the pushforward valuation of the uniform law. -/
theorem pushforward_valuation_lower {cfg : EvalConfig} {p pf : Term [] (.fn .real .sbool)}
    {f : ℝ → ℝ} {cells : List (Int × Int)} {q : Rat}
    (hf : Continuous f) (hc : Continuous (predFn p))
    (hcomp : ∀ x, predFn pf x = predFn p (f x))
    (hreg : TermRegular cfg [] pf (fun _ => .nil))
    (hchk : checkEventLower cfg pf cells q = true) :
    ENNReal.ofReal (q : ℝ) ≤ unitValuation.map f hf (trueEvent p hc) := by
  rw [unitValuation_map_trueEvent hf hc hcomp]
  exact event_lower hreg hchk

/-- Upper bound on an open event under the pushforward valuation of the uniform law. -/
theorem pushforward_valuation_upper {cfg : EvalConfig} {p pf : Term [] (.fn .real .sbool)}
    {f : ℝ → ℝ} {cells : List (Int × Int)} {q : Rat}
    (hf : Continuous f) (hc : Continuous (predFn p))
    (hcomp : ∀ x, predFn pf x = predFn p (f x))
    (hreg : TermRegular cfg [] pf (fun _ => .nil))
    (hchk : checkEventUpper cfg pf cells q = true) :
    unitValuation.map f hf (trueEvent p hc) ≤ ENNReal.ofReal (q : ℝ) := by
  rw [unitValuation_map_trueEvent hf hc hcomp]
  exact event_upper hreg hchk

/-- Lower bound on an open event under the pushforward of the uniform law. -/
theorem pushforward_event_lower {cfg : EvalConfig} {p pf : Term [] (.fn .real .sbool)}
    {f : ℝ → ℝ} {cells : List (Int × Int)} {q : Rat}
    (hf : Measurable f) (hc : Continuous (predFn p))
    (hcomp : ∀ x, predFn pf x = predFn p (f x))
    (hreg : TermRegular cfg [] pf (fun _ => .nil))
    (hchk : checkEventLower cfg pf cells q = true) :
    ENNReal.ofReal (q : ℝ) ≤ (unitLaw.map f) ((trueEvent p hc : Opens ℝ) : Set ℝ) := by
  rw [map_unitLaw_event hf hc hcomp]
  exact event_lower hreg hchk

/-- Upper bound on an open event under the pushforward of the uniform law. -/
theorem pushforward_event_upper {cfg : EvalConfig} {p pf : Term [] (.fn .real .sbool)}
    {f : ℝ → ℝ} {cells : List (Int × Int)} {q : Rat}
    (hf : Measurable f) (hc : Continuous (predFn p))
    (hcomp : ∀ x, predFn pf x = predFn p (f x))
    (hreg : TermRegular cfg [] pf (fun _ => .nil))
    (hchk : checkEventUpper cfg pf cells q = true) :
    (unitLaw.map f) ((trueEvent p hc : Opens ℝ) : Set ℝ) ≤ ENNReal.ofReal (q : ℝ) := by
  rw [map_unitLaw_event hf hc hcomp]
  exact event_upper hreg hchk

end Smooth.Probability.OpenSets
