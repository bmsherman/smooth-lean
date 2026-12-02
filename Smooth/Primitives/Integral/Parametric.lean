module

public import Smooth.Primitives.Integral.Scalar
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# Differentiation Under the Integral Sign (`Smooth.Primitives.Integral.Parametric`)

Parametric Riemann (`integral01Carrier`) and higher-order Taylor (`integral01TaylorCarrier`)
quadrature lifted through `Carrier s`, with Schwarz symmetry of mixed partial derivatives.
-/

namespace Smooth.Integral

open Smooth
open FloatLib.Numerics.Interval
open MeasureTheory

/-! ### Differentiation Under the Integral Sign (`integral01Carrier`) -/

section ParametricIntegral

open scoped ContDiff

/-- Lift `riemannCell` componentwise across an arbitrary differentiation shape `s : Shape`,
    preserving each level's `smooth` flag. -/
def riemannCellCarrier (p : Nat) : (s : Shape) → Int → Int → Carrier s → Carrier s
  | [], a, b, I => riemannCell p a b I
  | _ :: ds, a, b, j => Jet.ofFn j.smooth fun k => riemannCellCarrier p ds a b (j.get k)

/-- Sum `riemannCellCarrier` enclosures over a list of grid subintervals. -/
def sumRiemannCellsCarrier (p : Nat) (s : Shape) (f : SInterval → Carrier s)
    (cells : List (Int × Int)) : Carrier s :=
  cells.foldl (fun acc c =>
    Carrier.add s acc (riemannCellCarrier p s c.1 c.2 (f ⟨.finite c.1, .finite c.2⟩)))
    (Carrier.zero s)

/-- Uniform Riemann quadrature on `[0, 1]` lifted componentwise to `Carrier s`. -/
def integral01Carrier (p depth : Nat) (s : Shape) (f : SInterval → Carrier s) : Carrier s :=
  sumRiemannCellsCarrier p s f (uniformPartition depth 0 (BinaryGrid.scale p))

theorem valInterval_riemannCellCarrier (p : Nat) (s : Shape) (a b : Int) (c : Carrier s) :
    Carrier.valInterval s (riemannCellCarrier p s a b c) =
      riemannCell p a b (Carrier.valInterval s c) := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
      simp only [Carrier.valInterval, riemannCellCarrier, Jet.get_ofFn]
      exact ih (c.get ⟨0, Nat.zero_lt_succ d⟩)

/-- Uniform local parametric smoothness on `A : Set ℝ` around `y₀ : DomPoint s` matching the
    nested differentiation axes of `s`. -/
def ParamSmoothOn : (s : Shape) → (ℝ × DomPoint s → ℝ) → Set ℝ → DomPoint s → Prop
  | [], f, A, () => ContinuousOn (fun x => f (x, ())) A
  | d :: ds, f, A, (t₀, z₀) =>
      (∃ U_t : Set ℝ, ∃ U_z : Set (DomPoint ds),
        IsOpen U_t ∧ t₀ ∈ U_t ∧ U_z ∈ nhds z₀ ∧
        (∀ x ∈ A, ∀ z ∈ U_z, ContDiffOn ℝ d (fun τ => f (x, (τ, z))) U_t) ∧
        (∀ k ≤ d, ContinuousOn
          (fun q : ℝ × ℝ × DomPoint ds =>
            iteratedDeriv k (fun σ => f (q.1, (σ, q.2.2))) q.2.1)
          (A ×ˢ U_t ×ˢ U_z))) ∧
      (∀ k ≤ d, ParamSmoothOn ds (fun q : ℝ × DomPoint ds => taylorCoeff k (fun τ => f (q.1, (τ, q.2))) t₀) A z₀)

theorem ParamSmoothOn.mono {s : Shape} {f : ℝ × DomPoint s → ℝ} {A B : Set ℝ} {y₀ : DomPoint s}
    (hsub : B ⊆ A) (h : ParamSmoothOn s f A y₀) : ParamSmoothOn s f B y₀ := by
  induction s with
  | nil => exact ContinuousOn.mono h hsub
  | cons d ds ih =>
      rcases y₀ with ⟨t₀, z₀⟩
      rcases h with ⟨⟨U_t, U_z, hUt, ht₀, hUz, hcd, hcont⟩, hrec⟩
      refine ⟨⟨U_t, U_z, hUt, ht₀, hUz, fun x hx z hz => hcd x (hsub hx) z hz,
        fun k hk => (hcont k hk).mono (Set.prod_mono_left hsub)⟩,
        fun k hk => ih (hrec k hk)⟩

private theorem ParamSmoothOn.eventually_continuousOn {s : Shape} {f : ℝ × DomPoint s → ℝ}
    {A : Set ℝ} {y₀ : DomPoint s} (h : ParamSmoothOn s f A y₀) :
    ∀ᶠ y in nhds y₀, ContinuousOn (fun x => f (x, y)) A := by
  cases s with
  | nil =>
      cases y₀
      exact Filter.Eventually.of_forall fun _ => h
  | cons d ds =>
      rcases y₀ with ⟨t₀, z₀⟩
      rcases h with ⟨⟨U_t, U_z, hUt, ht₀, hUz, _, hcont⟩, _⟩
      have hprod : U_t ×ˢ U_z ∈ nhds (t₀, z₀) :=
        prod_mem_nhds (hUt.mem_nhds ht₀) hUz
      filter_upwards [hprod] with y hy
      have h0 := hcont 0 (Nat.zero_le d)
      simp only [iteratedDeriv_zero] at h0
      exact h0.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy⟩)

/-- Any `C^∞` function on `A ×ˢ U` (for a neighborhood `U` of `y₀`) satisfies `ParamSmoothOn`. -/
theorem paramSmoothOn_of_contDiffOn {s : Shape} {f : ℝ × DomPoint s → ℝ}
    {A : Set ℝ} {U : Set (DomPoint s)} {y₀ : DomPoint s}
    (hU : U ∈ nhds y₀) (hf : ContDiffOn ℝ ∞ f (A ×ˢ U)) :
    ParamSmoothOn s f A y₀ := by
  induction s with
  | nil =>
      cases y₀
      have hmem : () ∈ U := mem_of_mem_nhds hU
      have hcont := hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hx, hmem⟩)
      exact hcont
  | cons d ds ih =>
      rcases y₀ with ⟨t₀, z₀⟩
      have hU' : U ∈ nhds t₀ ×ˢ nhds z₀ := by
        rw [← nhds_prod_eq]
        exact hU
      obtain ⟨U_t', hUt', U_z', hUz', hsub'⟩ := Filter.mem_prod_iff.mp hU'
      obtain ⟨U_t, hUt_sub, hUt_open, ht₀⟩ := _root_.mem_nhds_iff.mp hUt'
      obtain ⟨U_z, hUz_sub, hUz_open, hz₀⟩ := _root_.mem_nhds_iff.mp hUz'
      have hsub : U_t ×ˢ U_z ⊆ U := (Set.prod_mono hUt_sub hUz_sub).trans hsub'
      have hf' : ContDiffOn ℝ ∞ f (A ×ˢ (U_t ×ˢ U_z)) := hf.mono (Set.prod_mono_right hsub)
      have hf_g : ContDiffOn ℝ ∞ (Function.uncurry fun (p : ℝ × DomPoint ds) (t : ℝ) => f (p.1, (t, p.2)))
          ((A ×ˢ U_z) ×ˢ U_t) := by
        refine hf'.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn ?_
        rintro ⟨⟨x, z⟩, t⟩ ⟨⟨hx, hz⟩, ht⟩
        exact ⟨hx, ht, hz⟩
      have hiter : ∀ k : Nat, ContDiffOn ℝ ∞
          (Function.uncurry fun (p : ℝ × DomPoint ds) (t : ℝ) =>
            iteratedDeriv k (fun σ => f (p.1, (σ, p.2))) t)
          ((A ×ˢ U_z) ×ˢ U_t) := by
        intro k
        induction k with
        | zero =>
            refine hf_g.congr fun q _ => ?_
            simp [iteratedDeriv_zero]
        | succ k ihk =>
            have hdf := ContDiffOn.fderiv_right (n := ∞) (f := fun (p : ℝ × DomPoint ds) (t : ℝ) =>
              iteratedDeriv k (fun σ => f (p.1, (σ, p.2))) t) hUt_open ihk
            have happ := hdf.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
            refine happ.congr fun q _ => ?_
            dsimp only [Function.uncurry]
            rw [iteratedDeriv_succ]
            rfl
      refine ⟨⟨U_t, U_z, hUt_open, ht₀, hUz_open.mem_nhds hz₀, ?_, ?_⟩, ?_⟩
      · intro x hx z hz
        have hcomp : ContDiffOn ℝ ∞ (fun τ => f (x, (τ, z))) U_t := by
          refine hf'.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn ?_
          intro τ hτ
          exact ⟨hx, hτ, hz⟩
        exact hcomp.of_le (WithTop.coe_le_coe.mpr le_top)
      · intro k _
        have hcomp : ContDiffOn ℝ ∞
            (fun q : ℝ × ℝ × DomPoint ds => iteratedDeriv k (fun σ => f (q.1, (σ, q.2.2))) q.2.1)
            (A ×ˢ U_t ×ˢ U_z) := by
          refine (hiter k).comp ((contDiff_fst.prodMk contDiff_snd.snd).prodMk contDiff_snd.fst).contDiffOn ?_
          rintro ⟨x, t, z⟩ ⟨hx, ht, hz⟩
          exact ⟨⟨hx, hz⟩, ht⟩
        exact hcomp.continuousOn
      · intro k _
        have hslice : ContDiffOn ℝ ∞
            (fun p : ℝ × DomPoint ds => ((k.factorial : ℝ))⁻¹ *
              iteratedDeriv k (fun σ => f (p.1, (σ, p.2))) t₀) (A ×ˢ U_z) := by
          refine contDiffOn_const.mul ((hiter k).comp (contDiff_id.prodMk contDiff_const).contDiffOn ?_)
          intro p hp
          exact ⟨hp, ht₀⟩
        have hcd_tc : ContDiffOn ℝ ∞
            (fun p : ℝ × DomPoint ds => taylorCoeff k (fun τ => f (p.1, (τ, p.2))) t₀) (A ×ˢ U_z) := by
          refine hslice.congr fun p _ => ?_
          simp [taylorCoeff, div_eq_inv_mul]
        exact ih (hUz_open.mem_nhds hz₀) hcd_tc

/-- Any globally `C^∞` function satisfies `ParamSmoothOn` on every set `A` and point `y₀`. -/
theorem paramSmoothOn_of_contDiff {s : Shape} {f : ℝ × DomPoint s → ℝ}
    {A : Set ℝ} {y₀ : DomPoint s} (hf : ContDiff ℝ ∞ f) :
    ParamSmoothOn s f A y₀ :=
  paramSmoothOn_of_contDiffOn Filter.univ_mem hf.contDiffOn

/-- Continuity of a parametric interval integral over `[va, vb]` for any topological parameter space. -/
private theorem continuousAt_integral_of_continuousOn {Y : Type*} [TopologicalSpace Y]
    {va vb : ℝ} (hab : va ≤ vb) {F : ℝ × Y → ℝ} {U : Set Y} {y₀ : Y}
    (hU : U ∈ nhds y₀) (hF : ContinuousOn F (Set.Icc va vb ×ˢ U)) :
    ContinuousAt (fun y => ∫ x in va..vb, F (x, y)) y₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V, hVU, hV_open, hy₀V⟩ := _root_.mem_nhds_iff.mp hU
  set δ : ℝ := ε / (2 * (vb - va + 1))
  have hden_pos : 0 < vb - va + 1 := by linarith
  have hδ : 0 < δ := by positivity
  have hloc : ∀ x : Set.Icc va vb, ∃ (Ix : Set ℝ) (Wx : Set Y),
      IsOpen Ix ∧ x.1 ∈ Ix ∧ IsOpen Wx ∧ y₀ ∈ Wx ∧ Wx ⊆ U ∧
      ∀ x' ∈ Ix ∩ Set.Icc va vb, ∀ y ∈ Wx, dist (F (x', y)) (F (x.1, y₀)) < δ := by
    intro ⟨x, hx⟩
    have hcont_xy := hF (x, y₀) ⟨hx, hVU hy₀V⟩
    have hpre : F ⁻¹' Metric.ball (F (x, y₀)) δ ∈ nhdsWithin (x, y₀) (Set.Icc va vb ×ˢ U) :=
      hcont_xy (Metric.ball_mem_nhds _ hδ)
    rw [mem_nhdsWithin] at hpre
    obtain ⟨O, hO_open, hxyO, hOsub⟩ := hpre
    obtain ⟨Ix, Wx', hIx_open, hWx'_open, hxIx, hy₀Wx', hOW⟩ := isOpen_prod_iff.mp hO_open x y₀ hxyO
    refine ⟨Ix, Wx' ∩ V, hIx_open, hxIx, hWx'_open.inter hV_open, ⟨hy₀Wx', hy₀V⟩,
      Set.inter_subset_right.trans hVU, fun x' hx' y hy => ?_⟩
    have hmem_O : (x', y) ∈ O := hOW ⟨hx'.1, hy.1⟩
    have hmem_S : (x', y) ∈ Set.Icc va vb ×ˢ U := ⟨hx'.2, hVU hy.2⟩
    exact hOsub ⟨hmem_O, hmem_S⟩
  choose Ix Wx hIx_open hxIx hWx_open hy₀Wx hWxU hdist using hloc
  have hcover : Set.Icc va vb ⊆ ⋃ i : Set.Icc va vb, Ix i := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxIx ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover Ix hIx_open hcover
  set W : Set Y := V ∩ ⋂ i ∈ t, Wx i
  have hW_open : IsOpen W := hV_open.inter (isOpen_biInter_finset fun i _ => hWx_open i)
  have hy₀W : y₀ ∈ W := ⟨hy₀V, Set.mem_iInter₂.mpr fun i _ => hy₀Wx i⟩
  filter_upwards [hW_open.mem_nhds hy₀W] with y hyW
  have hyU : y ∈ U := hVU hyW.1
  have hy₀U : y₀ ∈ U := hVU hy₀V
  have hint_y : IntervalIntegrable (fun x => F (x, y)) volume va vb := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hF.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hyU⟩)
  have hint_y₀ : IntervalIntegrable (fun x => F (x, y₀)) volume va vb := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hF.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy₀U⟩)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_y hint_y₀]
  have hnorm : ∀ x ∈ Set.uIoc va vb, ‖F (x, y) - F (x, y₀)‖ ≤ 2 * δ := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hx_icc : x ∈ Set.Icc va vb := Set.Ioc_subset_Icc_self hx
    have hcov := ht hx_icc
    simp only [Set.mem_iUnion] at hcov
    obtain ⟨i, hit, hxI⟩ := hcov
    have hyWi : y ∈ Wx i := (Set.mem_iInter₂.mp hyW.2) i hit
    have h1 := hdist i x ⟨hxI, hx_icc⟩ y hyWi
    have h2 := hdist i x ⟨hxI, hx_icc⟩ y₀ (hy₀Wx i)
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    calc dist (F (x, y)) (F (x, y₀))
        ≤ dist (F (x, y)) (F (i.1, y₀)) + dist (F (i.1, y₀)) (F (x, y₀)) := dist_triangle _ _ _
      _ = dist (F (x, y)) (F (i.1, y₀)) + dist (F (x, y₀)) (F (i.1, y₀)) := by rw [dist_comm (F (i.1, y₀))]
      _ ≤ δ + δ := add_le_add h1.le h2.le
      _ = 2 * δ := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hle
  have hlt : (2 * δ) * (vb - va) < ε := by
    have h2δ : 2 * δ = ε / (vb - va + 1) := by dsimp [δ]; field_simp
    rw [h2δ, div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    nlinarith [sub_nonneg.mpr hab]
  exact lt_of_le_of_lt hle hlt

/-- Higher-order differentiation under the integral sign along `τ ∈ U_t` for a fixed parameter. -/
private theorem parametric_deriv_integral {d : Nat} {va vb : ℝ} (hab : va ≤ vb)
    {U_t : Set ℝ} (hUt : IsOpen U_t) {G : ℝ → ℝ → ℝ}
    (hcd : ∀ x ∈ Set.Icc va vb, ContDiffOn ℝ d (fun τ => G τ x) U_t)
    (hcont : ∀ k ≤ d, ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv k (fun σ => G σ q.2) q.1)
      (U_t ×ˢ Set.Icc va vb)) :
    ContDiffOn ℝ d (fun τ => ∫ x in va..vb, G τ x) U_t ∧
    ∀ k ≤ d, ∀ τ ∈ U_t,
      iteratedDeriv k (fun σ => ∫ x in va..vb, G σ x) τ =
        ∫ x in va..vb, iteratedDeriv k (fun σ => G σ x) τ := by
  let I : Nat → ℝ → ℝ := fun k τ => ∫ x in va..vb, iteratedDeriv k (fun σ => G σ x) τ
  have hmain : ∀ m k : Nat, k + m ≤ d →
      ContDiffOn ℝ (m : Nat) (I k) U_t ∧
      ∀ j ≤ m, ∀ τ ∈ U_t, iteratedDeriv j (I k) τ = I (k + j) τ := by
    intro m
    induction m with
    | zero =>
        intro k hk
        constructor
        · rw [Nat.cast_zero, contDiffOn_zero]
          intro τ hτ
          have hcont_at : ContinuousAt (I k) τ := by
            change ContinuousAt (fun y => ∫ x in va..vb, iteratedDeriv k (fun σ => G σ x) y) τ
            refine continuousAt_integral_of_continuousOn
              (F := fun q : ℝ × ℝ => iteratedDeriv k (fun σ => G σ q.1) q.2) hab (hUt.mem_nhds hτ) ?_
            have hswap : ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv k (fun σ => G σ q.1) q.2)
                (Set.Icc va vb ×ˢ U_t) :=
              (hcont k hk).comp continuous_swap.continuousOn (fun ⟨x, s⟩ ⟨hx, hs⟩ => ⟨hs, hx⟩)
            exact hswap
          exact hcont_at.continuousWithinAt
        · intro j hj τ _
          obtain rfl : j = 0 := Nat.le_zero.mp hj
          simp [I]
    | succ m ih =>
        intro k hkm
        have hderiv : ∀ τ ∈ U_t, HasDerivAt (I k) (I (k + 1) τ) τ := by
          intro τ hτ
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUt τ hτ
          set r : ℝ := ε / 2
          have hr_pos : 0 < r := half_pos hε
          have hcb_sub : Metric.closedBall τ r ⊆ U_t :=
            (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
          have hb_sub : Metric.ball τ r ⊆ U_t :=
            Metric.ball_subset_closedBall.trans hcb_sub
          have hcomp : IsCompact (Metric.closedBall τ r ×ˢ Set.Icc va vb) :=
            (isCompact_closedBall τ r).prod isCompact_Icc
          have hne : (Metric.closedBall τ r ×ˢ Set.Icc va vb).Nonempty :=
            ⟨(τ, va), Metric.mem_closedBall_self hr_pos.le, Set.left_mem_Icc.mpr hab⟩
          have hk1_le : k + 1 ≤ d := by omega
          have hnorm_cont : ContinuousOn
              (fun q : ℝ × ℝ => ‖iteratedDeriv (k + 1) (fun σ => G σ q.2) q.1‖)
              (Metric.closedBall τ r ×ˢ Set.Icc va vb) :=
            ((hcont (k + 1) hk1_le).mono (Set.prod_mono_left hcb_sub)).norm
          obtain ⟨p₀, hp₀, hp₀_max⟩ := hcomp.exists_isMaxOn hne hnorm_cont
          set M : ℝ := ‖iteratedDeriv (k + 1) (fun σ => G σ p₀.2) p₀.1‖
          have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
            (μ := volume)
            (F := fun s x => iteratedDeriv k (fun σ => G σ x) s)
            (F' := fun s x => iteratedDeriv (k + 1) (fun σ => G σ x) s)
            (x₀ := τ) (s := Metric.ball τ r) (a := va) (b := vb) (bound := fun _ => M)
            (Metric.ball_mem_nhds τ hr_pos)
            (by
              filter_upwards [hUt.mem_nhds hτ] with s hs
              have hc : ContinuousOn (fun x => iteratedDeriv k (fun σ => G σ x) s) (Set.uIoc va vb) := by
                have := (hcont k (by omega)).comp (continuousOn_const.prodMk continuousOn_id)
                  (fun x hx => ⟨hs, hx⟩)
                rw [Set.uIoc_of_le hab]
                exact this.mono Set.Ioc_subset_Icc_self
              exact hc.aestronglyMeasurable measurableSet_uIoc)
            (by
              apply ContinuousOn.intervalIntegrable
              rw [Set.uIcc_of_le hab]
              exact (hcont k (by omega)).comp (continuousOn_const.prodMk continuousOn_id)
                (fun x hx => ⟨hτ, hx⟩))
            (by
              have hc : ContinuousOn (fun x => iteratedDeriv (k + 1) (fun σ => G σ x) τ) (Set.uIoc va vb) := by
                have := (hcont (k + 1) hk1_le).comp (continuousOn_const.prodMk continuousOn_id)
                  (fun x hx => ⟨hτ, hx⟩)
                rw [Set.uIoc_of_le hab]
                exact this.mono Set.Ioc_subset_Icc_self
              exact hc.aestronglyMeasurable measurableSet_uIoc)
            (by
              filter_upwards with x hx s hs
              rw [Set.uIoc_of_le hab] at hx
              have hmem : (s, x) ∈ Metric.closedBall τ r ×ˢ Set.Icc va vb :=
                ⟨Metric.ball_subset_closedBall hs, Set.Ioc_subset_Icc_self hx⟩
              exact hp₀_max hmem)
            intervalIntegrable_const
            (by
              filter_upwards with x hx s hs
              rw [Set.uIoc_of_le hab] at hx
              have hx_icc : x ∈ Set.Icc va vb := Set.Ioc_subset_Icc_self hx
              have hs_Ut : s ∈ U_t := hb_sub hs
              have hdiff_within := (hcd x hx_icc).differentiableOn_iteratedDerivWithin
                (by exact_mod_cast show k < d by omega) hUt.uniqueDiffOn s hs_Ut
              have hdiff_at_within := hdiff_within.differentiableAt (hUt.mem_nhds hs_Ut)
              have hev : iteratedDerivWithin k (fun σ => G σ x) U_t =ᶠ[nhds s]
                  iteratedDeriv k (fun σ => G σ x) :=
                (iteratedDerivWithin_of_isOpen hUt).eventuallyEq_of_mem (hUt.mem_nhds hs_Ut)
              have hdiff_at : DifferentiableAt ℝ (iteratedDeriv k (fun σ => G σ x)) s :=
                hdiff_at_within.congr_of_eventuallyEq hev.symm
              simpa [iteratedDeriv_succ] using hdiff_at.hasDerivAt)
          exact hdom.2
        obtain ⟨ih_cd, ih_iter⟩ := ih (k + 1) (by omega)
        constructor
        · rw [show ((m + 1 : Nat) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl]
          rw [contDiffOn_succ_iff_deriv_of_isOpen hUt]
          refine ⟨fun τ hτ => (hderiv τ hτ).differentiableAt.differentiableWithinAt,
            fun h => by simp at h, ?_⟩
          exact ih_cd.congr fun τ hτ => (hderiv τ hτ).deriv
        · intro j hj τ hτ
          cases j with
          | zero => simp [I]
          | succ j' =>
              rw [iteratedDeriv_succ']
              have hev : deriv (I k) =ᶠ[nhds τ] I (k + 1) := by
                filter_upwards [hUt.mem_nhds hτ] with s hs
                exact (hderiv s hs).deriv
              rw [hev.iteratedDeriv_eq, ih_iter j' (by omega) τ hτ, add_assoc, add_comm 1 j']
  obtain ⟨hcd_d, hiter_d⟩ := hmain d 0 (by omega)
  exact ⟨hcd_d, fun k hk τ hτ => by simpa [I] using hiter_d k hk τ hτ⟩

theorem soundAt_riemannCellCarrier {p : Nat} {s : Shape} {a b : Int} (hab : a ≤ b)
    {y₀ : DomPoint s} {f : ℝ × DomPoint s → ℝ} {c : Carrier s}
    (hc : ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
      SoundAt p s c y₀ (fun y => f (x, y)))
    (hsmooth : ParamSmoothOn s f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)) y₀) :
    SoundAt p s (riemannCellCarrier p s a b c) y₀
      (fun y => ∫ x in BinaryGrid.value p a..BinaryGrid.value p b, f (x, y)) := by
  induction s with
  | nil =>
      cases y₀
      have hint : IntervalIntegrable (fun x => f (x, ())) volume
          (BinaryGrid.value p a) (BinaryGrid.value p b) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff p a b).2 hab)]
        exact hsmooth
      exact mem_riemannCell hab hint hc
  | cons d ds ih =>
      rcases y₀ with ⟨t₀, z₀⟩
      set va := BinaryGrid.value p a
      set vb := BinaryGrid.value p b
      have habR : va ≤ vb := (BinaryGrid.value_le_value_iff p a b).2 hab
      refine ⟨?_, fun hsm => ?_⟩
      · simp only [riemannCellCarrier, Jet.get_ofFn]
        have h0 := hsmooth.2 0 (Nat.zero_le d)
        simp only [taylorCoeff_zero] at h0
        exact ih (fun x hx => (hc x hx).1) h0
      · have hc_sm : c.smooth = true := by simpa [riemannCellCarrier] using hsm
        rcases hsmooth with ⟨⟨U_t, U_z, hUt_open, ht₀, hUz_mem, hcd, hcont⟩, hrec⟩
        have hcont_at : ContinuousAt (fun y : ℝ × DomPoint ds => ∫ x in va..vb, f (x, y)) (t₀, z₀) := by
          refine continuousAt_integral_of_continuousOn habR
            (prod_mem_nhds (hUt_open.mem_nhds ht₀) hUz_mem) ?_
          have h0 := hcont 0 (Nat.zero_le d)
          simp only [iteratedDeriv_zero] at h0
          exact h0.congr (fun ⟨_, _, _⟩ _ => rfl)
        have hparam : ∀ z ∈ U_z,
            ContDiffOn ℝ d (fun τ => ∫ x in va..vb, f (x, (τ, z))) U_t ∧
            ∀ k ≤ d, ∀ τ ∈ U_t,
              iteratedDeriv k (fun σ => ∫ x in va..vb, f (x, (σ, z))) τ =
                ∫ x in va..vb, iteratedDeriv k (fun σ => f (x, (σ, z))) τ := by
          intro z hz
          refine parametric_deriv_integral habR hUt_open (fun x hx => hcd x hx z hz) ?_
          intro k hk
          exact (hcont k hk).comp (continuousOn_snd.prodMk (continuousOn_fst.prodMk continuousOn_const))
            (fun ⟨τ, x⟩ ⟨hτ, hx⟩ => ⟨hx, hτ, hz⟩)
        refine ⟨hcont_at, ?_, fun k => ?_⟩
        · filter_upwards [hUz_mem] with z hz
          exact (hparam z hz).1.contDiffAt (hUt_open.mem_nhds ht₀)
        · simp only [riemannCellCarrier, Jet.get_ofFn]
          have hsub : SoundAt p ds (riemannCellCarrier p ds a b (c.get k)) z₀
              (fun z => ∫ x in va..vb, taylorCoeff k.1 (fun τ => f (x, (τ, z))) t₀) :=
            ih (fun x hx => ((hc x hx).2 hc_sm).2.2 k) (hrec k.1 (Nat.lt_succ_iff.mp k.2))
          refine soundAt_congr ?_ hsub
          filter_upwards [hUz_mem] with z hz
          have heq := (hparam z hz).2 k.1 (Nat.lt_succ_iff.mp k.2) t₀ ht₀
          simp only [taylorCoeff]
          rw [heq, intervalIntegral.integral_div]

/-- Soundness of `sumRiemannCellsCarrier` over any valid grid partition of `[lo, hi]`. -/
theorem soundAt_sumRiemannCellsCarrier {p : Nat} {s : Shape} {lo hi : Int}
    {cells : List (Int × Int)} (hpart : isValidPartition lo hi cells = true)
    {y₀ : DomPoint s} {f : ℝ × DomPoint s → ℝ} {fC : SInterval → Carrier s}
    (hfC : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      x ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi) →
      SoundAt p s (fC I) y₀ (fun y => f (x, y)))
    (hsmooth : ParamSmoothOn s f (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)) y₀) :
    SoundAt p s (sumRiemannCellsCarrier p s fC cells) y₀
      (fun y => ∫ x in BinaryGrid.value p lo..BinaryGrid.value p hi, f (x, y)) := by
  have hb := mem_isValidPartition_bounds hpart
  have hev_eq : (fun y => (cells.map fun c =>
      ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f (x, y)).sum) =ᶠ[nhds y₀]
      (fun y => ∫ x in BinaryGrid.value p lo..BinaryGrid.value p hi, f (x, y)) := by
    filter_upwards [hsmooth.eventually_continuousOn] with y hy
    symm
    apply integral_eq_sum_partition hpart
    intro c hc
    obtain ⟨hc1, hc12, hc2⟩ := hb c hc
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff p c.1 c.2).2 hc12)]
    apply hy.mono
    apply Set.Icc_subset_Icc
    · exact (BinaryGrid.value_le_value_iff p lo c.1).2 hc1
    · exact (BinaryGrid.value_le_value_iff p c.2 hi).2 hc2
  refine soundAt_congr hev_eq ?_
  suffices ∀ (accF : DomPoint s → ℝ) (accC : Carrier s), SoundAt p s accC y₀ accF →
      (∀ c ∈ cells, lo ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ hi) →
      SoundAt p s (cells.foldl (fun acc c =>
          Carrier.add s acc (riemannCellCarrier p s c.1 c.2 (fC ⟨.finite c.1, .finite c.2⟩))) accC)
        y₀
        (fun y => accF y + (cells.map fun c =>
          ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f (x, y)).sum) by
    simpa [sumRiemannCellsCarrier] using this (fun _ => 0) (Carrier.zero s)
      (Carrier.soundAt_zero p s y₀) hb
  clear hpart hb hev_eq
  induction cells with
  | nil => intro accF accC hacc _; simpa using hacc
  | cons c rest ih =>
      intro accF accC hacc hb
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      obtain ⟨hc1, hc12, hc2⟩ := hb c (by simp)
      have hsub : Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) ⊆
          Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi) :=
        Set.Icc_subset_Icc
          ((BinaryGrid.value_le_value_iff p lo c.1).2 hc1)
          ((BinaryGrid.value_le_value_iff p c.2 hi).2 hc2)
      have hcell := soundAt_riemannCellCarrier hc12
        (fun x hx => hfC ⟨.finite c.1, .finite c.2⟩ x
          ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.1,
           by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.2⟩
          (hsub (by simpa using hx)))
        (hsmooth.mono hsub)
      have hnext := ih
        (fun y => accF y + ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f (x, y))
        (Carrier.add s accC (riemannCellCarrier p s c.1 c.2 (fC ⟨.finite c.1, .finite c.2⟩)))
        (Carrier.soundAt_add hacc hcell)
        (fun c' hc' => hb c' (by simp [hc']))
      simpa [add_assoc] using hnext

/-- Soundness of `integral01Carrier`: encloses `fun y => ∫ x in 0..1, f (x, y)` together with
    all parametric partial derivatives specified by shape `s`. -/
theorem soundAt_integral01Carrier {p depth : Nat} {s : Shape}
    {y₀ : DomPoint s} {f : ℝ × DomPoint s → ℝ} {fC : SInterval → Carrier s}
    (hfC : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → x ∈ Set.Icc (0 : ℝ) 1 →
      SoundAt p s (fC I) y₀ (fun y => f (x, y)))
    (hsmooth : ParamSmoothOn s f (Set.Icc 0 1) y₀) :
    SoundAt p s (integral01Carrier p depth s fC) y₀
      (fun y => ∫ x in (0 : ℝ)..1, f (x, y)) := by
  have hpart := isValidPartition_uniformPartition depth (BinaryGrid.scale_pos p).le
  have h01 : BinaryGrid.value p 0 = 0 ∧ BinaryGrid.value p (BinaryGrid.scale p) = 1 :=
    ⟨BinaryGrid.value_zero p, BinaryGrid.value_scale p⟩
  have hs' : ParamSmoothOn s f
      (Set.Icc (BinaryGrid.value p 0) (BinaryGrid.value p (BinaryGrid.scale p))) y₀ := by
    simpa [h01.1, h01.2] using hsmooth
  simpa [integral01Carrier, h01.1, h01.2] using
    soundAt_sumRiemannCellsCarrier hpart
      (fun I x hx hx01 => hfC I x hx (by simpa [h01.1, h01.2] using hx01)) hs'

private theorem valInterval_add (s : Shape) (a b : Carrier s) :
    Carrier.valInterval s (Carrier.add s a b) =
      SInterval.add (Carrier.valInterval s a) (Carrier.valInterval s b) := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
      simp only [Carrier.valInterval, Carrier.add, Jet.get_ofFn]
      exact ih _ _

private theorem valInterval_zero (s : Shape) :
    Carrier.valInterval s (Carrier.zero s) = SInterval.zero := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
      simp only [Carrier.valInterval, Carrier.zero, Carrier.ofSInterval, Jet.get_ofFn, ↓reduceIte]
      exact ih

/-- Unconditional value-interval soundness of `integral01Carrier` for any continuous-in-`x`
    integrand (even if `f` is nonsmooth in the parameters `y`). -/
theorem mem_valInterval_integral01Carrier {p depth : Nat} {s : Shape}
    {y₀ : DomPoint s} {f : ℝ × DomPoint s → ℝ} {fC : SInterval → Carrier s}
    (hfC : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → x ∈ Set.Icc (0 : ℝ) 1 →
      SoundAt p s (fC I) y₀ (fun y => f (x, y)))
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc 0 1)) :
    SInterval.mem p (∫ x in (0 : ℝ)..1, f (x, y₀))
      (Carrier.valInterval s (integral01Carrier p depth s fC)) := by
  have hval_sum : ∀ (cells : List (Int × Int)) (accC : Carrier s),
      Carrier.valInterval s (cells.foldl (fun acc c =>
        Carrier.add s acc (riemannCellCarrier p s c.1 c.2 (fC ⟨.finite c.1, .finite c.2⟩))) accC) =
      cells.foldl (fun acc c =>
        SInterval.add acc (riemannCell p c.1 c.2 (Carrier.valInterval s (fC ⟨.finite c.1, .finite c.2⟩))))
        (Carrier.valInterval s accC) := by
    intro cells
    induction cells with
    | nil => intro accC; rfl
    | cons c rest ih =>
        intro accC
        simp only [List.foldl_cons]
        rw [ih, valInterval_add, valInterval_riemannCellCarrier]
  have heq : Carrier.valInterval s (integral01Carrier p depth s fC) =
      integral01Uniform p depth (fun I => Carrier.valInterval s (fC I)) := by
    simp only [integral01Carrier, sumRiemannCellsCarrier, integral01Uniform, sumRiemannCells]
    rw [hval_sum, valInterval_zero]
  rw [heq]
  exact mem_integral01Uniform (fun I x hx hx01 => Carrier.mem_valInterval (hfC I x hx hx01)) hcont

end ParametricIntegral

/-! ### Higher-Order Taylor Quadrature Under the Integral Sign (`integral01TaylorCarrier`) -/

section ParametricTaylorIntegral

open scoped ContDiff

/-- Check whether `j : Carrier (m :: d :: ds)` and every inner degree-`d` sub-jet carry `smooth = true`. -/
def jetAndSubJetsSmooth {m d : Nat} {ds : Shape} (j : Carrier (m :: d :: ds)) : Bool :=
  j.smooth && allUpTo (fun k =>
    if hk : k < m + 1 then (j.get ⟨k, hk⟩).smooth else true) (m + 1)

theorem jetAndSubJetsSmooth_iff {m d : Nat} {ds : Shape} (j : Carrier (m :: d :: ds)) :
    jetAndSubJetsSmooth j = true ↔
      j.smooth = true ∧ ∀ k : Fin (m + 1), (j.get k).smooth = true := by
  simp only [jetAndSubJetsSmooth, Bool.and_eq_true, allUpTo_eq_true]
  constructor
  · rintro ⟨hsm, hsub⟩
    exact ⟨hsm, fun k => by simpa [k.2] using hsub k.1 k.2⟩
  · rintro ⟨hsm, hsub⟩
    exact ⟨hsm, fun k hk => by simpa [hk] using hsub ⟨k, hk⟩⟩

/-- Lift `taylorQuadCell` to arbitrary outer differentiation shape `s : Shape`:
    - `s = []`: evaluates `taylorQuadCell p n a b midJet cellJet`.
    - `s = d :: ds`: when `midJet` and `cellJet` and all their degree-`d` sub-jets are smooth,
      transposes the `n` / `(n + 1)` inner quadrature axis with the outer `d` derivative axis
      and evaluates `taylorQuadCellCarrier p n ds` for each outer derivative slot `j : Fin (d + 1)`.
      Otherwise falls back cleanly to `riemannCellCarrier` (when `cell0.smooth`) or `Carrier.nonsmooth`. -/
def taylorQuadCellCarrier (p n : Nat) : (s : Shape) → Int → Int →
    Carrier (n :: s) → Carrier ((n + 1) :: s) → Carrier s
  | [], a, b, midJet, cellJet => taylorQuadCell p n a b midJet cellJet
  | d :: ds, a, b, midJet, cellJet =>
      let cell0 := cellJet.get ⟨0, Nat.zero_lt_succ (n + 1)⟩
      if jetAndSubJetsSmooth midJet && jetAndSubJetsSmooth cellJet then
        Jet.ofFn true fun j =>
          let midSlice : Carrier (n :: ds) :=
            Jet.ofFn true fun k => (midJet.get k).get j
          let cellSlice : Carrier ((n + 1) :: ds) :=
            Jet.ofFn true fun k => (cellJet.get k).get j
          taylorQuadCellCarrier p n ds a b midSlice cellSlice
      else if cell0.smooth then
        riemannCellCarrier p (d :: ds) a b cell0
      else
        Carrier.nonsmooth (d :: ds) (riemannCell p a b (Carrier.valInterval (d :: ds) cell0))

/-- Sum `taylorQuadCellCarrier` enclosures over a list of grid subintervals. -/
def sumTaylorCellsCarrier (p n : Nat) (s : Shape)
    (fMid : Int → Int → Carrier (n :: s))
    (fCell : Int → Int → Carrier ((n + 1) :: s))
    (cells : List (Int × Int)) : Carrier s :=
  match s with
  | [] => sumTaylorCells p n fMid fCell cells
  | d :: ds =>
      cells.foldl (fun acc c =>
        Carrier.add (d :: ds) acc
          (taylorQuadCellCarrier p n (d :: ds) c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2)))
        (Carrier.zero (d :: ds))

/-- Uniform order-`n` Taylor quadrature on `[0, 1]` lifted to arbitrary outer shape `s : Shape`:
    at `s = []` delegates directly to `sumTaylorCells`; at `s = d :: ds` transposes the
    quadrature and outer differentiation axes with automatic Riemann / nonsmooth fallback. -/
def integral01TaylorCarrier (p n depth : Nat) (s : Shape)
    (fMid : Int → Int → Carrier (n :: s))
    (fCell : Int → Int → Carrier ((n + 1) :: s)) : Carrier s :=
  match s with
  | [] => sumTaylorCells p n fMid fCell (uniformPartition depth 0 (BinaryGrid.scale p))
  | d :: ds =>
      sumTaylorCellsCarrier p n (d :: ds) fMid fCell
        (uniformPartition depth 0 (BinaryGrid.scale p))

/-! #### Schwarz Symmetry of Mixed Partial Derivatives & `ParamTaylorSmoothOn` -/

private theorem deriv_snd_comp_prod {F : ℝ × ℝ → ℝ} {x t : ℝ}
    (hF : DifferentiableAt ℝ F (x, t)) :
    deriv (fun σ => F (x, σ)) t = fderiv ℝ F (x, t) (0, 1) := by
  have hd : HasDerivAt (fun σ : ℝ => (x, σ)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hF.hasFDerivAt.comp_hasDerivAt t hd).deriv

private theorem deriv_fst_comp_prod {F : ℝ × ℝ → ℝ} {x t : ℝ}
    (hF : DifferentiableAt ℝ F (x, t)) :
    deriv (fun τ => F (τ, t)) x = fderiv ℝ F (x, t) (1, 0) := by
  have hd : HasDerivAt (fun τ : ℝ => (τ, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact (hF.hasFDerivAt.comp_hasDerivAt x hd).deriv

private theorem schwarz_deriv_deriv_of_contDiffOn {F : ℝ × ℝ → ℝ}
    {U_x U_t : Set ℝ} (hUx : IsOpen U_x) (hUt : IsOpen U_t)
    (hF : ContDiffOn ℝ ∞ F (U_x ×ˢ U_t)) {x t : ℝ} (hx : x ∈ U_x) (ht : t ∈ U_t) :
    deriv (fun τ => deriv (fun σ => F (τ, σ)) t) x =
      deriv (fun σ => deriv (fun τ => F (τ, σ)) x) t := by
  have hopen : IsOpen (U_x ×ˢ U_t) := hUx.prod hUt
  have hF_at : ContDiffAt ℝ ∞ F (x, t) := hF.contDiffAt (hopen.mem_nhds ⟨hx, ht⟩)
  have hsymm := (hF_at.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hd1 : HasFDerivAt (fun p : ℝ × ℝ => fderiv ℝ F p) (fderiv ℝ (fderiv ℝ F) (x, t)) (x, t) :=
    ((hF_at.fderiv_right (m := (1 : Nat)) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hev_t : (fun τ => deriv (fun σ => F (τ, σ)) t) =ᶠ[nhds x]
      (fun τ => fderiv ℝ F (τ, t) (0, 1)) := by
    filter_upwards [hUx.mem_nhds hx] with τ hτ
    have hFτ : ContDiffAt ℝ ∞ F (τ, t) := hF.contDiffAt (hopen.mem_nhds ⟨hτ, ht⟩)
    exact deriv_snd_comp_prod (hFτ.differentiableAt (by simp))
  have hder_lhs : HasDerivAt (fun τ => fderiv ℝ F (τ, t) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (x, t) (1, 0) (0, 1)) x := by
    have hcomp : HasFDerivAt (fun p : ℝ × ℝ => fderiv ℝ F p (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (fderiv ℝ (fderiv ℝ F) (x, t))) (x, t) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, t) hd1
    have hpath : HasDerivAt (fun τ : ℝ => (τ, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact hcomp.comp_hasDerivAt x hpath
  have hev_x : (fun σ => deriv (fun τ => F (τ, σ)) x) =ᶠ[nhds t]
      (fun σ => fderiv ℝ F (x, σ) (1, 0)) := by
    filter_upwards [hUt.mem_nhds ht] with σ hσ
    have hFσ : ContDiffAt ℝ ∞ F (x, σ) := hF.contDiffAt (hopen.mem_nhds ⟨hx, hσ⟩)
    exact deriv_fst_comp_prod (hFσ.differentiableAt (by simp))
  have hder_rhs : HasDerivAt (fun σ => fderiv ℝ F (x, σ) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (x, t) (0, 1) (1, 0)) t := by
    have hcomp : HasFDerivAt (fun p : ℝ × ℝ => fderiv ℝ F p (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (fderiv ℝ (fderiv ℝ F) (x, t))) (x, t) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, t) hd1
    have hpath : HasDerivAt (fun σ : ℝ => (x, σ)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact hcomp.comp_hasDerivAt t hpath
  rw [hev_t.deriv_eq, hder_lhs.deriv, hev_x.deriv_eq, hder_rhs.deriv, hsymm]

private theorem contDiffOn_partial_snd {F : ℝ × ℝ → ℝ} {U_x U_t : Set ℝ}
    (hUx : IsOpen U_x) (hUt : IsOpen U_t) (hF : ContDiffOn ℝ ∞ F (U_x ×ˢ U_t)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv (fun σ => F (p.1, σ)) p.2) (U_x ×ˢ U_t) := by
  have hopen : IsOpen (U_x ×ˢ U_t) := hUx.prod hUt
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ F) (U_x ×ˢ U_t) := by
    have h1 := hF.fderivWithin hopen.uniqueDiffOn (m := ∞) (by simp)
    refine h1.congr fun p hp => ?_
    exact (fderivWithin_of_isOpen hopen hp).symm
  have happ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ F p (0, 1)) (U_x ×ˢ U_t) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hdf
  refine happ.congr fun p hp => ?_
  rcases p with ⟨x, t⟩
  have hFp : ContDiffAt ℝ ∞ F (x, t) := hF.contDiffAt (hopen.mem_nhds hp)
  exact deriv_snd_comp_prod (hFp.differentiableAt (by simp))

private theorem contDiffOn_partial_fst {F : ℝ × ℝ → ℝ} {U_x U_t : Set ℝ}
    (hUx : IsOpen U_x) (hUt : IsOpen U_t) (hF : ContDiffOn ℝ ∞ F (U_x ×ˢ U_t)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv (fun τ => F (τ, p.2)) p.1) (U_x ×ˢ U_t) := by
  have hopen : IsOpen (U_x ×ˢ U_t) := hUx.prod hUt
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ F) (U_x ×ˢ U_t) := by
    have h1 := hF.fderivWithin hopen.uniqueDiffOn (m := ∞) (by simp)
    refine h1.congr fun p hp => ?_
    exact (fderivWithin_of_isOpen hopen hp).symm
  have happ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ F p (1, 0)) (U_x ×ˢ U_t) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hdf
  refine happ.congr fun p hp => ?_
  rcases p with ⟨x, t⟩
  have hFp : ContDiffAt ℝ ∞ F (x, t) := hF.contDiffAt (hopen.mem_nhds hp)
  exact deriv_fst_comp_prod (hFp.differentiableAt (by simp))

private theorem schwarz_deriv_iteratedDeriv_of_contDiffOn {j : Nat} {U_x U_t : Set ℝ}
    (hUx : IsOpen U_x) (hUt : IsOpen U_t) :
    ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ F (U_x ×ˢ U_t) →
      ∀ {x t : ℝ}, x ∈ U_x → t ∈ U_t →
        deriv (fun τ => iteratedDeriv j (fun σ => F (τ, σ)) t) x =
          iteratedDeriv j (fun σ => deriv (fun τ => F (τ, σ)) x) t := by
  induction j with
  | zero =>
      intro F _ x t _ _
      simp [iteratedDeriv_zero]
  | succ j ih =>
      intro F hF x t hx ht
      have hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv (fun σ => F (p.1, σ)) p.2) (U_x ×ˢ U_t) :=
        contDiffOn_partial_snd hUx hUt hF
      have hev_x : (fun τ => iteratedDeriv (j + 1) (fun σ => F (τ, σ)) t) =ᶠ[nhds x]
          (fun τ => iteratedDeriv j (fun σ => deriv (fun ρ => F (τ, ρ)) σ) t) := by
        filter_upwards with τ
        rw [iteratedDeriv_succ']
      rw [hev_x.deriv_eq, ih hG hx ht]
      have hev_t : (fun σ => deriv (fun τ => deriv (fun ρ => F (τ, ρ)) σ) x) =ᶠ[nhds t]
          (fun σ => deriv (fun ρ => deriv (fun τ => F (τ, ρ)) x) σ) := by
        filter_upwards [hUt.mem_nhds ht] with σ hσ
        exact schwarz_deriv_deriv_of_contDiffOn hUx hUt hF hx hσ
      rw [hev_t.iteratedDeriv_eq, ← iteratedDeriv_succ']

private theorem schwarz_iteratedDeriv_of_contDiffOn {k j : Nat} {U_x U_t : Set ℝ}
    (hUx : IsOpen U_x) (hUt : IsOpen U_t) :
    ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ F (U_x ×ˢ U_t) →
      ∀ {x t : ℝ}, x ∈ U_x → t ∈ U_t →
        iteratedDeriv k (fun τ => iteratedDeriv j (fun σ => F (τ, σ)) t) x =
          iteratedDeriv j (fun σ => iteratedDeriv k (fun τ => F (τ, σ)) x) t := by
  induction k with
  | zero =>
      intro F _ x t _ _
      simp [iteratedDeriv_zero]
  | succ k ih =>
      intro F hF x t hx ht
      rw [iteratedDeriv_succ']
      have hev_x : (fun τ => deriv (fun τ' => iteratedDeriv j (fun σ => F (τ', σ)) t) τ) =ᶠ[nhds x]
          (fun τ => iteratedDeriv j (fun σ => deriv (fun τ' => F (τ', σ)) τ) t) := by
        filter_upwards [hUx.mem_nhds hx] with τ hτ
        exact schwarz_deriv_iteratedDeriv_of_contDiffOn hUx hUt hF hτ ht
      rw [hev_x.iteratedDeriv_eq]
      have hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv (fun τ' => F (τ', p.2)) p.1) (U_x ×ˢ U_t) :=
        contDiffOn_partial_fst hUx hUt hF
      rw [ih hG hx ht]
      have hev_t : (fun σ => iteratedDeriv k (fun τ => deriv (fun τ' => F (τ', σ)) τ) x) =ᶠ[nhds t]
          (fun σ => iteratedDeriv (k + 1) (fun τ => F (τ, σ)) x) := by
        filter_upwards with σ
        rw [← iteratedDeriv_succ']
      rw [hev_t.iteratedDeriv_eq]

private theorem schwarz_taylorCoeff_of_contDiffOn {k j : Nat} {U_x U_t : Set ℝ}
    (hUx : IsOpen U_x) (hUt : IsOpen U_t) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (U_x ×ˢ U_t))
    {x t : ℝ} (hx : x ∈ U_x) (ht : t ∈ U_t) :
    taylorCoeff k (fun τ => taylorCoeff j (fun σ => F (τ, σ)) t) x =
      taylorCoeff j (fun σ => taylorCoeff k (fun τ => F (τ, σ)) x) t := by
  simp only [taylorCoeff, div_eq_inv_mul, iteratedDeriv_const_mul_field]
  rw [schwarz_iteratedDeriv_of_contDiffOn hUx hUt hF hx ht]
  ring

/-- Parametric Taylor smoothness predicate for lifting order-`n` Taylor quadrature to arbitrary
    outer shape `s : Shape`:
    - `s = []`: requires only `ContinuousOn (fun x => f (x, ())) A`.
    - `s = d :: ds`: combines `ParamSmoothOn (d :: ds)`, recursive `ParamTaylorSmoothOn n ds`,
      joint continuity of each outer Taylor coefficient slice at `(x, z₀)`, `ContDiffAt ℝ (n + 1)`
      in `x` on a neighborhood of `z₀`, and Schwarz symmetry of mixed partial derivatives. -/
def ParamTaylorSmoothOn (n : Nat) : (s : Shape) → (ℝ × DomPoint s → ℝ) → Set ℝ → DomPoint s → Prop
  | [], f, A, () => ContinuousOn (fun x => f (x, ())) A
  | d :: ds, f, A, (t₀, z₀) =>
      ParamSmoothOn (d :: ds) f A (t₀, z₀) ∧
      (∀ j ≤ d,
        ParamTaylorSmoothOn n ds
          (fun q : ℝ × DomPoint ds => taylorCoeff j (fun σ => f (q.1, (σ, q.2))) t₀) A z₀) ∧
      (∀ j ≤ d, ∀ x ∈ A,
        ContinuousAt
          (fun q : ℝ × DomPoint ds => taylorCoeff j (fun σ => f (q.1, (σ, q.2))) t₀) (x, z₀) ∧
        ∀ᶠ z in nhds z₀,
          ContDiffAt ℝ (n + 1) (fun τ => taylorCoeff j (fun σ => f (τ, (σ, z))) t₀) x ∧
          ∀ k ≤ n + 1,
            taylorCoeff k (fun τ => taylorCoeff j (fun σ => f (τ, (σ, z))) t₀) x =
              taylorCoeff j (fun σ => taylorCoeff k (fun τ => f (τ, (σ, z))) x) t₀)

theorem ParamTaylorSmoothOn.mono {n : Nat} {s : Shape} {f : ℝ × DomPoint s → ℝ}
    {A B : Set ℝ} {y₀ : DomPoint s}
    (hsub : B ⊆ A) (h : ParamTaylorSmoothOn n s f A y₀) : ParamTaylorSmoothOn n s f B y₀ := by
  induction s with
  | nil => exact ContinuousOn.mono h hsub
  | cons d ds ih =>
      rcases y₀ with ⟨t₀, z₀⟩
      exact ⟨h.1.mono hsub, fun j hj => ih (h.2.1 j hj), fun j hj x hx => h.2.2 j hj x (hsub hx)⟩

/-- Any function that is `C^∞` on an open product `U_x ×ˢ U` (`A ⊆ U_x`, `U ∈ nhds y₀`)
    satisfies `ParamTaylorSmoothOn n s f A y₀` for every quadrature order `n`. -/
theorem paramTaylorSmoothOn_of_contDiffOn {n : Nat} {s : Shape} {f : ℝ × DomPoint s → ℝ}
    {A U_x : Set ℝ} {U : Set (DomPoint s)} {y₀ : DomPoint s}
    (hUx : IsOpen U_x) (hAx : A ⊆ U_x) (hU : U ∈ nhds y₀)
    (hf : ContDiffOn ℝ ∞ f (U_x ×ˢ U)) :
    ParamTaylorSmoothOn n s f A y₀ := by
  induction s with
  | nil =>
      cases y₀
      have hmem : () ∈ U := mem_of_mem_nhds hU
      have hcont : ContinuousOn f (U_x ×ˢ U) := hf.continuousOn
      exact (hcont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hAx hx, hmem⟩))
  | cons d ds ih =>
      rcases y₀ with ⟨t₀, z₀⟩
      have hU' : U ∈ nhds t₀ ×ˢ nhds z₀ := by
        rw [← nhds_prod_eq]
        exact hU
      obtain ⟨U_t', hUt', U_z', hUz', hsub'⟩ := Filter.mem_prod_iff.mp hU'
      obtain ⟨U_t, hUt_sub, hUt_open, ht₀⟩ := _root_.mem_nhds_iff.mp hUt'
      obtain ⟨U_z, hUz_sub, hUz_open, hz₀⟩ := _root_.mem_nhds_iff.mp hUz'
      have hsub : U_t ×ˢ U_z ⊆ U := (Set.prod_mono hUt_sub hUz_sub).trans hsub'
      have hf' : ContDiffOn ℝ ∞ f (U_x ×ˢ (U_t ×ˢ U_z)) := hf.mono (Set.prod_mono_right hsub)
      have hf_g : ContDiffOn ℝ ∞
          (Function.uncurry fun (p : ℝ × DomPoint ds) (t : ℝ) => f (p.1, (t, p.2)))
          ((U_x ×ˢ U_z) ×ˢ U_t) := by
        refine hf'.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn ?_
        rintro ⟨⟨x, z⟩, t⟩ ⟨⟨hx, hz⟩, ht⟩
        exact ⟨hx, ht, hz⟩
      have hiter : ∀ k : Nat, ContDiffOn ℝ ∞
          (Function.uncurry fun (p : ℝ × DomPoint ds) (t : ℝ) =>
            iteratedDeriv k (fun σ => f (p.1, (σ, p.2))) t)
          ((U_x ×ˢ U_z) ×ˢ U_t) := by
        intro k
        induction k with
        | zero =>
            refine hf_g.congr fun q _ => ?_
            simp [iteratedDeriv_zero]
        | succ k ihk =>
            have hdf := ContDiffOn.fderiv_right (n := ∞)
              (f := fun (p : ℝ × DomPoint ds) (t : ℝ) =>
                iteratedDeriv k (fun σ => f (p.1, (σ, p.2))) t) hUt_open ihk
            have happ := hdf.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
            refine happ.congr fun q _ => ?_
            dsimp only [Function.uncurry]
            rw [iteratedDeriv_succ]
            rfl
      have hcd_tc : ∀ j : Nat, ContDiffOn ℝ ∞
          (fun p : ℝ × DomPoint ds => taylorCoeff j (fun σ => f (p.1, (σ, p.2))) t₀)
          (U_x ×ˢ U_z) := by
        intro j
        have hslice : ContDiffOn ℝ ∞
            (fun p : ℝ × DomPoint ds => ((j.factorial : ℝ))⁻¹ *
              iteratedDeriv j (fun σ => f (p.1, (σ, p.2))) t₀) (U_x ×ˢ U_z) := by
          refine contDiffOn_const.mul ((hiter j).comp (contDiff_id.prodMk contDiff_const).contDiffOn ?_)
          intro p hp
          exact ⟨hp, ht₀⟩
        refine hslice.congr fun p _ => ?_
        simp [taylorCoeff, div_eq_inv_mul]
      refine ⟨paramSmoothOn_of_contDiffOn hU (hf.mono (Set.prod_mono_left hAx)), ?_, ?_⟩
      · intro j _
        exact ih (hUz_open.mem_nhds hz₀) (hcd_tc j)
      · intro j _ x hx
        have hcont_gj : ContinuousOn
            (fun q : ℝ × DomPoint ds => taylorCoeff j (fun σ => f (q.1, (σ, q.2))) t₀) (U_x ×ˢ U_z) :=
          (hcd_tc j).continuousOn
        have hopen_xz : IsOpen (U_x ×ˢ U_z) := hUx.prod hUz_open
        refine ⟨hcont_gj.continuousAt (hopen_xz.mem_nhds ⟨hAx hx, hz₀⟩), ?_⟩
        filter_upwards [hUz_open.mem_nhds hz₀] with z hz
        have hFz : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f (q.1, (q.2, z))) (U_x ×ˢ U_t) := by
          refine hf'.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn ?_
          rintro ⟨τ, σ⟩ ⟨hτ, hσ⟩
          exact ⟨hτ, hσ, hz⟩
        have hcd_x : ContDiffOn ℝ ∞ (fun τ => taylorCoeff j (fun σ => f (τ, (σ, z))) t₀) U_x := by
          refine (hcd_tc j).comp (contDiff_id.prodMk contDiff_const).contDiffOn ?_
          intro τ hτ
          exact ⟨hτ, hz⟩
        refine ⟨(hcd_x.contDiffAt (hUx.mem_nhds (hAx hx))).of_le (by simp), fun k _ => ?_⟩
        exact schwarz_taylorCoeff_of_contDiffOn hUx hUt_open hFz (hAx hx) ht₀

/-- Any globally `C^∞` function satisfies `ParamTaylorSmoothOn n s f A y₀`. -/
theorem paramTaylorSmoothOn_of_contDiff {n : Nat} {s : Shape} {f : ℝ × DomPoint s → ℝ}
    {A : Set ℝ} {y₀ : DomPoint s} (hf : ContDiff ℝ ∞ f) :
    ParamTaylorSmoothOn n s f A y₀ :=
  paramTaylorSmoothOn_of_contDiffOn isOpen_univ (Set.subset_univ A) Filter.univ_mem hf.contDiffOn

/-! #### Unconditional Value-Interval Soundness & Full `SoundAt` Soundness -/

private theorem soundAt_slice_zero {p m d : Nat} {ds : Shape}
    {j : Carrier (m :: d :: ds)} {x₀ t₀ : ℝ} {z₀ : DomPoint ds} {f : ℝ × DomPoint (d :: ds) → ℝ}
    (hj : SoundAt p (m :: d :: ds) j (x₀, (t₀, z₀)) f) :
    SoundAt p (m :: ds) (Jet.ofFn j.smooth fun k => (j.get k).get ⟨0, Nat.zero_lt_succ d⟩)
      (x₀, z₀) (fun q : ℝ × DomPoint ds => f (q.1, (t₀, q.2))) := by
  refine ⟨?_, fun hsm => ?_⟩
  · rw [Jet.get_ofFn]
    exact hj.1.1
  · have hjm : j.smooth = true := by simpa using hsm
    obtain ⟨hcont, hcd, hcoeff⟩ := hj.2 hjm
    have harg : ContinuousAt (fun q : ℝ × DomPoint ds => (q.1, (t₀, q.2))) (x₀, z₀) :=
      continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
    have hcont1 : ContinuousAt (fun q : ℝ × DomPoint ds => f (q.1, (t₀, q.2))) (x₀, z₀) :=
      hcont.tendsto.comp harg.tendsto
    have hcd1 : ∀ᶠ z in nhds z₀, ContDiffAt ℝ m (fun τ => f (τ, (t₀, z))) x₀ := by
      have hz_arg : ContinuousAt (fun z : DomPoint ds => (t₀, z)) z₀ :=
        continuousAt_const.prodMk continuousAt_id
      exact hz_arg.eventually hcd
    refine ⟨hcont1, hcd1, fun k => ?_⟩
    simp only [Jet.get_ofFn]
    exact (hcoeff k).1

/-- Unconditional value-interval soundness of `taylorQuadCellCarrier` requiring only
    `ContinuousOn (fun x => f (x, y₀)) [va, vb]`. -/
theorem mem_valInterval_taylorQuadCellCarrier {p n : Nat} {s : Shape} {a b : Int} (hab : a ≤ b)
    {y₀ : DomPoint s} {f : ℝ × DomPoint s → ℝ}
    {midJet : Carrier (n :: s)} {cellJet : Carrier ((n + 1) :: s)}
    (hfMid : SoundAt p (n :: s) midJet ((BinaryGrid.value p a + BinaryGrid.value p b) / 2, y₀) f)
    (hfCell : ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
      SoundAt p ((n + 1) :: s) cellJet (x, y₀) f)
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b))) :
    SInterval.mem p (∫ x in BinaryGrid.value p a..BinaryGrid.value p b, f (x, y₀))
      (Carrier.valInterval s (taylorQuadCellCarrier p n s a b midJet cellJet)) := by
  induction s with
  | nil =>
      cases y₀
      have hint : IntervalIntegrable (fun x => f (x, ())) volume
          (BinaryGrid.value p a) (BinaryGrid.value p b) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff p a b).2 hab)]
        exact hcont
      exact mem_taylorQuadCell hab hint hfMid hfCell
  | cons d ds ih =>
      rcases y₀ with ⟨t₀, z₀⟩
      unfold taylorQuadCellCarrier
      dsimp only
      by_cases hsm : (jetAndSubJetsSmooth midJet && jetAndSubJetsSmooth cellJet) = true
      · simp only [hsm, ↓reduceIte, Carrier.valInterval, Jet.get_ofFn]
        rcases Bool.and_eq_true_iff.1 hsm with ⟨hm_sm, hc_sm⟩
        have hm0 : midJet.smooth = true := (jetAndSubJetsSmooth_iff midJet).1 hm_sm |>.1
        have hc0 : cellJet.smooth = true := (jetAndSubJetsSmooth_iff cellJet).1 hc_sm |>.1
        have hmid_sl := soundAt_slice_zero hfMid
        rw [hm0] at hmid_sl
        have hcell_sl : ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
            SoundAt p ((n + 1) :: ds)
              (Jet.ofFn true fun k => (cellJet.get k).get ⟨0, Nat.zero_lt_succ d⟩)
              (x, z₀) (fun q : ℝ × DomPoint ds => f (q.1, (t₀, q.2))) := by
          intro x hx
          have hx' := soundAt_slice_zero (hfCell x hx)
          rw [hc0] at hx'
          exact hx'
        exact ih hmid_sl hcell_sl hcont
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
        have hint : IntervalIntegrable (fun x => f (x, (t₀, z₀))) volume
            (BinaryGrid.value p a) (BinaryGrid.value p b) := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff p a b).2 hab)]
          exact hcont
        have hriem := mem_riemannCell hab hint
          (fun x hx => Carrier.mem_valInterval (hfCell x hx).1)
        split_ifs <;>
          simp only [valInterval_riemannCellCarrier, Carrier.valInterval_nonsmooth] <;>
          exact hriem

private theorem valInterval_sumTaylorCellsCarrier {p n : Nat} {s : Shape}
    {fMid : Int → Int → Carrier (n :: s)} {fCell : Int → Int → Carrier ((n + 1) :: s)}
    {cells : List (Int × Int)} :
    Carrier.valInterval s (sumTaylorCellsCarrier p n s fMid fCell cells) =
      cells.foldl (fun acc c =>
        SInterval.add acc (Carrier.valInterval s
          (taylorQuadCellCarrier p n s c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2))))
        SInterval.zero := by
  cases s with
  | nil => rfl
  | cons d ds =>
      simp only [sumTaylorCellsCarrier]
      suffices ∀ (accC : Carrier (d :: ds)),
          Carrier.valInterval (d :: ds) (cells.foldl (fun acc c =>
            Carrier.add (d :: ds) acc
              (taylorQuadCellCarrier p n (d :: ds) c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2))) accC) =
          cells.foldl (fun acc c =>
            SInterval.add acc (Carrier.valInterval (d :: ds)
              (taylorQuadCellCarrier p n (d :: ds) c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2))))
            (Carrier.valInterval (d :: ds) accC) by
        simpa [valInterval_zero] using this (Carrier.zero (d :: ds))
      induction cells with
      | nil => intro accC; rfl
      | cons c rest ih =>
          intro accC
          simp only [List.foldl_cons]
          rw [ih, valInterval_add]

/-- Unconditional value-interval soundness of `integral01TaylorCarrier` for ANY `s : Shape`
    requiring only `ContinuousOn (fun x => f (x, y₀)) (Set.Icc 0 1)`. -/
theorem mem_valInterval_integral01TaylorCarrier {p n depth : Nat} {s : Shape}
    {y₀ : DomPoint s} {f : ℝ × DomPoint s → ℝ}
    {fMid : Int → Int → Carrier (n :: s)} {fCell : Int → Int → Carrier ((n + 1) :: s)}
    (hfMid : ∀ (a b : Int), 0 ≤ a → a ≤ b → b ≤ BinaryGrid.scale p →
      SoundAt p (n :: s) (fMid a b) ((BinaryGrid.value p a + BinaryGrid.value p b) / 2, y₀) f)
    (hfCell : ∀ (a b : Int), 0 ≤ a → a ≤ b → b ≤ BinaryGrid.scale p →
      ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
        SoundAt p ((n + 1) :: s) (fCell a b) (x, y₀) f)
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (0 : ℝ) 1)) :
    SInterval.mem p (∫ x in (0 : ℝ)..1, f (x, y₀))
      (Carrier.valInterval s (integral01TaylorCarrier p n depth s fMid fCell)) := by
  have hpart := isValidPartition_uniformPartition depth (BinaryGrid.scale_pos p).le
  have hb := mem_uniformPartition_bounds depth (BinaryGrid.scale_pos p).le
  have h01 : BinaryGrid.value p 0 = 0 ∧ BinaryGrid.value p (BinaryGrid.scale p) = 1 :=
    ⟨BinaryGrid.value_zero p, BinaryGrid.value_scale p⟩
  have hint : ∀ c ∈ uniformPartition depth 0 (BinaryGrid.scale p),
      IntervalIntegrable (fun x => f (x, y₀)) volume (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) := by
    intro c hc
    obtain ⟨hc0, hc12, hc1⟩ := hb c hc
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff p _ _).2 hc12)]
    apply hcont.mono
    apply Set.Icc_subset_Icc
    · simpa [h01.1] using (BinaryGrid.value_le_value_iff p 0 c.1).2 hc0
    · simpa [h01.2] using (BinaryGrid.value_le_value_iff p c.2 (BinaryGrid.scale p)).2 hc1
  have heq_sum := integral_eq_sum_partition hpart hint
  have heq_val : Carrier.valInterval s (integral01TaylorCarrier p n depth s fMid fCell) =
      (uniformPartition depth 0 (BinaryGrid.scale p)).foldl (fun acc c =>
        SInterval.add acc (Carrier.valInterval s
          (taylorQuadCellCarrier p n s c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2))))
        SInterval.zero := by
    cases s with
    | nil => rfl
    | cons d ds => exact valInterval_sumTaylorCellsCarrier
  rw [← h01.1, ← h01.2, heq_sum, heq_val]
  suffices ∀ (cells : List (Int × Int)) (accR : ℝ) (accI : SInterval),
      SInterval.mem p accR accI →
      (∀ c ∈ cells, 0 ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ BinaryGrid.scale p) →
      (∀ c ∈ cells, ContinuousOn (fun x => f (x, y₀))
        (Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2))) →
      SInterval.mem p
        (accR + (cells.map fun c => ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f (x, y₀)).sum)
        (cells.foldl (fun acc c =>
          SInterval.add acc (Carrier.valInterval s
            (taylorQuadCellCarrier p n s c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2)))) accI) by
    simpa using this (uniformPartition depth 0 (BinaryGrid.scale p)) 0 SInterval.zero
      (by simp [SInterval.mem_zero_iff]) hb (fun c hc => by
        obtain ⟨hc0, _, hc1⟩ := hb c hc
        apply hcont.mono
        apply Set.Icc_subset_Icc
        · simpa [h01.1] using (BinaryGrid.value_le_value_iff p 0 c.1).2 hc0
        · simpa [h01.2] using (BinaryGrid.value_le_value_iff p c.2 (BinaryGrid.scale p)).2 hc1)
  intro cells
  induction cells with
  | nil => intro accR accI hacc _ _; simpa using hacc
  | cons c rest ih =>
      intro accR accI hacc hb_c hc_c
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      obtain ⟨hc0, hc12, hc1⟩ := hb_c c (by simp)
      have hc_mem := mem_valInterval_taylorQuadCellCarrier hc12
        (hfMid c.1 c.2 hc0 hc12 hc1) (hfCell c.1 c.2 hc0 hc12 hc1) (hc_c c (by simp))
      have hnext := ih
        (accR + ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f (x, y₀))
        (SInterval.add accI (Carrier.valInterval s
          (taylorQuadCellCarrier p n s c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2))))
        (SInterval.mem_add hacc hc_mem)
        (fun c' hc' => hb_c c' (by simp [hc']))
        (fun c' hc' => hc_c c' (by simp [hc']))
      simpa [add_assoc] using hnext

private theorem soundAt_slice_of_paramTaylor {p m d : Nat} {ds : Shape}
    {jJet : Carrier (m :: d :: ds)} {x₀ t₀ : ℝ} {z₀ : DomPoint ds}
    {f : ℝ × ℝ × DomPoint ds → ℝ}
    (hj : SoundAt p (m :: d :: ds) jJet (x₀, (t₀, z₀)) f)
    (hj_sm : jetAndSubJetsSmooth jJet = true)
    (j : Fin (d + 1))
    (hcont_slice : ContinuousAt
      (fun q : ℝ × DomPoint ds => taylorCoeff j.1 (fun σ => f (q.1, (σ, q.2))) t₀) (x₀, z₀))
    (hschw : ∀ᶠ z in nhds z₀,
      ContDiffAt ℝ m (fun τ => taylorCoeff j.1 (fun σ => f (τ, (σ, z))) t₀) x₀ ∧
      ∀ k ≤ m,
        taylorCoeff k (fun τ => taylorCoeff j.1 (fun σ => f (τ, (σ, z))) t₀) x₀ =
          taylorCoeff j.1 (fun σ => taylorCoeff k (fun τ => f (τ, (σ, z))) x₀) t₀) :
    SoundAt p (m :: ds)
      (Jet.ofFn true fun k => (jJet.get k).get j)
      (x₀, z₀)
      (fun q : ℝ × DomPoint ds => taylorCoeff j.1 (fun σ => f (q.1, (σ, q.2))) t₀) := by
  have ⟨hsm, hsub_sm⟩ := (jetAndSubJetsSmooth_iff jJet).1 hj_sm
  obtain ⟨_, _, hcoeff⟩ := hj.2 hsm
  have hslot : ∀ k : Fin (m + 1),
      SoundAt p ds ((jJet.get k).get j) z₀
        (fun z => taylorCoeff k.1 (fun τ => taylorCoeff j.1 (fun σ => f (τ, (σ, z))) t₀) x₀) := by
    intro k
    have hk_sub := ((hcoeff k).2 (hsub_sm k)).2.2 j
    refine soundAt_congr ?_ hk_sub
    filter_upwards [hschw] with z hz
    exact (hz.2 k.1 (Nat.lt_succ_iff.mp k.2)).symm
  refine ⟨?_, fun _ => ?_⟩
  · simpa [Jet.get_ofFn, taylorCoeff_zero] using hslot ⟨0, Nat.zero_lt_succ m⟩
  · refine ⟨hcont_slice, ?_, fun k => by simpa [Jet.get_ofFn] using hslot k⟩
    filter_upwards [hschw] with z hz
    exact hz.1

/-- Per-cell smoothness requirement for `taylorQuadCellCarrier` and `sumTaylorCellsCarrier`:
    at `s = []` trivial; at `s = d :: ds` requires `ParamSmoothOn` when the Riemann fallback
    is smooth and `ParamTaylorSmoothOn` when the Taylor quadrature axis is smooth. -/
def CellTaylorSmoothOn (n : Nat) : (s : Shape) → (ℝ × DomPoint s → ℝ) → Set ℝ → DomPoint s →
    Carrier (n :: s) → Carrier ((n + 1) :: s) → Prop
  | [], _, _, _, _, _ => True
  | d :: ds, f, A, y₀, midJet, cellJet =>
      let cell0 := cellJet.get ⟨0, Nat.zero_lt_succ (n + 1)⟩
      (cell0.smooth = true → ParamSmoothOn (d :: ds) f A y₀) ∧
      (jetAndSubJetsSmooth midJet && jetAndSubJetsSmooth cellJet = true →
        ParamTaylorSmoothOn n (d :: ds) f A y₀)

/-- Per-cell soundness of `taylorQuadCellCarrier`:
    - `s = []`: requires only `ContinuousOn (fun x => f (x, ())) [va, vb]`.
    - `s = d :: ds`: uses `ParamTaylorSmoothOn` when smooth, falling back cleanly to
      `soundAt_riemannCellCarrier` (`ParamSmoothOn`) or `soundAt_nonsmoothCarrier` (`ContinuousOn`). -/
theorem soundAt_taylorQuadCellCarrier {p n : Nat} {s : Shape} {a b : Int} (hab : a ≤ b)
    {y₀ : DomPoint s} {f : ℝ × DomPoint s → ℝ}
    {midJet : Carrier (n :: s)} {cellJet : Carrier ((n + 1) :: s)}
    (hfMid : SoundAt p (n :: s) midJet ((BinaryGrid.value p a + BinaryGrid.value p b) / 2, y₀) f)
    (hfCell : ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
      SoundAt p ((n + 1) :: s) cellJet (x, y₀) f)
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hsmooth : CellTaylorSmoothOn n s f
      (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)) y₀ midJet cellJet) :
    SoundAt p s (taylorQuadCellCarrier p n s a b midJet cellJet) y₀
      (fun y => ∫ x in BinaryGrid.value p a..BinaryGrid.value p b, f (x, y)) := by
  induction s with
  | nil =>
      cases y₀
      have hint : IntervalIntegrable (fun x => f (x, ())) volume
          (BinaryGrid.value p a) (BinaryGrid.value p b) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff p a b).2 hab)]
        exact hcont
      exact mem_taylorQuadCell hab hint hfMid hfCell
  | cons d ds ih =>
      rcases y₀ with ⟨t₀, z₀⟩
      rcases hsmooth with ⟨hparam_guard, hpt_guard⟩
      set va := BinaryGrid.value p a
      set vb := BinaryGrid.value p b
      have habR : va ≤ vb := (BinaryGrid.value_le_value_iff p a b).2 hab
      set m : ℝ := (va + vb) / 2
      have hm_mem : m ∈ Set.Icc va vb := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      unfold taylorQuadCellCarrier
      dsimp only
      by_cases hsm : (jetAndSubJetsSmooth midJet && jetAndSubJetsSmooth cellJet) = true
      · simp only [hsm, ↓reduceIte]
        have hpt := hpt_guard hsm
        rcases Bool.and_eq_true_iff.1 hsm with ⟨hm_sm, hc_sm⟩
        rcases hpt with ⟨hparam, hrec_pt, hslice_pt⟩
        rcases hparam with ⟨⟨U_t, U_z, hUt_open, ht₀, hUz_mem, hcd_t, hcont_t⟩, _⟩
        have hcont_at : ContinuousAt (fun y : ℝ × DomPoint ds => ∫ x in va..vb, f (x, y)) (t₀, z₀) := by
          refine continuousAt_integral_of_continuousOn habR
            (prod_mem_nhds (hUt_open.mem_nhds ht₀) hUz_mem) ?_
          have h0 := hcont_t 0 (Nat.zero_le d)
          simp only [iteratedDeriv_zero] at h0
          exact h0.congr (fun ⟨_, _, _⟩ _ => rfl)
        have hparam_int : ∀ z ∈ U_z,
            ContDiffOn ℝ d (fun τ => ∫ x in va..vb, f (x, (τ, z))) U_t ∧
            ∀ j ≤ d, ∀ τ ∈ U_t,
              iteratedDeriv j (fun σ => ∫ x in va..vb, f (x, (σ, z))) τ =
                ∫ x in va..vb, iteratedDeriv j (fun σ => f (x, (σ, z))) τ := by
          intro z hz
          refine parametric_deriv_integral habR hUt_open (fun x hx => hcd_t x hx z hz) ?_
          intro j hj
          exact (hcont_t j hj).comp (continuousOn_snd.prodMk (continuousOn_fst.prodMk continuousOn_const))
            (fun ⟨τ, x⟩ ⟨hτ, hx⟩ => ⟨hx, hτ, hz⟩)
        have hslot_sound : ∀ j : Fin (d + 1),
            SoundAt p ds
              (taylorQuadCellCarrier p n ds a b
                (Jet.ofFn true fun k => (midJet.get k).get j)
                (Jet.ofFn true fun k => (cellJet.get k).get j))
              z₀
              (fun z => ∫ x in va..vb, taylorCoeff j.1 (fun σ => f (x, (σ, z))) t₀) := by
          intro j
          have hj_le : j.1 ≤ d := Nat.lt_succ_iff.mp j.2
          have hmid_sl : SoundAt p (n :: ds)
              (Jet.ofFn true fun k => (midJet.get k).get j) (m, z₀)
              (fun q : ℝ × DomPoint ds => taylorCoeff j.1 (fun σ => f (q.1, (σ, q.2))) t₀) := by
            refine soundAt_slice_of_paramTaylor hfMid hm_sm j (hslice_pt j.1 hj_le m hm_mem).1 ?_
            filter_upwards [(hslice_pt j.1 hj_le m hm_mem).2] with z hz
            exact ⟨hz.1.of_le (by exact_mod_cast Nat.le_succ n),
              fun k hk => hz.2 k (Nat.le_succ_of_le hk)⟩
          have hcell_sl : ∀ x ∈ Set.Icc va vb, SoundAt p ((n + 1) :: ds)
              (Jet.ofFn true fun k => (cellJet.get k).get j) (x, z₀)
              (fun q : ℝ × DomPoint ds => taylorCoeff j.1 (fun σ => f (q.1, (σ, q.2))) t₀) := fun x hx =>
            soundAt_slice_of_paramTaylor (hfCell x hx) hc_sm j
              (hslice_pt j.1 hj_le x hx).1 (hslice_pt j.1 hj_le x hx).2
          have hcont_gj : ContinuousOn
              (fun x => taylorCoeff j.1 (fun σ => f (x, (σ, z₀))) t₀) (Set.Icc va vb) := by
            have h0 := (hcont_t j.1 hj_le).comp
              (continuousOn_id.prodMk (continuousOn_const : ContinuousOn (fun _ : ℝ => (t₀, z₀)) _))
              (fun x hx => ⟨hx, ht₀, mem_of_mem_nhds hUz_mem⟩)
            have hdiv : ContinuousOn
                (fun x => iteratedDeriv j.1 (fun σ => f (x, (σ, z₀))) t₀ / (j.1.factorial : ℝ))
                (Set.Icc va vb) := h0.div_const _
            simpa [taylorCoeff] using hdiv
          have hds_smooth : CellTaylorSmoothOn n ds
              (fun q : ℝ × DomPoint ds => taylorCoeff j.1 (fun σ => f (q.1, (σ, q.2))) t₀)
              (Set.Icc va vb) z₀
              (Jet.ofFn true fun k => (midJet.get k).get j)
              (Jet.ofFn true fun k => (cellJet.get k).get j) := by
            cases ds with
            | nil => trivial
            | cons d' ds' =>
                have hpt_j := hrec_pt j.1 hj_le
                exact ⟨fun _ => hpt_j.1, fun _ => hpt_j⟩
          exact ih hmid_sl hcell_sl hcont_gj hds_smooth
        refine ⟨?_, fun _ => ?_⟩
        · simpa [Jet.get_ofFn, taylorCoeff_zero] using hslot_sound ⟨0, Nat.zero_lt_succ d⟩
        · refine ⟨hcont_at, ?_, fun j => ?_⟩
          · filter_upwards [hUz_mem] with z hz
            exact (hparam_int z hz).1.contDiffAt (hUt_open.mem_nhds ht₀)
          · simp only [Jet.get_ofFn]
            refine soundAt_congr ?_ (hslot_sound j)
            filter_upwards [hUz_mem] with z hz
            have heq := (hparam_int z hz).2 j.1 (Nat.lt_succ_iff.mp j.2) t₀ ht₀
            simp only [taylorCoeff]
            rw [heq, intervalIntegral.integral_div]
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
        by_cases hc0 : (cellJet.get ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth = true
        · simp only [hc0, ↓reduceIte]
          exact soundAt_riemannCellCarrier hab (fun x hx => (hfCell x hx).1) (hparam_guard hc0)
        · have hc0f : (cellJet.get ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth = false :=
            Bool.eq_false_iff.mpr hc0
          simp only [hc0f, Bool.false_eq_true, ↓reduceIte]
          have hint : IntervalIntegrable (fun x => f (x, (t₀, z₀))) volume va vb := by
            apply ContinuousOn.intervalIntegrable
            rw [Set.uIcc_of_le habR]
            exact hcont
          exact Carrier.soundAt_nonsmooth (mem_riemannCell hab hint
            (fun x hx => Carrier.mem_valInterval (hfCell x hx).1))

private theorem eventually_continuousOn_of_cells_cons {p d : Nat} {ds : Shape} {lo hi : Int}
    {cells : List (Int × Int)} (hpart : isValidPartition lo hi cells = true)
    {y₀ : DomPoint (d :: ds)} {f : ℝ × DomPoint (d :: ds) → ℝ}
    (hsmooth : ∀ c ∈ cells,
      ParamSmoothOn (d :: ds) f (Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) y₀) :
    ∀ᶠ y in nhds y₀, ContinuousOn (fun x => f (x, y))
      (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)) := by
  have h_all : ∀ c ∈ cells, ∀ᶠ y in nhds y₀, ContinuousOn (fun x => f (x, y))
      (Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) :=
    fun c hc => (hsmooth c hc).eventually_continuousOn
  have h_list : ∀ᶠ y in nhds y₀, ∀ c ∈ cells, ContinuousOn (fun x => f (x, y))
      (Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) := by
    clear hpart hsmooth
    induction cells with
    | nil => exact Filter.Eventually.of_forall fun _ _ hc => nomatch hc
    | cons c rest ih =>
        filter_upwards [h_all c (by simp), ih (fun c' hc' => h_all c' (by simp [hc']))]
          with y hyc hyr c' hc'
        rcases List.mem_cons.mp hc' with rfl | hm
        · exact hyc
        · exact hyr c' hm
  filter_upwards [h_list] with y hy
  clear h_all h_list hsmooth
  induction cells generalizing lo with
  | nil =>
      simp only [isValidPartition, decide_eq_true_eq] at hpart
      subst hpart
      intro x hx
      have heq : x = BinaryGrid.value p lo := le_antisymm hx.2 hx.1
      subst heq
      rw [Set.Icc_self]
      exact continuousWithinAt_singleton
  | cons c rest ih =>
      rcases c with ⟨a, b⟩
      simp only [isValidPartition, Bool.and_eq_true, decide_eq_true_eq] at hpart
      rcases hpart with ⟨⟨rfl, hab⟩, hrest⟩
      have habR : BinaryGrid.value p a ≤ BinaryGrid.value p b :=
        (BinaryGrid.value_le_value_iff p a b).2 hab
      have hbhi : b ≤ hi := le_hi_of_isValidPartition hrest
      have hbhiR : BinaryGrid.value p b ≤ BinaryGrid.value p hi :=
        (BinaryGrid.value_le_value_iff p b hi).2 hbhi
      have h1 : ContinuousOn (fun x => f (x, y)) (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)) :=
        hy (a, b) (by simp)
      have h2 : ContinuousOn (fun x => f (x, y)) (Set.Icc (BinaryGrid.value p b) (BinaryGrid.value p hi)) :=
        ih hrest (fun c' hc' => hy c' (by simp [hc']))
      simpa [Set.Icc_union_Icc_eq_Icc habR hbhiR] using
        ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc isClosed_Icc

private def isAllNonsmooth : (s : Shape) → Carrier s → Bool
  | [], _ => true
  | d :: ds, j => !j.smooth && isAllNonsmooth ds (j.get ⟨0, Nat.zero_lt_succ d⟩)

private theorem isAllNonsmooth_nonsmooth (s : Shape) (I : SInterval) :
    isAllNonsmooth s (Carrier.nonsmooth s I) = true := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
      simp only [isAllNonsmooth, Carrier.nonsmooth, Jet.smooth_ofFn, Jet.get_ofFn, Bool.not_false,
        Bool.true_and]
      exact ih

private theorem isAllNonsmooth_add_left {s : Shape} {a b : Carrier s}
    (ha : isAllNonsmooth s a = true) : isAllNonsmooth s (Carrier.add s a b) = true := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
      simp only [isAllNonsmooth, Carrier.add, Jet.smooth_ofFn, Jet.get_ofFn, Bool.and_eq_true] at ha ⊢
      have hasm : a.smooth = false := by simpa using ha.1
      exact ⟨by simp [hasm], ih ha.2⟩

private theorem isAllNonsmooth_add_right {s : Shape} {a b : Carrier s}
    (hb : isAllNonsmooth s b = true) : isAllNonsmooth s (Carrier.add s a b) = true := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
      simp only [isAllNonsmooth, Carrier.add, Jet.smooth_ofFn, Jet.get_ofFn, Bool.and_eq_true] at hb ⊢
      have hbsm : b.smooth = false := by simpa using hb.1
      exact ⟨by simp [hbsm], ih hb.2⟩

private theorem soundAt_of_isAllNonsmooth {p : Nat} {s : Shape} {c : Carrier s}
    {y₀ : DomPoint s} {F : DomPoint s → ℝ}
    (hns : isAllNonsmooth s c = true)
    (hmem : SInterval.mem p (F y₀) (Carrier.valInterval s c)) :
    SoundAt p s c y₀ F := by
  induction s with
  | nil =>
      cases y₀
      exact hmem
  | cons d ds ih =>
      rcases y₀ with ⟨t₀, z₀⟩
      simp only [isAllNonsmooth, Bool.and_eq_true] at hns
      have hsm : c.smooth = false := by simpa using hns.1
      refine ⟨?_, fun h => by simp [hsm] at h⟩
      exact ih (F := fun z => F (t₀, z)) hns.2 hmem

private theorem mem_valInterval_sumTaylorCellsCarrier {p n : Nat} {s : Shape} {lo hi : Int}
    {cells : List (Int × Int)} (hpart : isValidPartition lo hi cells = true)
    {y₀ : DomPoint s} {f : ℝ × DomPoint s → ℝ}
    {fMid : Int → Int → Carrier (n :: s)} {fCell : Int → Int → Carrier ((n + 1) :: s)}
    (hfMid : ∀ c ∈ cells,
      SoundAt p (n :: s) (fMid c.1 c.2) ((BinaryGrid.value p c.1 + BinaryGrid.value p c.2) / 2, y₀) f)
    (hfCell : ∀ c ∈ cells, ∀ x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2),
      SoundAt p ((n + 1) :: s) (fCell c.1 c.2) (x, y₀) f)
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi))) :
    SInterval.mem p (∫ x in BinaryGrid.value p lo..BinaryGrid.value p hi, f (x, y₀))
      (Carrier.valInterval s (sumTaylorCellsCarrier p n s fMid fCell cells)) := by
  have hb := mem_isValidPartition_bounds hpart
  have hint : ∀ c ∈ cells,
      IntervalIntegrable (fun x => f (x, y₀)) volume (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) := by
    intro c hc
    obtain ⟨hc1, hc12, hc2⟩ := hb c hc
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff p c.1 c.2).2 hc12)]
    exact hcont.mono (Set.Icc_subset_Icc
      ((BinaryGrid.value_le_value_iff p lo c.1).2 hc1)
      ((BinaryGrid.value_le_value_iff p c.2 hi).2 hc2))
  rw [integral_eq_sum_partition hpart hint, valInterval_sumTaylorCellsCarrier]
  suffices ∀ (accR : ℝ) (accI : SInterval), SInterval.mem p accR accI →
      (∀ c ∈ cells, lo ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ hi) →
      (∀ c ∈ cells,
        SoundAt p (n :: s) (fMid c.1 c.2) ((BinaryGrid.value p c.1 + BinaryGrid.value p c.2) / 2, y₀) f) →
      (∀ c ∈ cells, ∀ x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2),
        SoundAt p ((n + 1) :: s) (fCell c.1 c.2) (x, y₀) f) →
      SInterval.mem p
        (accR + (cells.map fun c => ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f (x, y₀)).sum)
        (cells.foldl (fun acc c =>
          SInterval.add acc (Carrier.valInterval s
            (taylorQuadCellCarrier p n s c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2)))) accI) by
    simpa using this 0 SInterval.zero (by simp [SInterval.mem_zero_iff]) hb hfMid hfCell
  clear hpart hb hint hfMid hfCell
  induction cells with
  | nil => intro accR accI hacc _ _ _; simpa using hacc
  | cons c rest ih =>
      intro accR accI hacc hb_c hm_c hc_c
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      obtain ⟨hc1, hc12, hc2⟩ := hb_c c (by simp)
      have hsub : Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) ⊆
          Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi) :=
        Set.Icc_subset_Icc
          ((BinaryGrid.value_le_value_iff p lo c.1).2 hc1)
          ((BinaryGrid.value_le_value_iff p c.2 hi).2 hc2)
      have hcell := mem_valInterval_taylorQuadCellCarrier hc12
        (hm_c c (by simp)) (hc_c c (by simp)) (hcont.mono hsub)
      have hnext := ih
        (accR + ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f (x, y₀))
        (SInterval.add accI (Carrier.valInterval s
          (taylorQuadCellCarrier p n s c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2))))
        (SInterval.mem_add hacc hcell)
        (fun c' hc' => hb_c c' (by simp [hc']))
        (fun c' hc' => hm_c c' (by simp [hc']))
        (fun c' hc' => hc_c c' (by simp [hc']))
      simpa [add_assoc] using hnext

private theorem isAllNonsmooth_foldl_taylorQuadCellCarrier_acc {p n d : Nat} {ds : Shape}
    {fMid : Int → Int → Carrier (n :: d :: ds)}
    {fCell : Int → Int → Carrier ((n + 1) :: d :: ds)}
    (cells : List (Int × Int)) {acc : Carrier (d :: ds)}
    (hacc : isAllNonsmooth (d :: ds) acc = true) :
    isAllNonsmooth (d :: ds) (cells.foldl (fun a c =>
      Carrier.add (d :: ds) a
        (taylorQuadCellCarrier p n (d :: ds) c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2))) acc) = true := by
  induction cells generalizing acc with
  | nil => exact hacc
  | cons _ _ ih =>
      simp only [List.foldl_cons]
      exact ih (isAllNonsmooth_add_left hacc)

private theorem isAllNonsmooth_foldl_taylorQuadCellCarrier {p n d : Nat} {ds : Shape}
    {fMid : Int → Int → Carrier (n :: d :: ds)}
    {fCell : Int → Int → Carrier ((n + 1) :: d :: ds)}
    {cells : List (Int × Int)} {acc : Carrier (d :: ds)}
    (hbad : ∃ c ∈ cells,
      ((fCell c.1 c.2).get ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth = false ∧
      (jetAndSubJetsSmooth (fMid c.1 c.2) && jetAndSubJetsSmooth (fCell c.1 c.2)) = false) :
    isAllNonsmooth (d :: ds) (cells.foldl (fun a c =>
      Carrier.add (d :: ds) a
        (taylorQuadCellCarrier p n (d :: ds) c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2))) acc) = true := by
  induction cells generalizing acc with
  | nil =>
      rcases hbad with ⟨_, hc, _⟩
      simp at hc
  | cons c rest ih =>
      simp only [List.foldl_cons]
      rcases hbad with ⟨c', hc', hc0f, hjf⟩
      rcases List.mem_cons.mp hc' with rfl | hrest
      · have hcell_ns : isAllNonsmooth (d :: ds)
            (taylorQuadCellCarrier p n (d :: ds) c'.1 c'.2 (fMid c'.1 c'.2) (fCell c'.1 c'.2)) = true := by
          unfold taylorQuadCellCarrier
          dsimp only
          simp only [hjf, Bool.false_eq_true, ↓reduceIte, hc0f]
          exact isAllNonsmooth_nonsmooth (d :: ds) _
        have hacc' : isAllNonsmooth (d :: ds) (Carrier.add (d :: ds) acc
            (taylorQuadCellCarrier p n (d :: ds) c'.1 c'.2 (fMid c'.1 c'.2) (fCell c'.1 c'.2))) = true :=
          isAllNonsmooth_add_right hcell_ns
        exact isAllNonsmooth_foldl_taylorQuadCellCarrier_acc rest hacc'
      · exact ih ⟨c', hrest, hc0f, hjf⟩

/-- Cellwise soundness of `sumTaylorCellsCarrier` over any valid partition of `[lo, hi]`:
    for `s = []` requires only `ContinuousOn (fun x => f (x, ())) [lo, hi]`;
    for `s = d :: ds` uses `ParamTaylorSmoothOn` when smooth and falls back cleanly to
    `ParamSmoothOn` / `ContinuousOn` when not smooth. -/
theorem soundAt_sumTaylorCellsCarrier_cellwise {p n : Nat} {s : Shape} {lo hi : Int}
    {cells : List (Int × Int)} (hpart : isValidPartition lo hi cells = true)
    {y₀ : DomPoint s} {f : ℝ × DomPoint s → ℝ}
    {fMid : Int → Int → Carrier (n :: s)} {fCell : Int → Int → Carrier ((n + 1) :: s)}
    (hfMid : ∀ c ∈ cells,
      SoundAt p (n :: s) (fMid c.1 c.2) ((BinaryGrid.value p c.1 + BinaryGrid.value p c.2) / 2, y₀) f)
    (hfCell : ∀ c ∈ cells, ∀ x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2),
      SoundAt p ((n + 1) :: s) (fCell c.1 c.2) (x, y₀) f)
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)))
    (hsmooth : ∀ c ∈ cells, CellTaylorSmoothOn n s f
      (Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) y₀ (fMid c.1 c.2) (fCell c.1 c.2)) :
    SoundAt p s (sumTaylorCellsCarrier p n s fMid fCell cells) y₀
      (fun y => ∫ x in BinaryGrid.value p lo..BinaryGrid.value p hi, f (x, y)) := by
  have hb := mem_isValidPartition_bounds hpart
  cases s with
  | nil =>
      cases y₀
      have hint : ∀ c ∈ cells, IntervalIntegrable (fun x => f (x, ())) volume
          (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) := by
        intro c hc
        obtain ⟨hc1, hc12, hc2⟩ := hb c hc
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff p c.1 c.2).2 hc12)]
        exact hcont.mono (Set.Icc_subset_Icc
          ((BinaryGrid.value_le_value_iff p lo c.1).2 hc1)
          ((BinaryGrid.value_le_value_iff p c.2 hi).2 hc2))
      exact mem_sumTaylorCells hpart hfMid hfCell hint
  | cons d ds =>
      by_cases hbad : ∃ c ∈ cells,
          ((fCell c.1 c.2).get ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth = false ∧
          (jetAndSubJetsSmooth (fMid c.1 c.2) && jetAndSubJetsSmooth (fCell c.1 c.2)) = false
      · have hns : isAllNonsmooth (d :: ds)
            (sumTaylorCellsCarrier p n (d :: ds) fMid fCell cells) = true :=
          isAllNonsmooth_foldl_taylorQuadCellCarrier hbad
        have hmem := mem_valInterval_sumTaylorCellsCarrier hpart hfMid hfCell hcont
        exact soundAt_of_isAllNonsmooth hns hmem
      · have hnot : ∀ c ∈ cells,
            ¬(((fCell c.1 c.2).get ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth = false ∧
              (jetAndSubJetsSmooth (fMid c.1 c.2) && jetAndSubJetsSmooth (fCell c.1 c.2)) = false) :=
          fun c hc h => hbad ⟨c, hc, h⟩
        have hparam_cells : ∀ c ∈ cells,
            ParamSmoothOn (d :: ds) f
              (Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) y₀ := by
          intro c hc
          by_cases hj : (jetAndSubJetsSmooth (fMid c.1 c.2) &&
              jetAndSubJetsSmooth (fCell c.1 c.2)) = true
          · exact ((hsmooth c hc).2 hj).1
          · have hjf : (jetAndSubJetsSmooth (fMid c.1 c.2) &&
                jetAndSubJetsSmooth (fCell c.1 c.2)) = false := Bool.eq_false_iff.mpr hj
            have hsm0 : ((fCell c.1 c.2).get ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth = true := by
              cases h : ((fCell c.1 c.2).get ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth
              · exfalso; exact hnot c hc ⟨h, hjf⟩
              · rfl
            exact (hsmooth c hc).1 hsm0
        have hev_cont := eventually_continuousOn_of_cells_cons hpart hparam_cells
        have hev_eq : (fun y => (cells.map fun c =>
            ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f (x, y)).sum) =ᶠ[nhds y₀]
            (fun y => ∫ x in BinaryGrid.value p lo..BinaryGrid.value p hi, f (x, y)) := by
          filter_upwards [hev_cont] with y hy
          symm
          apply integral_eq_sum_partition hpart
          intro c hc
          obtain ⟨hc1, hc12, hc2⟩ := hb c hc
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff p c.1 c.2).2 hc12)]
          exact hy.mono (Set.Icc_subset_Icc
            ((BinaryGrid.value_le_value_iff p lo c.1).2 hc1)
            ((BinaryGrid.value_le_value_iff p c.2 hi).2 hc2))
        refine soundAt_congr hev_eq ?_
        suffices ∀ (accF : DomPoint (d :: ds) → ℝ) (accC : Carrier (d :: ds)),
            SoundAt p (d :: ds) accC y₀ accF →
            (∀ c ∈ cells, lo ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ hi) →
            (∀ c ∈ cells,
              SoundAt p (n :: d :: ds) (fMid c.1 c.2)
                ((BinaryGrid.value p c.1 + BinaryGrid.value p c.2) / 2, y₀) f) →
            (∀ c ∈ cells, ∀ x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2),
              SoundAt p ((n + 1) :: d :: ds) (fCell c.1 c.2) (x, y₀) f) →
            (∀ c ∈ cells,
              CellTaylorSmoothOn n (d :: ds) f
                (Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) y₀
                (fMid c.1 c.2) (fCell c.1 c.2)) →
            SoundAt p (d :: ds) (cells.foldl (fun acc c =>
                Carrier.add (d :: ds) acc
                  (taylorQuadCellCarrier p n (d :: ds) c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2))) accC)
              y₀
              (fun y => accF y + (cells.map fun c =>
                ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f (x, y)).sum) by
          simpa [sumTaylorCellsCarrier] using this (fun _ => 0) (Carrier.zero (d :: ds))
            (Carrier.soundAt_zero p (d :: ds) y₀) hb hfMid hfCell hsmooth
        clear hpart hb hbad hnot hparam_cells hev_cont hev_eq hfMid hfCell hsmooth
        induction cells with
        | nil => intro accF accC hacc _ _ _ _; simpa using hacc
        | cons c rest ih =>
            intro accF accC hacc hb_c hm_c hc_c hs_c
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            obtain ⟨hc1, hc12, hc2⟩ := hb_c c (by simp)
            have hsub : Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) ⊆
                Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi) :=
              Set.Icc_subset_Icc
                ((BinaryGrid.value_le_value_iff p lo c.1).2 hc1)
                ((BinaryGrid.value_le_value_iff p c.2 hi).2 hc2)
            have hcell := soundAt_taylorQuadCellCarrier hc12
              (hm_c c (by simp)) (hc_c c (by simp)) (hcont.mono hsub) (hs_c c (by simp))
            have hnext := ih
              (fun y => accF y + ∫ x in BinaryGrid.value p c.1..BinaryGrid.value p c.2, f (x, y))
              (Carrier.add (d :: ds) accC
                (taylorQuadCellCarrier p n (d :: ds) c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2)))
              (Carrier.soundAt_add hacc hcell)
              (fun c' hc' => hb_c c' (by simp [hc']))
              (fun c' hc' => hm_c c' (by simp [hc']))
              (fun c' hc' => hc_c c' (by simp [hc']))
              (fun c' hc' => hs_c c' (by simp [hc']))
            simpa [add_assoc] using hnext

/-- Uniform soundness of `sumTaylorCellsCarrier` over any valid partition of `[lo, hi]`,
    requiring only `ContinuousOn` when `s = []` and `ParamTaylorSmoothOn` when `s = d :: ds`. -/
theorem soundAt_sumTaylorCellsCarrier {p n : Nat} {s : Shape} {lo hi : Int}
    {cells : List (Int × Int)} (hpart : isValidPartition lo hi cells = true)
    {y₀ : DomPoint s} {f : ℝ × DomPoint s → ℝ}
    {fMid : Int → Int → Carrier (n :: s)} {fCell : Int → Int → Carrier ((n + 1) :: s)}
    (hfMid : ∀ c ∈ cells,
      SoundAt p (n :: s) (fMid c.1 c.2) ((BinaryGrid.value p c.1 + BinaryGrid.value p c.2) / 2, y₀) f)
    (hfCell : ∀ c ∈ cells, ∀ x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2),
      SoundAt p ((n + 1) :: s) (fCell c.1 c.2) (x, y₀) f)
    (hsmooth : ParamTaylorSmoothOn n s f
      (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)) y₀) :
    SoundAt p s (sumTaylorCellsCarrier p n s fMid fCell cells) y₀
      (fun y => ∫ x in BinaryGrid.value p lo..BinaryGrid.value p hi, f (x, y)) := by
  have hb := mem_isValidPartition_bounds hpart
  have hcont : ContinuousOn (fun x => f (x, y₀))
      (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)) := by
    cases s with
    | nil =>
        cases y₀
        exact hsmooth
    | cons d ds =>
        rcases y₀ with ⟨t₀, z₀⟩
        rcases hsmooth.1 with ⟨⟨U_t, U_z, _, ht₀, hUz, _, hcont_t⟩, _⟩
        have h0 := hcont_t 0 (Nat.zero_le d)
        simp only [iteratedDeriv_zero] at h0
        exact h0.comp
          (continuousOn_id.prodMk (continuousOn_const : ContinuousOn (fun _ : ℝ => (t₀, z₀)) _))
          (fun x hx => ⟨hx, ht₀, mem_of_mem_nhds hUz⟩)
  refine soundAt_sumTaylorCellsCarrier_cellwise hpart hfMid hfCell hcont (fun c hc => ?_)
  cases s with
  | nil => trivial
  | cons d ds =>
      obtain ⟨hc1, _, hc2⟩ := hb c hc
      have hsub : Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) ⊆
          Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi) :=
        Set.Icc_subset_Icc
          ((BinaryGrid.value_le_value_iff p lo c.1).2 hc1)
          ((BinaryGrid.value_le_value_iff p c.2 hi).2 hc2)
      have hsub_pt := hsmooth.mono hsub
      exact ⟨fun _ => hsub_pt.1, fun _ => hsub_pt⟩

/-- Soundness of `integral01TaylorCarrier` (for `s = []` requires only
    `ContinuousOn (fun x => f (x, ())) (Set.Icc 0 1)`; for `s = d :: ds` uses `ParamSmoothOn` +
    Schwarz symmetry via `ParamTaylorSmoothOn` when smooth, falling back cleanly when not smooth). -/
theorem soundAt_integral01TaylorCarrier {p n depth : Nat} {s : Shape}
    {y₀ : DomPoint s} {f : ℝ × DomPoint s → ℝ}
    {fMid : Int → Int → Carrier (n :: s)} {fCell : Int → Int → Carrier ((n + 1) :: s)}
    (hfMid : ∀ (a b : Int), 0 ≤ a → a ≤ b → b ≤ BinaryGrid.scale p →
      SoundAt p (n :: s) (fMid a b) ((BinaryGrid.value p a + BinaryGrid.value p b) / 2, y₀) f)
    (hfCell : ∀ (a b : Int), 0 ≤ a → a ≤ b → b ≤ BinaryGrid.scale p →
      ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
        SoundAt p ((n + 1) :: s) (fCell a b) (x, y₀) f)
    (hsmooth : ParamTaylorSmoothOn n s f (Set.Icc (0 : ℝ) 1) y₀) :
    SoundAt p s (integral01TaylorCarrier p n depth s fMid fCell) y₀
      (fun y => ∫ x in (0 : ℝ)..1, f (x, y)) := by
  have hpart := isValidPartition_uniformPartition depth (BinaryGrid.scale_pos p).le
  have hb := mem_uniformPartition_bounds depth (BinaryGrid.scale_pos p).le
  have h01 : BinaryGrid.value p 0 = 0 ∧ BinaryGrid.value p (BinaryGrid.scale p) = 1 :=
    ⟨BinaryGrid.value_zero p, BinaryGrid.value_scale p⟩
  have hs' : ParamTaylorSmoothOn n s f
      (Set.Icc (BinaryGrid.value p 0) (BinaryGrid.value p (BinaryGrid.scale p))) y₀ := by
    simpa [h01.1, h01.2] using hsmooth
  have hres := soundAt_sumTaylorCellsCarrier hpart
    (fun c hc => by
      obtain ⟨hc0, hc12, hc1⟩ := hb c hc
      exact hfMid c.1 c.2 hc0 hc12 hc1)
    (fun c hc => by
      obtain ⟨hc0, hc12, hc1⟩ := hb c hc
      exact hfCell c.1 c.2 hc0 hc12 hc1)
    hs'
  cases s with
  | nil => simpa [integral01TaylorCarrier, sumTaylorCellsCarrier, h01.1, h01.2] using hres
  | cons d ds => simpa [integral01TaylorCarrier, h01.1, h01.2] using hres

/-- Cellwise-guarded soundness of `integral01TaylorCarrier`: requires `ParamTaylorSmoothOn` only
    on cells where Taylor quadrature runs smoothly, `ParamSmoothOn` only on cells where the
    Riemann fallback is smooth, and `ContinuousOn` at `y₀` unconditionally. -/
theorem soundAt_integral01TaylorCarrier_cellwise {p n depth : Nat} {s : Shape}
    {y₀ : DomPoint s} {f : ℝ × DomPoint s → ℝ}
    {fMid : Int → Int → Carrier (n :: s)} {fCell : Int → Int → Carrier ((n + 1) :: s)}
    (hfMid : ∀ (a b : Int), 0 ≤ a → a ≤ b → b ≤ BinaryGrid.scale p →
      SoundAt p (n :: s) (fMid a b) ((BinaryGrid.value p a + BinaryGrid.value p b) / 2, y₀) f)
    (hfCell : ∀ (a b : Int), 0 ≤ a → a ≤ b → b ≤ BinaryGrid.scale p →
      ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
        SoundAt p ((n + 1) :: s) (fCell a b) (x, y₀) f)
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (0 : ℝ) 1))
    (hsmooth : ∀ c ∈ uniformPartition depth 0 (BinaryGrid.scale p),
      CellTaylorSmoothOn n s f
        (Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) y₀
        (fMid c.1 c.2) (fCell c.1 c.2)) :
    SoundAt p s (integral01TaylorCarrier p n depth s fMid fCell) y₀
      (fun y => ∫ x in (0 : ℝ)..1, f (x, y)) := by
  have hpart := isValidPartition_uniformPartition depth (BinaryGrid.scale_pos p).le
  have hb := mem_uniformPartition_bounds depth (BinaryGrid.scale_pos p).le
  have h01 : BinaryGrid.value p 0 = 0 ∧ BinaryGrid.value p (BinaryGrid.scale p) = 1 :=
    ⟨BinaryGrid.value_zero p, BinaryGrid.value_scale p⟩
  have hcont' : ContinuousOn (fun x => f (x, y₀))
      (Set.Icc (BinaryGrid.value p 0) (BinaryGrid.value p (BinaryGrid.scale p))) := by
    simpa [h01.1, h01.2] using hcont
  have hres := soundAt_sumTaylorCellsCarrier_cellwise hpart
    (fun c hc => by
      obtain ⟨hc0, hc12, hc1⟩ := hb c hc
      exact hfMid c.1 c.2 hc0 hc12 hc1)
    (fun c hc => by
      obtain ⟨hc0, hc12, hc1⟩ := hb c hc
      exact hfCell c.1 c.2 hc0 hc12 hc1)
    hcont'
    hsmooth
  cases s with
  | nil => simpa [integral01TaylorCarrier, sumTaylorCellsCarrier, h01.1, h01.2] using hres
  | cons d ds => simpa [integral01TaylorCarrier, h01.1, h01.2] using hres

end ParametricTaylorIntegral


end Smooth.Integral
