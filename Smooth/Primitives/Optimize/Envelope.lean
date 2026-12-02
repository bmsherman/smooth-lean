module

public import Smooth.Primitives.Optimize.BranchAndBound

@[expose] public section

/-!
# Envelope Theorem and `Carrier s` Lifting (`Smooth.Primitives.Optimize.Envelope`)

Parametric lifting of `max01` and `min01` through `Carrier s` via the envelope theorem.
-/

namespace Smooth.Optimize

open Smooth
open FloatLib.Numerics.Interval

/-! ### Envelope Theorem and `Carrier s` Lifting (`max01Carrier`, `min01Carrier`) -/

private theorem valInterval_neg (s : Shape) (a : Carrier s) :
    Carrier.valInterval s (Carrier.neg s a) = SInterval.neg (Carrier.valInterval s a) := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
      simp only [Carrier.valInterval, Carrier.neg, Jet.get_ofFn]
      exact ih _

/-- Parametric regularity and unique-maximizer predicate on `Set.Icc 0 1 ×ˢ U` around `t₀`
    supporting the Milgrom–Segal order-1 Envelope Theorem. -/
def EnvelopeSmoothOn (f f_t : ℝ × ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ U ∈ nhds t₀,
    ContinuousOn f (Set.Icc (0 : ℝ) 1 ×ˢ U) ∧
    ContinuousOn f_t (Set.Icc (0 : ℝ) 1 ×ˢ U) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ U, HasDerivAt (fun σ => f (x, σ)) (f_t (x, τ)) τ) ∧
    (∀ τ ∈ U, ∃! x, x ∈ Set.Icc (0 : ℝ) 1 ∧ IsMaxOn (fun x => f (x, τ)) (Set.Icc 0 1) x)

/-- Convenience constructor for `EnvelopeSmoothOn` when `f (·, τ)` is strictly concave on `[0, 1]`
    for all `τ` near `t₀`. -/
theorem envelopeSmoothOn_of_strictConcave {f f_t : ℝ × ℝ → ℝ} {t₀ : ℝ} {U : Set ℝ}
    (hU : U ∈ nhds t₀)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1 ×ˢ U))
    (hft : ContinuousOn f_t (Set.Icc (0 : ℝ) 1 ×ˢ U))
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ U, HasDerivAt (fun σ => f (x, σ)) (f_t (x, τ)) τ)
    (hconc : ∀ τ ∈ U, StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => f (x, τ))) :
    EnvelopeSmoothOn f f_t t₀ := by
  refine ⟨U, hU, hf, hft, hderiv, fun τ hτ => ?_⟩
  have hcont_τ : ContinuousOn (fun x => f (x, τ)) (Set.Icc (0 : ℝ) 1) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hτ⟩)
  obtain ⟨x0, hx0, hmax0⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩ hcont_τ
  refine ⟨x0, ⟨hx0, hmax0⟩, fun x1 ⟨hx1, hmax1⟩ => ?_⟩
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • x1 ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
  have hlt := (hconc τ hτ).2 hx0 hx1 (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : f (x0, τ) = f (x1, τ) := le_antisymm (hmax1 hx0) (hmax0 hx1)
  have hle : f ((1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • x1, τ) ≤ f (x0, τ) := hmax0 hmid_mem
  simp only [smul_eq_mul] at hlt hle
  linarith

/-- Convenience constructor for `EnvelopeSmoothOn` when `f (·, τ)` is strictly monotone
    (or strictly antitone) on `[0, 1]` near `t₀`, isolating the boundary maximizer `1` (or `0`). -/
theorem envelopeSmoothOn_of_boundary_mono {f f_t : ℝ × ℝ → ℝ} {t₀ : ℝ} {U : Set ℝ}
    (hU : U ∈ nhds t₀)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1 ×ˢ U))
    (hft : ContinuousOn f_t (Set.Icc (0 : ℝ) 1 ×ˢ U))
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ U, HasDerivAt (fun σ => f (x, σ)) (f_t (x, τ)) τ)
    (hmono : (∀ τ ∈ U, StrictMonoOn (fun x => f (x, τ)) (Set.Icc (0 : ℝ) 1)) ∨
             (∀ τ ∈ U, StrictAntiOn (fun x => f (x, τ)) (Set.Icc (0 : ℝ) 1))) :
    EnvelopeSmoothOn f f_t t₀ := by
  refine ⟨U, hU, hf, hft, hderiv, fun τ hτ => ?_⟩
  rcases hmono with hinc | hdec
  · refine ⟨1, ⟨⟨by norm_num, le_rfl⟩, fun x hx => (hinc τ hτ).monotoneOn hx ⟨by norm_num, le_rfl⟩ hx.2⟩,
      fun x ⟨hx, hmax⟩ => ?_⟩
    by_contra hne
    have hlt := hinc τ hτ hx ⟨by norm_num, le_rfl⟩ (lt_of_le_of_ne hx.2 hne)
    exact not_lt_of_ge (hmax ⟨by norm_num, le_rfl⟩) hlt
  · refine ⟨0, ⟨⟨le_rfl, by norm_num⟩, fun x hx => (hdec τ hτ).antitoneOn ⟨le_rfl, by norm_num⟩ hx hx.1⟩,
      fun x ⟨hx, hmax⟩ => ?_⟩
    by_contra hne
    have hlt := hdec τ hτ ⟨le_rfl, by norm_num⟩ hx (lt_of_le_of_ne hx.1 (Ne.symm hne))
    exact not_lt_of_ge (hmax ⟨le_rfl, le_rfl.trans (by norm_num)⟩) hlt

/-- Milgrom–Segal order-1 Envelope Theorem: under `EnvelopeSmoothOn f f_t t₀`,
    `V(τ) := sSup ((fun x => f (x, τ)) '' Set.Icc 0 1)` is `C¹` (`ContDiffAt ℝ 1 V t₀`)
    with `deriv V t₀ = f_t (x*(t₀), t₀)`. -/
theorem envelope_contDiffAt_one {f f_t : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (henv : EnvelopeSmoothOn f f_t t₀) :
    ContDiffAt ℝ 1 (fun τ => sSup ((fun x => f (x, τ)) '' Set.Icc (0 : ℝ) 1)) t₀ ∧
    ∃ xStar ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (fun x => f (x, t₀)) (Set.Icc 0 1) xStar ∧
      deriv (fun τ => sSup ((fun x => f (x, τ)) '' Set.Icc (0 : ℝ) 1)) t₀ = f_t (xStar, t₀) := by
  classical
  rcases henv with ⟨U, hU, hf, hft, hderiv, huniq⟩
  set V : ℝ → ℝ := fun τ => sSup ((fun x => f (x, τ)) '' Set.Icc (0 : ℝ) 1)
  let O := interior U
  have hO_open : IsOpen O := isOpen_interior
  have hO_sub : O ⊆ U := interior_subset
  have ht₀_O : t₀ ∈ O := mem_interior_iff_mem_nhds.mpr hU
  let xStar : ℝ → ℝ := fun τ =>
    if h : τ ∈ U then Classical.choose (huniq τ h).exists else 0
  have hxStar_spec : ∀ τ ∈ U,
      xStar τ ∈ Set.Icc (0 : ℝ) 1 ∧ IsMaxOn (fun x => f (x, τ)) (Set.Icc 0 1) (xStar τ) := by
    intro τ hτ
    simpa [xStar, hτ] using Classical.choose_spec (huniq τ hτ).exists
  have hxStar_uniq : ∀ τ ∈ U, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (fun y => f (y, τ)) (Set.Icc 0 1) x → x = xStar τ := by
    intro τ hτ x hx hmax
    exact (huniq τ hτ).unique ⟨hx, hmax⟩ (hxStar_spec τ hτ)
  have hV_eq : ∀ τ ∈ U, V τ = f (xStar τ, τ) := fun τ hτ => by
    have hcont_τ : ContinuousOn (fun x => f (x, τ)) (Set.Icc (0 : ℝ) 1) :=
      hf.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hτ⟩)
    exact sSup_eq_of_isMaxOn hcont_τ (hxStar_spec τ hτ).1 (hxStar_spec τ hτ).2
  have hxStar_cont : ContinuousOn xStar O := by
    intro τ₀ hτ₀
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt]
    have hτ₀U : τ₀ ∈ U := hO_sub hτ₀
    have hO_nhds : O ∈ nhds τ₀ := hO_open.mem_nhds hτ₀
    have hmem_Icc : ∀ᶠ τ in nhds τ₀, xStar τ ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hO_nhds] with τ hτ
      exact (hxStar_spec τ (hO_sub hτ)).1
    apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hmem_Icc
    intro c hc_Icc hc
    have hne_flt : (nhds τ₀ ⊓ Filter.comap xStar (nhds c)).NeBot := by
      rw [MapClusterPt, ClusterPt, ← Filter.push_pull', Filter.map_neBot_iff, inf_comm] at hc
      exact hc
    have h_tau : Filter.Tendsto (fun τ : ℝ => τ) (nhds τ₀ ⊓ Filter.comap xStar (nhds c)) (nhds τ₀) :=
      Filter.tendsto_inf_left Filter.tendsto_id
    have h_x : Filter.Tendsto xStar (nhds τ₀ ⊓ Filter.comap xStar (nhds c)) (nhds c) :=
      Filter.tendsto_inf_right Filter.tendsto_comap
    have h_pair : Filter.Tendsto (fun τ => (xStar τ, τ))
        (nhds τ₀ ⊓ Filter.comap xStar (nhds c)) (nhdsWithin (c, τ₀) (Set.Icc (0 : ℝ) 1 ×ˢ U)) := by
      rw [nhdsWithin, nhds_prod_eq]
      refine Filter.tendsto_inf.mpr ⟨h_x.prodMk h_tau, Filter.tendsto_principal.mpr ?_⟩
      filter_upwards [Filter.mem_inf_of_left hO_nhds] with τ hτ
      exact ⟨(hxStar_spec τ (hO_sub hτ)).1, hO_sub hτ⟩
    have hmax_c : IsMaxOn (fun x => f (x, τ₀)) (Set.Icc 0 1) c := by
      intro x hx
      have hle_ev : ∀ᶠ τ in nhds τ₀ ⊓ Filter.comap xStar (nhds c), f (x, τ) ≤ f (xStar τ, τ) := by
        filter_upwards [Filter.mem_inf_of_left hO_nhds] with τ hτ
        exact (hxStar_spec τ (hO_sub hτ)).2 hx
      have ht_x : Filter.Tendsto (fun τ => f (x, τ))
          (nhds τ₀ ⊓ Filter.comap xStar (nhds c)) (nhds (f (x, τ₀))) := by
        have hfc := (hf (x, τ₀) ⟨hx, hτ₀U⟩).tendsto
        refine hfc.comp (Filter.tendsto_inf.mpr ⟨?_, Filter.tendsto_principal.mpr ?_⟩)
        · rw [nhds_prod_eq]
          exact Filter.Tendsto.prodMk tendsto_const_nhds h_tau
        · filter_upwards [Filter.mem_inf_of_left hO_nhds] with τ hτ
          exact ⟨hx, hO_sub hτ⟩
      have ht_star : Filter.Tendsto (fun τ => f (xStar τ, τ))
          (nhds τ₀ ⊓ Filter.comap xStar (nhds c)) (nhds (f (c, τ₀))) :=
        (hf (c, τ₀) ⟨hc_Icc, hτ₀U⟩).tendsto.comp h_pair
      exact le_of_tendsto_of_tendsto ht_x ht_star hle_ev
    exact hxStar_uniq τ₀ hτ₀U c hc_Icc hmax_c
  have hV_deriv : ∀ τ₀ ∈ O, HasDerivAt V (f_t (xStar τ₀, τ₀)) τ₀ := by
    intro τ₀ hτ₀
    have hτ₀U : τ₀ ∈ U := hO_sub hτ₀
    have hx₀_Icc : xStar τ₀ ∈ Set.Icc (0 : ℝ) 1 := (hxStar_spec τ₀ hτ₀U).1
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hft_cont := (hft (xStar τ₀, τ₀) ⟨hx₀_Icc, hτ₀U⟩).tendsto
    rw [Metric.tendsto_nhdsWithin_nhds] at hft_cont
    obtain ⟨η, hη_pos, hη_ball⟩ := hft_cont (ε / 2) (half_pos hε)
    obtain ⟨rO, hrO_pos, hrO_sub⟩ := Metric.isOpen_iff.mp hO_open τ₀ hτ₀
    have hx_cont_at : ContinuousAt xStar τ₀ := (hxStar_cont τ₀ hτ₀).continuousAt (hO_open.mem_nhds hτ₀)
    obtain ⟨rX, hrX_pos, hrX_ball⟩ := Metric.continuousAt_iff.mp hx_cont_at η hη_pos
    refine ⟨min (min rO rX) η, lt_min (lt_min hrO_pos hrX_pos) hη_pos, fun t ht_ne ht_dist => ?_⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht_ne
    rw [Real.dist_eq, sub_zero] at ht_dist
    set τ := τ₀ + t
    have hτ_dist : dist τ τ₀ < min (min rO rX) η := by
      simpa [τ, Real.dist_eq] using ht_dist
    have hτ_O : τ ∈ O := hrO_sub (hτ_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hτ_U : τ ∈ U := hO_sub hτ_O
    have hxτ_dist : dist (xStar τ) (xStar τ₀) < η :=
      hrX_ball (hτ_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hsub_O : Set.uIcc τ₀ τ ⊆ O := fun σ hσ => by
      apply hrO_sub
      have hd : dist σ τ₀ ≤ dist τ τ₀ := by
        rw [Real.dist_eq, Real.dist_eq]
        rcases Set.mem_uIcc.mp hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          exact sub_le_sub_right h2 τ₀
        · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
          linarith
      exact hd.trans_lt (hτ_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hsub_U : Set.uIcc τ₀ τ ⊆ U := hsub_O.trans hO_sub
    have hft_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, dist x (xStar τ₀) < η →
        ∀ σ ∈ Set.uIcc τ₀ τ, |f_t (x, σ) - f_t (xStar τ₀, τ₀)| < ε / 2 := by
      intro x hx hxd σ hσ
      have hσ_dist : dist σ τ₀ < η := by
        have hd : dist σ τ₀ ≤ dist τ τ₀ := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases Set.mem_uIcc.mp hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
            exact sub_le_sub_right h2 τ₀
          · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
            linarith
        exact hd.trans_lt (hτ_dist.trans_le (min_le_right _ _))
      have hpdist : dist (x, σ) (xStar τ₀, τ₀) < η := max_lt hxd hσ_dist
      simpa [Real.dist_eq] using hη_ball ⟨hx, hsub_U hσ⟩ hpdist
    have hmvt : ∀ x ∈ Set.Icc (0 : ℝ) 1, dist x (xStar τ₀) < η →
        |(f (x, τ) - f (x, τ₀)) - f_t (xStar τ₀, τ₀) * t| ≤ (ε / 2) * |t| := by
      intro x hx hxd
      rcases lt_trichotomy τ₀ τ with hlt | heq | hgt
      · have hcd : ContinuousOn (fun σ => f (x, σ)) (Set.Icc τ₀ τ) := fun σ hσ =>
          (hderiv x hx σ (hsub_U (Set.Icc_subset_uIcc hσ))).continuousAt.continuousWithinAt
        have hhd : ∀ σ ∈ Set.Ioo τ₀ τ, HasDerivAt (fun σ => f (x, σ)) (f_t (x, σ)) σ := fun σ hσ =>
          hderiv x hx σ (hsub_U (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hσ)))
        obtain ⟨σ, hσ_oo, hslope⟩ := exists_hasDerivAt_eq_slope (fun σ => f (x, σ))
          (fun σ => f_t (x, σ)) hlt hcd hhd
        have ht_pos : 0 < t := by linarith
        have hdiff_eq : f (x, τ) - f (x, τ₀) = f_t (x, σ) * t := by
          rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
          have hsub_t : τ - τ₀ = t := by simp [τ]
          linarith
        rw [hdiff_eq, ← sub_mul, abs_mul, abs_of_pos ht_pos]
        have hσ_u : σ ∈ Set.uIcc τ₀ τ := Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hσ_oo)
        exact mul_le_mul_of_nonneg_right (hft_bound x hx hxd σ hσ_u).le ht_pos.le
      · exfalso; apply ht_ne; linarith
      · have hcd : ContinuousOn (fun σ => f (x, σ)) (Set.Icc τ τ₀) := fun σ hσ =>
          (hderiv x hx σ (hsub_U (Set.Icc_subset_uIcc' hσ))).continuousAt.continuousWithinAt
        have hhd : ∀ σ ∈ Set.Ioo τ τ₀, HasDerivAt (fun σ => f (x, σ)) (f_t (x, σ)) σ := fun σ hσ =>
          hderiv x hx σ (hsub_U (Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hσ)))
        obtain ⟨σ, hσ_oo, hslope⟩ := exists_hasDerivAt_eq_slope (fun σ => f (x, σ))
          (fun σ => f_t (x, σ)) hgt hcd hhd
        have hdiff_eq : f (x, τ) - f (x, τ₀) = f_t (x, σ) * t := by
          rw [eq_div_iff (ne_of_gt (sub_pos.mpr hgt))] at hslope
          have hsub_t : τ₀ - τ = -t := by simp [τ]
          linarith
        rw [hdiff_eq, ← sub_mul, abs_mul]
        have hσ_u : σ ∈ Set.uIcc τ₀ τ := Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hσ_oo)
        exact mul_le_mul_of_nonneg_right (hft_bound x hx hxd σ hσ_u).le (abs_nonneg t)
    have hb0 := hmvt (xStar τ₀) hx₀_Icc (by simpa using hη_pos)
    have hb1 := hmvt (xStar τ) (hxStar_spec τ hτ_U).1 hxτ_dist
    have hV_lo : f (xStar τ₀, τ) - f (xStar τ₀, τ₀) ≤ V τ - V τ₀ := by
      rw [hV_eq τ hτ_U, hV_eq τ₀ hτ₀U]
      exact sub_le_sub_right ((hxStar_spec τ hτ_U).2 hx₀_Icc) _
    have hV_hi : V τ - V τ₀ ≤ f (xStar τ, τ) - f (xStar τ, τ₀) := by
      rw [hV_eq τ hτ_U, hV_eq τ₀ hτ₀U]
      exact sub_le_sub_left ((hxStar_spec τ₀ hτ₀U).2 (hxStar_spec τ hτ_U).1) _
    have hdiff_abs : |(V (τ₀ + t) - V τ₀) - f_t (xStar τ₀, τ₀) * t| ≤ (ε / 2) * |t| := by
      rw [abs_le] at hb0 hb1 ⊢
      refine ⟨?_, ?_⟩
      · change -((ε / 2) * |t|) ≤ (V τ - V τ₀) - f_t (xStar τ₀, τ₀) * t
        linarith [hb0.1, hV_lo]
      · change (V τ - V τ₀) - f_t (xStar τ₀, τ₀) * t ≤ (ε / 2) * |t|
        linarith [hb1.2, hV_hi]
    have hsl : |t⁻¹ * (V (τ₀ + t) - V τ₀) - f_t (xStar τ₀, τ₀)| =
        |(V (τ₀ + t) - V τ₀) - f_t (xStar τ₀, τ₀) * t| / |t| := by
      have h_eq : t⁻¹ * (V (τ₀ + t) - V τ₀) - f_t (xStar τ₀, τ₀) =
          ((V (τ₀ + t) - V τ₀) - f_t (xStar τ₀, τ₀) * t) / t := by
        field_simp [ht_ne]
      rw [h_eq, abs_div]
    rw [smul_eq_mul, Real.dist_eq, hsl]
    have hle_half : |(V (τ₀ + t) - V τ₀) - f_t (xStar τ₀, τ₀) * t| / |t| ≤ ε / 2 := by
      rw [div_le_iff₀ (abs_pos.mpr ht_ne)]
      exact hdiff_abs
    exact hle_half.trans_lt (half_lt_self hε)
  have hderiv_O : ∀ τ ∈ O, deriv V τ = f_t (xStar τ, τ) := fun τ hτ =>
    (hV_deriv τ hτ).deriv
  have hcont_deriv : ContinuousOn (deriv V) O := by
    have hcomp : ContinuousOn (fun τ => f_t (xStar τ, τ)) O := by
      refine hft.comp (hxStar_cont.prodMk continuousOn_id) (fun τ hτ => ?_)
      exact ⟨(hxStar_spec τ (hO_sub hτ)).1, hO_sub hτ⟩
    exact hcomp.congr (fun τ hτ => hderiv_O τ hτ)
  have hdiff_O : DifferentiableOn ℝ V O := fun τ hτ =>
    (hV_deriv τ hτ).differentiableAt.differentiableWithinAt
  have hcd_O : ContDiffOn ℝ 1 V O := by
    rw [contDiffOn_one_iff_derivWithin hO_open.uniqueDiffOn]
    exact ⟨hdiff_O, hcont_deriv.congr (fun τ hτ => derivWithin_of_isOpen hO_open hτ)⟩
  exact ⟨hcd_O.contDiffAt (hO_open.mem_nhds ht₀_O), xStar t₀,
    (hxStar_spec t₀ (hO_sub ht₀_O)).1, (hxStar_spec t₀ (hO_sub ht₀_O)).2,
    hderiv_O t₀ ht₀_O⟩

/-- Check whether `I` isolates a single boundary point or narrow candidate region on `[0, 1]`. -/
def isIsolatedHull (p : Nat) (I : SInterval) : Bool :=
  match I with
  | ⟨.finite a, .finite b⟩ =>
      a == b || (a ≤ b && 2 * (b - a) < BinaryGrid.scale p &&
        b - a ≤ Max.max (2 : Int) (BinaryGrid.scale p >>> 3))
  | _ => false

/-- Lift parametric optimization `max_{x ∈ [0, 1]} f(x, y)` to `Carrier s`:
    - `s = []`: scalar `max01`.
    - `s = [1]`: when a unique interior/boundary maximizer cell is isolated and `(f argHull).smooth`,
      lifts with `smooth := true` and order-1 envelope derivative; otherwise falls back to
      `smooth := false` via `Carrier.nonsmooth`.
    - Any other `s`: tight value enclosure via `Carrier.nonsmooth s` (`smooth := false`). -/
def max01Carrier (p maxSteps : Nat) : (s : Shape) →
    (SInterval → Carrier s) → (SInterval → Carrier [1]) → Carrier s
  | [], f, f1 => max01 p maxSteps (fun I => Carrier.valInterval [] (f I)) f1
  | [1], f, f1 =>
      let v0 := max01 p maxSteps (fun I => Carrier.valInterval [1] (f I)) f1
      let argHull := argmax01 p maxSteps (fun I => Carrier.valInterval [1] (f I)) f1
      let jCand := f argHull
      if isIsolatedHull p argHull && jCand.smooth then
        let val0 := v0.join (jCand.get ⟨0, Nat.zero_lt_succ 1⟩)
        Jet.ofFn true fun k => if k.1 = 0 then val0 else jCand.get k
      else
        Carrier.nonsmooth [1] v0
  | 0 :: ds, f, f1 =>
      Carrier.nonsmooth (0 :: ds) (max01 p maxSteps (fun I => Carrier.valInterval (0 :: ds) (f I)) f1)
  | (d + 2) :: ds, f, f1 =>
      Carrier.nonsmooth ((d + 2) :: ds) (max01 p maxSteps (fun I => Carrier.valInterval ((d + 2) :: ds) (f I)) f1)
  | 1 :: d' :: ds', f, f1 =>
      Carrier.nonsmooth (1 :: d' :: ds') (max01 p maxSteps (fun I => Carrier.valInterval (1 :: d' :: ds') (f I)) f1)

/-- Value enclosure of `max01Carrier` is unconditionally sound for any `s : Shape` and any
    continuous `x ↦ f (x, y₀)` on `[0, 1]`. -/
theorem mem_valInterval_max01Carrier {p maxSteps : Nat} {s : Shape}
    {f : ℝ × DomPoint s → ℝ} {fI : SInterval → Carrier s} {f1 : SInterval → Carrier [1]}
    {y₀ : DomPoint s}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p s (fI I) y₀ (fun y => f (x, y)))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f (t, y₀)))
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (0 : ℝ) 1)) :
    SInterval.mem p (sSup ((fun x => f (x, y₀)) '' Set.Icc (0 : ℝ) 1))
      (Carrier.valInterval s (max01Carrier p maxSteps s fI f1)) := by
  have hv0 : SInterval.mem p (sSup ((fun x => f (x, y₀)) '' Set.Icc (0 : ℝ) 1))
      (max01 p maxSteps (fun I => Carrier.valInterval s (fI I)) f1) :=
    mem_max01 (f := fun x => f (x, y₀))
      (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
  cases s with
  | nil => exact hv0
  | cons d ds =>
      cases d with
      | zero =>
          simp only [max01Carrier, Carrier.valInterval_nonsmooth]
          exact hv0
      | succ d' =>
          cases d' with
          | zero =>
              cases ds with
              | nil =>
                  unfold max01Carrier
                  dsimp only
                  by_cases hiso : (isIsolatedHull p (argmax01 p maxSteps
                      (fun I => Carrier.valInterval [1] (fI I)) f1) &&
                      (fI (argmax01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1)).smooth) = true
                  · simp only [hiso, ↓reduceIte]
                    have harg : ∀ x ∈ Set.Icc (0 : ℝ) 1,
                        f (x, y₀) = sSup ((fun z => f (z, y₀)) '' Set.Icc (0 : ℝ) 1) →
                        SInterval.mem p x
                          (argmax01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1) :=
                      mem_argmax01 (f := fun x => f (x, y₀))
                        (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
                    obtain ⟨xMax, hxMax, hIsMax⟩ :=
                      isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩ hcont
                    have hsup_eq : sSup ((fun z => f (z, y₀)) '' Set.Icc (0 : ℝ) 1) = f (xMax, y₀) :=
                      sSup_eq_of_isMaxOn hcont hxMax hIsMax
                    have hx_arg := harg xMax hxMax hsup_eq.symm
                    have hcand : SInterval.mem p (f (xMax, y₀))
                        ((fI (argmax01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1)).get
                          ⟨0, Nat.zero_lt_succ 1⟩) :=
                      (hfI _ xMax hx_arg).1
                    simp only [Carrier.valInterval, Jet.get_ofFn, ↓reduceIte]
                    rw [hsup_eq] at hv0 ⊢
                    exact SInterval.mem_join hv0 hcand
                  · simp only [hiso, Bool.false_eq_true, ↓reduceIte]
                    rw [Carrier.valInterval_nonsmooth]
                    exact hv0
              | cons d'' ds'' =>
                  simp only [max01Carrier, Carrier.valInterval_nonsmooth]
                  exact hv0
          | succ n =>
              simp only [max01Carrier, Carrier.valInterval_nonsmooth]
              exact hv0

/-- Unconditional soundness of `max01Carrier` whenever it takes the `smooth = false` fallback
    (or `s = []`). -/
theorem soundAt_max01Carrier_nonsmooth {p maxSteps : Nat} {s : Shape}
    {f : ℝ × DomPoint s → ℝ} {fI : SInterval → Carrier s} {f1 : SInterval → Carrier [1]}
    {y₀ : DomPoint s}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p s (fI I) y₀ (fun y => f (x, y)))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f (t, y₀)))
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (0 : ℝ) 1))
    (hnsm : s ≠ [] → Carrier.isSmooth s (max01Carrier p maxSteps s fI f1) = false) :
    SoundAt p s (max01Carrier p maxSteps s fI f1) y₀
      (fun y => sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) := by
  have hv := mem_valInterval_max01Carrier (maxSteps := maxSteps) hfI hf1 hcont
  cases s with
  | nil => exact hv
  | cons d ds =>
      have hsm : (max01Carrier p maxSteps (d :: ds) fI f1).smooth = false :=
        hnsm (by simp)
      rcases y₀ with ⟨t₀, y'⟩
      refine ⟨?_, fun h => by simp [hsm] at h⟩
      have hv0 : SInterval.mem p (sSup ((fun x => f (x, (t₀, y'))) '' Set.Icc (0 : ℝ) 1))
          (max01 p maxSteps (fun I => Carrier.valInterval (d :: ds) (fI I)) f1) :=
        mem_max01 (f := fun x => f (x, (t₀, y')))
          (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
      cases d with
      | zero =>
          simp only [max01Carrier, Carrier.nonsmooth, Jet.get_ofFn]
          exact Carrier.soundAt_nonsmooth (f := fun y =>
            sSup ((fun x => f (x, (t₀, y))) '' Set.Icc (0 : ℝ) 1)) hv0
      | succ d' =>
          cases d' with
          | zero =>
              cases ds with
              | nil =>
                  cases y'
                  cases hmax : max01Carrier p maxSteps [1] fI f1 with
                  | mk coeffs sz sm =>
                      rw [hmax] at hv
                      simp only [Carrier.valInterval] at hv
                      simpa [SoundAt] using hv
              | cons d'' ds'' =>
                  simp only [max01Carrier]
                  exact (Carrier.soundAt_nonsmooth (f := fun y =>
                    sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) hv0).1
          | succ n =>
              simp only [max01Carrier]
              exact (Carrier.soundAt_nonsmooth (f := fun y =>
                sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) hv0).1

/-- Full `SoundAt` soundness theorem for `max01Carrier` on `s = [1]` (with `EnvelopeSmoothOn`
    certifying the order-1 envelope derivative when `smooth = true`, and unconditional fallback
    when `smooth = false`), as well as unconditional value soundness for any other `s : Shape`. -/
theorem soundAt_max01Carrier {p maxSteps : Nat} {s : Shape}
    {f : ℝ × DomPoint s → ℝ} {fI : SInterval → Carrier s} {f1 : SInterval → Carrier [1]}
    {y₀ : DomPoint s}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p s (fI I) y₀ (fun y => f (x, y)))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f (t, y₀)))
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (0 : ℝ) 1))
    (henv : match s, y₀ with
      | [1], (t₀, ()) =>
          (max01Carrier p maxSteps [1] fI f1).smooth = true →
          ∃ f_t : ℝ × ℝ → ℝ,
            EnvelopeSmoothOn (fun (x, t) => f (x, (t, ()))) f_t t₀
      | _, _ => True) :
    SoundAt p s (max01Carrier p maxSteps s fI f1) y₀
      (fun y => sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) := by
  have hv := mem_valInterval_max01Carrier (maxSteps := maxSteps) hfI hf1 hcont
  cases s with
  | nil => exact hv
  | cons d ds =>
      cases d with
      | zero =>
          rcases y₀ with ⟨t₀, y'⟩
          have hv0 : SInterval.mem p (sSup ((fun x => f (x, (t₀, y'))) '' Set.Icc (0 : ℝ) 1))
              (max01 p maxSteps (fun I => Carrier.valInterval (0 :: ds) (fI I)) f1) :=
            mem_max01 (f := fun x => f (x, (t₀, y')))
              (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
          simp only [max01Carrier]
          exact Carrier.soundAt_nonsmooth (f := fun y =>
            sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) hv0
      | succ d' =>
          cases d' with
          | zero =>
              cases ds with
              | nil =>
                  rcases y₀ with ⟨t₀, u⟩
                  cases u
                  unfold max01Carrier
                  dsimp only
                  by_cases hcond : (isIsolatedHull p (argmax01 p maxSteps
                      (fun I => Carrier.valInterval [1] (fI I)) f1) &&
                      (fI (argmax01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1)).smooth) = true
                  · simp only [hcond, ↓reduceIte]
                    rcases Bool.and_eq_true_iff.1 hcond with ⟨_, hcand_sm⟩
                    have hsm_res : (max01Carrier p maxSteps [1] fI f1).smooth = true := by
                      simp [max01Carrier, hcond]
                    obtain ⟨f_t, henv'⟩ := henv hsm_res
                    obtain ⟨hcd_V, xStar, hxStar_Icc, hxStar_max, hderiv_V⟩ :=
                      envelope_contDiffAt_one henv'
                    set argHull := argmax01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1
                    have hxStar_arg : SInterval.mem p xStar argHull := by
                      apply mem_argmax01_isMaxOn (f := fun x => f (x, (t₀, ())))
                        (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont xStar hxStar_Icc
                      exact hxStar_max
                    have hcand_sound := hfI argHull xStar hxStar_arg
                    have hv0 : SInterval.mem p (sSup ((fun x => f (x, (t₀, ()))) '' Set.Icc (0 : ℝ) 1))
                        (max01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1) :=
                      mem_max01 (f := fun x => f (x, (t₀, ())))
                        (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
                    have hV0_mem : SInterval.mem p (sSup ((fun x => f (x, (t₀, ()))) '' Set.Icc (0 : ℝ) 1))
                        ((max01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1).join
                          ((fI argHull).get ⟨0, Nat.zero_lt_succ 1⟩)) := by
                      have hsup_eq : sSup ((fun x => f (x, (t₀, ()))) '' Set.Icc (0 : ℝ) 1) =
                          f (xStar, (t₀, ())) :=
                        sSup_eq_of_isMaxOn hcont hxStar_Icc hxStar_max
                      have h0' : SInterval.mem p (f (xStar, (t₀, ())))
                          ((fI argHull).get ⟨0, Nat.zero_lt_succ 1⟩) := hcand_sound.1
                      rw [← hsup_eq] at h0'
                      exact SInterval.mem_join hv0 h0'
                    refine ⟨by simpa [SoundAt] using hV0_mem, fun _ => ?_⟩
                    have hcont_V : ContinuousAt (fun q : ℝ × DomPoint [] =>
                        sSup ((fun x => f (x, q)) '' Set.Icc (0 : ℝ) 1)) (t₀, ()) := by
                      have hcd_prod : ContinuousAt (fun τ =>
                          sSup ((fun x => f (x, (τ, ()))) '' Set.Icc (0 : ℝ) 1)) t₀ := by
                        simpa only using hcd_V.continuousAt
                      have hcomp_eq : (fun q : ℝ × DomPoint [] =>
                          sSup ((fun x => f (x, q)) '' Set.Icc (0 : ℝ) 1)) =
                          (fun τ => sSup ((fun x => f (x, (τ, ()))) '' Set.Icc (0 : ℝ) 1)) ∘ Prod.fst := by
                        funext ⟨τ, u⟩
                        cases u
                        rfl
                      rw [hcomp_eq]
                      exact hcd_prod.comp continuousAt_fst
                    refine ⟨hcont_V, Filter.Eventually.of_forall fun _ => hcd_V, fun k => ?_⟩
                    rcases k with ⟨k, hk⟩
                    cases k with
                    | zero =>
                        simpa [SoundAt, Jet.get_ofFn, taylorCoeff_zero] using hV0_mem
                    | succ k' =>
                        have hk0 : k' = 0 := by omega
                        subst hk0
                        simp only [Jet.get_ofFn, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                          ↓reduceIte, SoundAt]
                        change SInterval.mem p (taylorCoeff 1
                          (fun τ => sSup ((fun x => f (x, (τ, ()))) '' Set.Icc (0 : ℝ) 1)) t₀)
                          ((fI argHull).get ⟨1, by omega⟩)
                        rw [taylorCoeff_one]
                        dsimp only at hderiv_V
                        rcases henv' with ⟨U, hU, _, _, hderiv_f, _⟩
                        dsimp only at hderiv_f
                        have hft_eq : deriv (fun τ => f (xStar, (τ, ()))) t₀ = f_t (xStar, t₀) :=
                          (hderiv_f xStar hxStar_Icc t₀ (mem_of_mem_nhds hU)).deriv
                        have hd_mem : SInterval.mem p (deriv (fun τ => f (xStar, (τ, ()))) t₀)
                            ((fI argHull).get ⟨1, by omega⟩) := by
                          simpa [taylorCoeff_one, SoundAt] using (hcand_sound.2 hcand_sm).2.2 ⟨1, by omega⟩
                        rw [hderiv_V, ← hft_eq]
                        exact hd_mem
                  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                    have hv0 : SInterval.mem p (sSup ((fun x => f (x, (t₀, ()))) '' Set.Icc (0 : ℝ) 1))
                        (max01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1) :=
                      mem_max01 (f := fun x => f (x, (t₀, ())))
                        (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
                    exact Carrier.soundAt_nonsmooth (f := fun y =>
                      sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) hv0
              | cons d'' ds'' =>
                  rcases y₀ with ⟨t₀, y'⟩
                  have hv0 : SInterval.mem p (sSup ((fun x => f (x, (t₀, y'))) '' Set.Icc (0 : ℝ) 1))
                      (max01 p maxSteps (fun I => Carrier.valInterval (1 :: d'' :: ds'') (fI I)) f1) :=
                    mem_max01 (f := fun x => f (x, (t₀, y')))
                      (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
                  simp only [max01Carrier]
                  exact Carrier.soundAt_nonsmooth (f := fun y =>
                    sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) hv0
          | succ n =>
              rcases y₀ with ⟨t₀, y'⟩
              have hv0 : SInterval.mem p (sSup ((fun x => f (x, (t₀, y'))) '' Set.Icc (0 : ℝ) 1))
                  (max01 p maxSteps (fun I => Carrier.valInterval ((n + 2) :: ds) (fI I)) f1) :=
                mem_max01 (f := fun x => f (x, (t₀, y')))
                  (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
              simp only [max01Carrier]
              exact Carrier.soundAt_nonsmooth (f := fun y =>
                sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) hv0

/-- Parametric minimum lifted to `Carrier s` via exact negation duality. -/
def min01Carrier (p maxSteps : Nat) (s : Shape)
    (f : SInterval → Carrier s) (f1 : SInterval → Carrier [1]) : Carrier s :=
  Carrier.neg s (max01Carrier p maxSteps s (fun I => Carrier.neg s (f I))
    (fun I => Carrier.neg [1] (f1 I)))

/-- Value enclosure of `min01Carrier` is unconditionally sound for any `s : Shape` and
    any continuous `x ↦ f (x, y₀)` on `[0, 1]`. -/
theorem mem_valInterval_min01Carrier {p maxSteps : Nat} {s : Shape}
    {f : ℝ × DomPoint s → ℝ} {fI : SInterval → Carrier s} {f1 : SInterval → Carrier [1]}
    {y₀ : DomPoint s}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p s (fI I) y₀ (fun y => f (x, y)))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f (t, y₀)))
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (0 : ℝ) 1)) :
    SInterval.mem p (sInf ((fun x => f (x, y₀)) '' Set.Icc (0 : ℝ) 1))
      (Carrier.valInterval s (min01Carrier p maxSteps s fI f1)) := by
  have hm := mem_valInterval_max01Carrier (p := p) (maxSteps := maxSteps) (s := s)
    (f := fun q => -f q) (fI := fun I => Carrier.neg s (fI I))
    (f1 := fun I => Carrier.neg [1] (f1 I)) (y₀ := y₀)
    (fun I x hx => Carrier.soundAt_neg (hfI I x hx))
    (fun I t₀ ht₀ => Carrier.soundAt_neg (hf1 I t₀ ht₀))
    hcont.neg
  rw [sInf_eq_neg_sSup_neg hcont, min01Carrier, valInterval_neg]
  exact SInterval.mem_neg hm


end Smooth.Optimize
