module

public import Smooth.Tactic.SmoothDecide
public import Smooth.Lang.Stdlib
public import Smooth.Cert.Basic
public import Smooth.Cert.Generate
public import Smooth.Cert.Probability
public import Smooth.Lang.Typed
public import Smooth.Lang.Optimize
public import Smooth.Probability.OpenSets

@[expose] public section

/-!
# End-to-End Showcase of Verified Real Analysis (`Smooth.Examples.Showcase`)

All theorems in this file verify concrete Mathlib `ℝ` statements across 6 tiers using
kernel-checked interval/Taylor-jet reflection (`smooth_decide`) and dynamic certificate
synthesis with zero `sorry`s, zero `native_decide`, and zero custom axioms (`Lean.collectAxioms`
verified at the bottom of the file).
-/

namespace Smooth.Examples

open Smooth
open Smooth.Lang
open Smooth.Cert
open FloatLib.Numerics.Interval
open MeasureTheory

/-! ### Tier 1: Warmups -/

theorem sqrt_two_bounds :
    Real.sqrt 2 ∈ Set.Icc (1414213 / 1000000 : ℝ) (1414214 / 1000000) := by
  smooth_decide

theorem exp_pi_gt_pi_exp :
    Real.pi ^ Real.exp 1 < Real.exp Real.pi := by
  smooth_decide

theorem sin_exp_cos_log :
    Real.sin (Real.exp 1) + Real.cos (Real.log 2) ∈ Set.Icc (1179 / 1000 : ℝ) (1181 / 1000) := by
  smooth_decide

/-! ### Tier 2: Compact Quantifiers & `KShape` -/

theorem cos_quad_pos_on_unit :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.cos (4 * x) + 2 * x ^ 2 + 1 / 20 := by
  smooth_decide

theorem cos_quad_dips_neg :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, Real.cos (4 * x) + 2 * x ^ 2 < 0 := by
  smooth_decide

theorem unit_square_pos :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 < Real.exp (x - y) + Real.cos (x + y) := by
  smooth_decide

/-! ### Tier 3: Higher-Order Differentiation -/

theorem deriv_sin_exp_at_one :
    deriv (fun x => Real.sin (Real.exp x)) 1 ∈ Set.Icc (-248 / 100 : ℝ) (-247 / 100) := by
  smooth_decide

theorem third_deriv_sin_exp_zero :
    iteratedDeriv 3 (fun x => Real.sin (Real.exp x)) 0 ∈
      Set.Icc (-2525 / 1000 : ℝ) (-2524 / 1000) := by
  smooth_decide

theorem fifth_deriv_atan_exp_zero :
    iteratedDeriv 5 (fun x => Real.arctan (Real.exp x)) 0 ∈
      Set.Icc (2499 / 1000 : ℝ) (2501 / 1000) := by
  smooth_decide

/-! ### Tier 4: Quadrature & Differentiation Under the Integral Sign -/

theorem gaussian_unit_integral :
    (∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2))) ∈ Set.Icc (7468 / 10000 : ℝ) (7469 / 10000) := by
  smooth_decide

theorem fresnel_sin_integral :
    (∫ x in (0 : ℝ)..1, Real.sin (x ^ 2)) ∈ Set.Icc (310 / 1000 : ℝ) (311 / 1000) := by
  smooth_decide

theorem second_deriv_parametric_integral :
    iteratedDeriv 2 (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1 ∈
      Set.Icc (718 / 1000 : ℝ) (719 / 1000) := by
  smooth_decide

/-! ### Tier 5: Optimization, Root-Finding & Implicit Differentiation -/

theorem max_sin_sub_sq :
    sSup ((fun x => Real.sin (2 * x) - x ^ 2) '' Set.Icc (0 : ℝ) 1) ∈
      Set.Icc (592 / 1000 : ℝ) (593 / 1000) := by
  smooth_decide

theorem dottie_number :
    ∃! r ∈ Set.Icc (73908 / 100000 : ℝ) (73909 / 100000), Real.cos r = r := by
  smooth_decide

theorem first_root_cos5 :
    sInf { x ∈ Set.Icc (0 : ℝ) 1 | Real.cos (5 * x) ≤ 0 } ∈
      Set.Icc (314 / 1000 : ℝ) (315 / 1000) := by
  smooth_decide

/-- Implicit Function Theorem derivative for ANY local implicit root `r` satisfying
    `r(t) + Real.exp (r(t)) = t` near `t = 2` and `ContinuousAt r 2`. -/
theorem lambert_ift_deriv (r : ℝ → ℝ)
    (heq : (fun t => r t + Real.exp (r t) - t) =ᶠ[nhds 2] (fun _ => 0))
    (hr_cont : ContinuousAt r 2) :
    deriv r 2 ∈ Set.Icc (390 / 1000 : ℝ) (392 / 1000) := by
  let g : ℝ → ℝ := fun x => x + Real.exp x - 2
  let gI : SInterval → SInterval := fun I =>
    SInterval.sub (SInterval.add I (SInterval.exp 18 14 I)) (SInterval.ofInt 18 2)
  let dgI : SInterval → SInterval := fun I =>
    SInterval.add (SInterval.ofInt 18 1) (SInterval.exp 18 14 I)
  let rootCert : Root01Cert := ⟨18, (116090, 116093), []⟩
  have hchkRoot : checkCutRootCert rootCert gI dgI = true := by decide +kernel
  obtain ⟨r₀, ⟨hr₀_mem, hr₀_eq⟩, _⟩ := checkCutRootCert_sound
    (cert := rootCert) (f := g) (fI := gI) (dfI := dgI)
    (fun I x hx => SInterval.mem_sub (SInterval.mem_add hx (SInterval.mem_exp hx))
      (by simpa using SInterval.mem_ofInt 18 2))
    (fun I x hx => by
      have hd : deriv g x = 1 + Real.exp x := by
        simp [g]
      rw [hd]
      exact SInterval.mem_add (by simpa using SInterval.mem_ofInt 18 1) (SInterval.mem_exp hx))
    (by fun_prop) (by fun_prop) hchkRoot
  have hg_mono : StrictMono g :=
    strictMono_of_deriv_pos fun x => by
      have hd : deriv g x = 1 + Real.exp x := by
        simp [g]
      rw [hd]
      positivity
  have hr2_eq : r 2 = r₀ := by
    apply hg_mono.injective
    have h0 : g (r 2) = 0 := heq.self_of_nhds
    exact h0.trans hr₀_eq.symm
  let r0 : SInterval := ⟨.finite 116090, .finite 116093⟩
  let dtI : SInterval := SInterval.ofInt 18 (-1)
  let drI : SInterval := SInterval.add (SInterval.ofInt 18 1) (SInterval.exp 18 14 r0)
  let F : ℝ × ℝ → ℝ := fun q => q.1 + Real.exp q.1 - q.2
  have hr0_mem : SInterval.mem 18 (r 2) r0 := by
    rw [hr2_eq]
    exact ⟨by simpa only [r0, rootCert, EBound.toEReal_finite, EReal.coe_le_coe_iff] using hr₀_mem.1,
           by simpa only [r0, rootCert, EBound.toEReal_finite, EReal.coe_le_coe_iff] using hr₀_mem.2⟩
  have hdt : SInterval.mem 18 (deriv (fun t => F (r 2, t)) 2) dtI := by
    have hd : deriv (fun t => F (r 2, t)) 2 = (-1 : ℝ) := by
      simp [F]
    rw [hd]
    simpa [dtI] using SInterval.mem_ofInt 18 (-1)
  have hdr : SInterval.mem 18 (deriv (fun x => F (x, 2)) (r 2)) drI := by
    have hd : deriv (fun x => F (x, 2)) (r 2) = 1 + Real.exp (r 2) := by
      simp [F]
    rw [hd]
    exact SInterval.mem_add (by simpa using SInterval.mem_ofInt 18 1) (SInterval.mem_exp hr0_mem)
  have hj : SoundAt 18 [1] (Smooth.Root.iftJet1 18 r0 dtI drI) (2, Unit.unit) (fun q => r q.1) :=
    Smooth.Root.soundAt_iftJet1 (F := F) (r := r) (t₀ := 2)
      heq hr_cont (by fun_prop) hr0_mem hdt hdr
  have hchkBound : checkRealBound 18
      (Carrier.extractDeriv 18 1 (Smooth.Root.iftJet1 18 r0 dtI drI))
      (390 / 1000) (392 / 1000) = true := by
    decide +kernel
  have hex := Carrier.soundAt_extractDeriv hj
  simpa using mem_Icc_of_checkRealBound hchkBound hex

theorem exp_add_surjective :
    Function.Surjective (fun x : ℝ => x + Real.exp x) := by
  have hcont : Continuous (fun x : ℝ => x + Real.exp x) := by fun_prop
  have htop : Filter.Tendsto (fun x : ℝ => x + Real.exp x) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b =>
      Filter.eventually_atTop.mpr ⟨b, fun x hx => by linarith [Real.exp_pos x]⟩
  have hbot : Filter.Tendsto (fun x : ℝ => x + Real.exp x) Filter.atBot Filter.atBot := by
    have hexp_bot : Filter.Tendsto Real.exp Filter.atBot (nhds 0) := Real.tendsto_exp_atBot
    exact Filter.Tendsto.atBot_add Filter.tendsto_id hexp_bot
  exact hcont.surjective htop hbot

/-- Canonical global inverse `r(t)` solving `r(t) + exp(r(t)) = t` for all `t : ℝ`. -/
noncomputable def lambertRoot : ℝ → ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x + Real.exp x)
    (strictMono_of_deriv_pos fun x => by
      have hd : deriv (fun u : ℝ => u + Real.exp u) x = 1 + Real.exp x := by
        simp
      rw [hd]
      positivity)
    exp_add_surjective).symm

/-- Hypothesis-free instantiation of `lambert_ift_deriv` on the global implicit root `lambertRoot`. -/
theorem lambert_concrete_ift_deriv :
    deriv lambertRoot 2 ∈ Set.Icc (390 / 1000 : ℝ) (392 / 1000) := by
  let iso := StrictMono.orderIsoOfSurjective (fun x : ℝ => x + Real.exp x)
    (strictMono_of_deriv_pos fun x => by
      have hd : deriv (fun u : ℝ => u + Real.exp u) x = 1 + Real.exp x := by
        simp
      rw [hd]
      positivity)
    exp_add_surjective
  have heq : (fun t => lambertRoot t + Real.exp (lambertRoot t) - t) =ᶠ[nhds 2] (fun _ => 0) :=
    Filter.Eventually.of_forall fun t => by
      have h : iso (iso.symm t) = t := iso.apply_symm_apply t
      change lambertRoot t + Real.exp (lambertRoot t) = t at h
      linarith
  have hlipschitz : ∀ t : ℝ, |lambertRoot t - lambertRoot 2| ≤ |t - 2| := fun t => by
    have ht : lambertRoot t + Real.exp (lambertRoot t) = t := iso.apply_symm_apply t
    have h2 : lambertRoot 2 + Real.exp (lambertRoot 2) = 2 := iso.apply_symm_apply 2
    rcases le_total (lambertRoot t) (lambertRoot 2) with hle | hle
    · have hexp : Real.exp (lambertRoot t) ≤ Real.exp (lambertRoot 2) := Real.exp_le_exp.mpr hle
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (by linarith)]
      linarith
    · have hexp : Real.exp (lambertRoot 2) ≤ Real.exp (lambertRoot t) := Real.exp_le_exp.mpr hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by linarith)]
      linarith
  have hcont : ContinuousAt lambertRoot 2 :=
    Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨ε, hε, fun {t} hdt => by
        rw [Real.dist_eq] at hdt ⊢
        exact lt_of_le_of_lt (hlipschitz t) hdt⟩
  exact lambert_ift_deriv lambertRoot heq hcont

/-! ### Tier 6: Unbounded Probability Expectations & `smooth[ ... ]` λ_S Showcase -/

theorem gaussian_fourth_moment :
    (∫ x : ℝ, (x : ℝ) ^ 4 ∂(ProbabilityTheory.gaussianReal 0 1)) ∈
      Set.Icc (2999 / 1000 : ℝ) (3001 / 1000) := by
  smooth_decide

theorem gaussian_cos_expectation :
    (∫ x : ℝ, Real.cos x ∂(ProbabilityTheory.gaussianReal 0 1)) ∈
      Set.Icc (606 / 1000 : ℝ) (607 / 1000) := by
  smooth_decide

theorem poisson_inv_expectation :
    (∑' k : ℕ, Real.exp (-2) * 2 ^ k / (k.factorial : ℝ) * (1 / (1 + (k : ℝ)))) ∈
      Set.Icc (432 / 1000 : ℝ) (433 / 1000) := by
  smooth_decide

/-! #### 6(a). `mHausdorffDist` between `[0, 1]` and `[1/2, 2]` -/

def mHausdorffExample : Term [] smooth_ty[ R ] := smooth[
  mHausdorffDist mUnitInterval (mInterval (1 / 2) 2)
]

theorem hausdorff_unit_shifted_bounds :
    mHausdorffExample.denote .nil ∈ Set.Icc (9 / 10 : ℝ) (11 / 10) := by
  smooth_decide

/-! #### 6(b). `Smooth.Lang.Stdlib` DSL Showcase (`sinExpThirdDeriv`, `normalMeanExample`, `unitCircleDist`) -/

theorem sin_exp_third_deriv_dsl :
    sinExpThirdDeriv.denote .nil ∈ Set.Icc (-2525 / 1000 : ℝ) (-2524 / 1000) := by
  smooth_decide

theorem normal_mean_dsl :
    normalMeanExample.denote .nil ∈ Set.Icc (24 / 10 : ℝ) (26 / 10) := by
  smooth_decide

def unitCircleDistExample : Term [] smooth_ty[ R ] := smooth[
  unitCircleDist (0.6, 0.8)
]

theorem unit_circle_dist_dsl :
    unitCircleDistExample.denote .nil ∈ Set.Icc (0 : ℝ) (1 / 100) := by
  smooth_decide

/-! #### 6(c). 2D Raytracing / First-Hit Showcase (`smooth[ ... ]` with `firstRoot`) -/

/-- Implicit surface for a circle of radius `1` centered at `(1, y₀)`. -/
def circleSurface : Term [] smooth_ty[ R → R × R → R ] := smooth[
  fun y0 p => (p.1 - 1) ^ 2 + (p.2 - y0) ^ 2 - 1
]

/-- Differentiable 2D Lambertian raytracer against an implicit surface `s : R × R → R`
    from camera at `(0, 0)` along `rayDir`, finding the first hit via `firstRoot` and
    computing the surface normal via `deriv`. -/
def raytrace2D : Term [] smooth_ty[ (R × R → R) → R × R → R × R → R ] := smooth[
  fun s lightPos rayDir =>
    let dot := fun (a b : R × R) => a.1 * b.1 + a.2 * b.2;
    let scale := fun (c : R) (v : R × R) => (c * v.1, c * v.2);
    let norm2 := fun (v : R × R) => v.1 ^ 2 + v.2 ^ 2;
    let normalize := fun (v : R × R) => scale (1 / sqrt (norm2 v)) v;
    let vsub := fun (a b : R × R) => (a.1 - b.1, a.2 - b.2);
    let grad := fun (f : R × R → R) (p : R × R) =>
      (deriv (fun z => f (z, p.2)) p.1, deriv (fun z => f (p.1, z)) p.2);
    let tStar := firstRoot (fun t => s (scale t rayDir));
    let hit := scale tStar rayDir;
    let normal := grad s hit;
    let lightDir := vsub lightPos hit;
    max 0 (dot (normalize normal) (normalize lightDir)) / (norm2 hit * norm2 lightDir)
]

/-- Raytracing scene: camera at `(0, 0)`, circle centered at `(1, -0.75)`,
    light at `(1, 1)`, ray direction `(1, 0)`. -/
def raytraceScene : Term [] smooth_ty[ R ] := smooth[
  raytrace2D (circleSurface (-0.75)) (1, 1) (1, 0)
]

theorem raytrace_first_hit_bounds :
    raytraceScene.denote .nil ∈ Set.Icc (158 / 100 : ℝ) (159 / 100) := by
  smooth_decide

theorem raytrace_first_hit_tStar :
    (smooth[ firstRoot (fun t => (t - 1) ^ 2 + (-0.75) ^ 2 - 1) ] : Term [] smooth_ty[ R ]).denote .nil ∈
      Set.Icc (338 / 1000 : ℝ) (339 / 1000) := by
  smooth_decide

/-! ### Compile-Time Axiom Audit (`Lean.collectAxioms`) -/

section AxiomCheck

private meta def assertStandardAxioms (thmNames : List Lean.Name) :
    Lean.Elab.Command.CommandElabM Unit := do
  for nm in thmNames do
    let axs ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms nm)
    for ax in axs do
      if ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
        throwError "theorem '{nm}' depends on non-standard axiom '{ax}'"

local elab "#check_showcase_axioms" : command =>
  assertStandardAxioms [
    ``Smooth.Examples.sqrt_two_bounds,
    ``Smooth.Examples.exp_pi_gt_pi_exp,
    ``Smooth.Examples.sin_exp_cos_log,
    ``Smooth.Examples.cos_quad_pos_on_unit,
    ``Smooth.Examples.cos_quad_dips_neg,
    ``Smooth.Examples.unit_square_pos,
    ``Smooth.Examples.deriv_sin_exp_at_one,
    ``Smooth.Examples.third_deriv_sin_exp_zero,
    ``Smooth.Examples.fifth_deriv_atan_exp_zero,
    ``Smooth.Examples.gaussian_unit_integral,
    ``Smooth.Examples.fresnel_sin_integral,
    ``Smooth.Examples.second_deriv_parametric_integral,
    ``Smooth.Examples.max_sin_sub_sq,
    ``Smooth.Examples.dottie_number,
    ``Smooth.Examples.first_root_cos5,
    ``Smooth.Examples.lambert_ift_deriv,
    ``Smooth.Examples.exp_add_surjective,
    ``Smooth.Examples.lambert_concrete_ift_deriv,
    ``Smooth.Examples.gaussian_fourth_moment,
    ``Smooth.Examples.gaussian_cos_expectation,
    ``Smooth.Examples.poisson_inv_expectation,
    ``Smooth.Examples.hausdorff_unit_shifted_bounds,
    ``Smooth.Examples.sin_exp_third_deriv_dsl,
    ``Smooth.Examples.normal_mean_dsl,
    ``Smooth.Examples.unit_circle_dist_dsl,
    ``Smooth.Examples.raytrace_first_hit_bounds,
    ``Smooth.Examples.raytrace_first_hit_tStar,
    ``Smooth.Lang.Typed.eval_sound_typed,
    ``Smooth.Lang.Typed.termRegular_of_checkReg,
    ``Smooth.Lang.Typed.nestedExpProd_mem,
    ``Smooth.Lang.termSecondDerivIntegralExpMul_mem_Icc,
    ``Smooth.Lang.Opt.optimize_denote,
    ``Smooth.Lang.Opt.mem_Icc_of_checkBestBound,
    ``Smooth.Probability.OpenSets.Valuation.ofMeasure,
    ``Smooth.Probability.OpenSets.event_lower,
    ``Smooth.Probability.OpenSets.event_upper,
    ``Smooth.Probability.OpenSets.sin_event_enclosure,
    ``Smooth.Probability.OpenSets.exp_event_enclosure,
    ``Smooth.Probability.OpenSets.sq_law_event_enclosure
  ]

#check_showcase_axioms

end AxiomCheck

end Smooth.Examples
