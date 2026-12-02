module

public import Smooth.Lang.EvalCore

@[expose] public section

/-!
# Soundness Helpers for Calculus, Quadrature, Optimization, Roots, and Probability (`Smooth.Lang.EvalProb`)

Per-constructor soundness lemmas supporting `eval_sound` for elementary ops, derivatives,
parametric integrals, global optimization, root finding, and unbounded probability expectations.
-/

namespace Smooth.Lang

open Smooth
open FloatLib.Numerics.Interval
open MeasureTheory
open scoped ContDiff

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
    exact localContDiff_of_open isOpen_univ trivial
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

theorem soundAt_evalGaussianIntegral {cfg : EvalConfig} {s : Shape} {y₀ : DomPoint s}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {fDen : DomPoint s → ℝ → ℝ}
    (hvf : ValSound cfg cfg.prec s (.fn .real .real) y₀ vf fDen) :
    SoundAt cfg.prec s (evalGaussianIntegral cfg s vf) y₀
      (fun y => ∫ x : ℝ, fDen y x ∂(ProbabilityTheory.gaussianReal 0 1)) := by
  unfold evalGaussianIntegral
  dsimp only
  apply Carrier.soundAt_nonsmooth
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

theorem soundAt_evalPoissonExpectation {cfg : EvalConfig} {s : Shape} {y₀ : DomPoint s}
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
  apply Carrier.soundAt_nonsmooth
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

theorem soundAt_evalGammaExpectation {cfg : EvalConfig} {s : Shape} {y₀ : DomPoint s}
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
  apply Carrier.soundAt_nonsmooth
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

private theorem open_nhds_mem_of_continuousAt {s : Shape} {x₀ : DomPoint s} {φ : DomPoint s → ℝ}
    (hφ : ContinuousAt φ x₀) {S : Set ℝ} (hS : IsOpen S) (hx : φ x₀ ∈ S) :
    ∃ U : Set (DomPoint s), IsOpen U ∧ x₀ ∈ U ∧ ∀ y ∈ U, φ y ∈ S := by
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (hφ.preimage_mem_nhds (hS.mem_nhds hx))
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
    have hcont_f : ContinuousAt f x₀ := hcd₁.continuousOn.continuousAt (hU₁open.mem_nhds hxU₁)
    have hcont_g : ContinuousAt g x₀ := continuousAt_of_soundAt_isSmooth hb_s hbsm
    have hdiff_pos : 0 < f x₀ - g x₀ := by
      have h1 : (g x₀ : EReal) < (f x₀ : EReal) :=
        lt_of_le_of_lt (Carrier.mem_valInterval hb_s).2
          (lt_of_lt_of_le ((EBound.blt_iff p _ _).1 hpos) (Carrier.mem_valInterval ha_s).1)
      linarith [EReal.coe_lt_coe_iff.1 h1]
    obtain ⟨U₂, hU₂open, hxU₂, hU₂pos⟩ :=
      open_nhds_mem_of_continuousAt (hcont_f.sub hcont_g) isOpen_Ioi hdiff_pos
    refine localContDiff_of_open (hU₁open.inter hU₂open) ⟨hxU₁, hxU₂⟩ ?_
    exact (hcd₁.mono Set.inter_subset_left).congr fun y hy =>
      max_eq_left (sub_pos.mp (hU₂pos y hy.2)).le
  · obtain ⟨U₁, hU₁open, hxU₁, hcd₁⟩ := localContDiff_open (hb_l hfb)
    have hcont_g : ContinuousAt g x₀ := hcd₁.continuousOn.continuousAt (hU₁open.mem_nhds hxU₁)
    have hcont_f : ContinuousAt f x₀ := continuousAt_of_soundAt_isSmooth ha_s hasm
    have hdiff_pos : 0 < g x₀ - f x₀ := by
      have h1 : (f x₀ : EReal) < (g x₀ : EReal) :=
        lt_of_le_of_lt (Carrier.mem_valInterval ha_s).2
          (lt_of_lt_of_le ((EBound.blt_iff p _ _).1 hpos) (Carrier.mem_valInterval hb_s).1)
      linarith [EReal.coe_lt_coe_iff.1 h1]
    obtain ⟨U₂, hU₂open, hxU₂, hU₂pos⟩ :=
      open_nhds_mem_of_continuousAt (hcont_g.sub hcont_f) isOpen_Ioi hdiff_pos
    refine localContDiff_of_open (hU₁open.inter hU₂open) ⟨hxU₁, hxU₂⟩ ?_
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
    have hcont_f : ContinuousAt f x₀ := hcd₁.continuousOn.continuousAt (hU₁open.mem_nhds hxU₁)
    have hcont_g : ContinuousAt g x₀ := continuousAt_of_soundAt_isSmooth hb_s hbsm
    have hdiff_pos : 0 < g x₀ - f x₀ := by
      have h1 : (f x₀ : EReal) < (g x₀ : EReal) :=
        lt_of_le_of_lt (Carrier.mem_valInterval ha_s).2
          (lt_of_lt_of_le ((EBound.blt_iff p _ _).1 hpos) (Carrier.mem_valInterval hb_s).1)
      linarith [EReal.coe_lt_coe_iff.1 h1]
    obtain ⟨U₂, hU₂open, hxU₂, hU₂pos⟩ :=
      open_nhds_mem_of_continuousAt (hcont_g.sub hcont_f) isOpen_Ioi hdiff_pos
    refine localContDiff_of_open (hU₁open.inter hU₂open) ⟨hxU₁, hxU₂⟩ ?_
    exact (hcd₁.mono Set.inter_subset_left).congr fun y hy =>
      min_eq_left (sub_pos.mp (hU₂pos y hy.2)).le
  · obtain ⟨U₁, hU₁open, hxU₁, hcd₁⟩ := localContDiff_open (hb_l hfb)
    have hcont_g : ContinuousAt g x₀ := hcd₁.continuousOn.continuousAt (hU₁open.mem_nhds hxU₁)
    have hcont_f : ContinuousAt f x₀ := continuousAt_of_soundAt_isSmooth ha_s hasm
    have hdiff_pos : 0 < f x₀ - g x₀ := by
      have h1 : (g x₀ : EReal) < (f x₀ : EReal) :=
        lt_of_le_of_lt (Carrier.mem_valInterval hb_s).2
          (lt_of_lt_of_le ((EBound.blt_iff p _ _).1 hpos) (Carrier.mem_valInterval ha_s).1)
      linarith [EReal.coe_lt_coe_iff.1 h1]
    obtain ⟨U₂, hU₂open, hxU₂, hU₂pos⟩ :=
      open_nhds_mem_of_continuousAt (hcont_f.sub hcont_g) isOpen_Ioi hdiff_pos
    refine localContDiff_of_open (hU₁open.inter hU₂open) ⟨hxU₁, hxU₂⟩ ?_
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

theorem valSound_evalUnaryOp {cfg : EvalConfig} {s : Shape} {op : UnaryOp}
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
        have hcont : ContinuousAt g x₀ := hcd.continuousOn.continuousAt (hUopen.mem_nhds hxU)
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
              Carrier.nonsmooth, Jet.smooth_ofFn] at hsmooth0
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
            refine localContDiff_of_open (hUopen.inter hVopen) ⟨hxU, hxV⟩ ?_
            exact (hcd.mono Set.inter_subset_left).inv (fun y hy => hVne y hy.2)
        | log =>
            have hv0 : (Carrier.valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)).isPos = true := by
              by_contra hnot
              have hp : (Carrier.valInterval ds (a.get 0)).isPos = false := Bool.eq_false_iff.mpr hnot
              simp [evalUnaryOpRaw, Carrier.log, hp, Carrier.isSmooth, Jet.smooth_ofFn] at hsmooth0
            have hpos : 0 < g x₀ := SInterval.pos_of_isPos hv0 (Carrier.mem_valInterval ha.1)
            obtain ⟨V, hVopen, hxV, hVpos⟩ := open_nhds_mem_of_continuousAt hcont isOpen_Ioi hpos
            refine localContDiff_of_open (hUopen.inter hVopen) ⟨hxU, hxV⟩ ?_
            exact (hcd.mono Set.inter_subset_left).log (fun y hy => (hVpos y hy.2).ne')
        | sqrt =>
            have hv0 : (Carrier.valInterval ds (a.get ⟨0, Nat.zero_lt_succ d⟩)).isPos = true := by
              by_contra hnot
              have hp : (Carrier.valInterval ds (a.get 0)).isPos = false := Bool.eq_false_iff.mpr hnot
              simp [evalUnaryOpRaw, Carrier.sqrt, hp, Carrier.isSmooth,
                Jet.smooth_ofFn] at hsmooth0
            have hpos : 0 < g x₀ := SInterval.pos_of_isPos hv0 (Carrier.mem_valInterval ha.1)
            obtain ⟨V, hVopen, hxV, hVpos⟩ := open_nhds_mem_of_continuousAt hcont isOpen_Ioi hpos
            have hUV := hUopen.inter hVopen
            refine localContDiff_of_open hUV ⟨hxU, hxV⟩ ?_
            have hcd' : ContDiffOn ℝ ∞ g (U ∩ V) := hcd.mono Set.inter_subset_left
            exact fun y hy =>
              ((Real.contDiffAt_sqrt (hVpos y hy.2).ne').comp y
                (hcd'.contDiffAt (hUV.mem_nhds hy))).contDiffWithinAt
        | tan =>
            set cosJ := (Carrier.sinCos cfg.prec (SInterval.defaultTerms cfg.prec) (d :: ds) a).2
            have hcos_rec : (Carrier.recip cfg.prec (d :: ds) cosJ).smooth = true := by
              have htan : (Carrier.mul cfg.prec (d :: ds)
                  (Carrier.sinCos cfg.prec (SInterval.defaultTerms cfg.prec) (d :: ds) a).1
                  (Carrier.recip cfg.prec (d :: ds) cosJ)).smooth = true := hsmooth0
              by_cases hboth : ((Carrier.sinCos cfg.prec (SInterval.defaultTerms cfg.prec) (d :: ds) a).1.smooth &&
                  (Carrier.recip cfg.prec (d :: ds) cosJ).smooth) = true
              · exact (Bool.and_eq_true_iff.1 hboth).2
              · simp [Carrier.mul, hboth, Jet.smooth_ofFn] at htan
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
            have hcont_cos : ContinuousAt (fun y => Real.cos (g y)) x₀ :=
              Real.continuous_cos.continuousAt.comp hcont
            obtain ⟨V, hVopen, hxV, hVne⟩ :=
              open_nhds_mem_of_continuousAt hcont_cos isOpen_compl_singleton hne
            refine localContDiff_of_open (hUopen.inter hVopen) ⟨hxU, hxV⟩ ?_
            have hcd' : ContDiffOn ℝ ∞ g (U ∩ V) := hcd.mono Set.inter_subset_left
            exact ((Real.contDiff_sin.comp_contDiffOn hcd').div
              (Real.contDiff_cos.comp_contDiffOn hcd') (fun y hy => hVne y hy.2)).congr
              (fun y _ => Real.tan_eq_sin_div_cos (g y))
        | abs =>
            rcases (isFullySmooth_abs_cases hsm).1 with hp | hn
            · have hpos : 0 < g x₀ := SInterval.pos_of_isPos hp (Carrier.mem_valInterval ha.1)
              obtain ⟨V, hVopen, hxV, hVpos⟩ := open_nhds_mem_of_continuousAt hcont isOpen_Ioi hpos
              refine localContDiff_of_open (hUopen.inter hVopen) ⟨hxU, hxV⟩ ?_
              exact (hcd.mono Set.inter_subset_left).congr fun y hy => abs_of_pos (hVpos y hy.2)
            · have hneg : g x₀ < 0 := SInterval.neg_of_isNeg hn (Carrier.mem_valInterval ha.1)
              obtain ⟨V, hVopen, hxV, hVneg⟩ := open_nhds_mem_of_continuousAt hcont isOpen_Iio hneg
              refine localContDiff_of_open (hUopen.inter hVopen) ⟨hxU, hxV⟩ ?_
              exact (hcd.mono Set.inter_subset_left).neg.congr fun y hy => abs_of_neg (hVneg y hy.2)
        | relu =>
            exact localContDiff_max_of_carrier (Carrier.soundAt_zero cfg.prec (d :: ds) x₀) ha.1
              (fun _ => localContDiff_const 0) ha.2 hsm
      · have hsm_af : Carrier.isFullySmooth (d :: ds) a = false := Bool.eq_false_iff.mpr hsm_a
        simp only [hsm_af, Bool.false_eq_true, ↓reduceIte]
        exact valSound_nonsmooth_real
          (soundAt_evalUnaryOpRaw (s := []) (x₀ := ()) (g := fun _ => g x₀)
            (Carrier.mem_valInterval ha.1))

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
  | positivePow => exact Carrier.soundAt_positivePow ha hb

theorem valSound_evalBinaryOp {cfg : EvalConfig} {s : Shape} {op : BinaryOp}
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
            have hUopen := hU₁open.inter hU₂open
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
                 by_cases hboth : (a.smooth && (Carrier.recip cfg.prec (d :: ds) b).smooth) = true
                 · exact (Bool.and_eq_true_iff.1 hboth).2
                 · simp [Carrier.mul, hboth, Jet.smooth_ofFn] at hdiv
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
               have hcont_g : ContinuousAt g x₀ := hcd₂'.continuousOn.continuousAt (hUopen.mem_nhds hxU)
               obtain ⟨V, hVopen, hxV, hVne⟩ :=
                 open_nhds_mem_of_continuousAt hcont_g isOpen_compl_singleton hne
               refine localContDiff_of_open (hUopen.inter hVopen) ⟨hxU, hxV⟩ ?_
               exact (hcd₁'.mono Set.inter_subset_left).div
                 (hcd₂'.mono Set.inter_subset_left) (fun y hy => hVne y hy.2))
            | (have hsm0 := Carrier.isSmooth_of_isFullySmooth hsm
               have hv0 : (Carrier.valInterval (d :: ds) a).isPos = true := by
                 unfold evalBinaryOpRaw Carrier.positivePow Carrier.positivePowWithTerms at hsm0
                 dsimp only at hsm0
                 by_cases hp : (Carrier.valInterval (d :: ds) a).isPos = true
                 · exact hp
                 · have hpf : _ = false := Bool.eq_false_iff.mpr hp
                   simp [hpf, Carrier.isSmooth, Carrier.realLine] at hsm0
               have hpos : 0 < f x₀ := SInterval.pos_of_isPos hv0 (Carrier.mem_valInterval ha.1)
               have hcont_f : ContinuousAt f x₀ := hcd₁'.continuousOn.continuousAt (hUopen.mem_nhds hxU)
               obtain ⟨V, hVopen, hxV, hVpos⟩ :=
                 open_nhds_mem_of_continuousAt hcont_f isOpen_Ioi hpos
               refine localContDiff_of_open (hUopen.inter hVopen) ⟨hxU, hxV⟩ ?_
               have h1 : ContDiffOn ℝ ∞ f ((U₁ ∩ U₂) ∩ V) := hcd₁'.mono Set.inter_subset_left
               have h2 : ContDiffOn ℝ ∞ g ((U₁ ∩ U₂) ∩ V) := hcd₂'.mono Set.inter_subset_left
               have hexp := Real.contDiff_exp.comp_contDiffOn
                 ((h1.log fun y hy => (hVpos y hy.2).ne').mul h2)
               exact hexp.congr fun y hy => Real.rpow_def_of_pos (hVpos y hy.2) (g y))
          · have hsm_abf : (Carrier.isFullySmooth (d :: ds) a &&
                Carrier.isFullySmooth (d :: ds) b) = false := Bool.eq_false_iff.mpr hsm_ab
            simp only [hsm_abf, Bool.false_eq_true, ↓reduceIte]
            exact valSound_nonsmooth_real
              (soundAt_evalBinaryOpRaw (s := []) (x₀ := ()) (f := fun _ => f x₀) (g := fun _ => g x₀)
                (Carrier.mem_valInterval ha.1) (Carrier.mem_valInterval hb.1))

theorem valSound_evalPowNat {cfg : EvalConfig} {s : Shape} {a : Carrier s} {n : Nat}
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
            exact valSound_nonsmooth_real (SInterval.mem_pow (Carrier.mem_valInterval ha.1) (m + 1))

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
    refine localContDiff_of_open (isOpen_univ.prod hUopen) ⟨trivial, hxU⟩ ?_
    exact ((hcd.comp contDiffOn_snd (fun (q : ℝ × DomPoint s) (hq : q ∈ Set.univ ×ˢ U) => hq.2)).add
      contDiffOn_fst).congr (by rintro ⟨_, _⟩ _; rfl)
  · have hsm0f : Carrier.isSmooth s vx = false := Bool.eq_false_iff.mpr hsm0
    simp only [hsm0f, Bool.false_eq_true, ↓reduceIte] at hsm
    have hf := Carrier.isSmooth_of_isFullySmooth hsm
    simp [Carrier.isSmooth, Jet.smooth_ofFn] at hf

theorem valSound_evalDeriv {cfg : EvalConfig} {s : Shape} (n : Nat)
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

theorem valSound_evalIntegral01 {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {fDen : DomPoint s → ℝ → ℝ}
    (hvf : ValSoundOn cfg cfg.prec (some (Set.Icc (0 : ℝ) 1)) s (.fn .real .real) x₀ vf fDen)
    (hcont : ContinuousOn (fun t => fDen x₀ t) (Set.Icc (0 : ℝ) 1))
    (hsmooth_cond : Carrier.isFullySmooth s (evalIntegral01Raw cfg s vf) = true →
      IntegralSmoothCond s (fun q : ℝ × DomPoint s => fDen q.2 q.1) (Set.Icc (0 : ℝ) 1) x₀) :
    ValSound cfg cfg.prec s .real x₀
      (let res := evalIntegral01Raw cfg s vf
       if Carrier.isFullySmooth s res then res
       else Carrier.nonsmooth s (Carrier.valInterval s res))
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

theorem valSound_real_sub_sbool {cfg : EvalConfig} {s : Shape}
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
      exact localContDiff_of_open (hU₁open.inter hU₂open) ⟨hxU₁, hxU₂⟩
        ((hcd₁.mono Set.inter_subset_left).sub (hcd₂.mono Set.inter_subset_right))

theorem valSound_neg_sbool {cfg : EvalConfig} {s : Shape}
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

theorem valSound_min_sbool {cfg : EvalConfig} {s : Shape}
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

theorem valSound_max_sbool {cfg : EvalConfig} {s : Shape}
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

theorem mem_valInterval_eval0 {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {fDen : DomPoint s → ℝ → ℝ}
    (hvf : ValSound cfg cfg.prec s (.fn .real .real) x₀ vf fDen) :
    ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I →
      SInterval.mem cfg.prec (fDen x₀ x)
        (Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))) := fun I x hx =>
  Carrier.mem_valInterval
    ((hvf [] x₀ (Carrier.ofSInterval s I) (fun _ => x) rfl
      (valSound_ofSInterval hx x₀)).soundAt_real)

theorem mem_valInterval_eval0_sbool {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {vp : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {pDen : DomPoint s → ℝ → ℝ}
    (hvp : ValSound cfg cfg.prec s (.fn .real .sbool) x₀ vp pDen) :
    ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I →
      SInterval.mem cfg.prec (pDen x₀ x)
        (Carrier.valInterval s (vp [] (Carrier.ofSInterval s I))) := fun I x hx =>
  Carrier.mem_valInterval
    ((hvp [] x₀ (Carrier.ofSInterval s I) (fun _ => x) rfl
      (valSound_ofSInterval hx x₀)).soundAt_sbool)

theorem soundAt_collapseTail_eval1 {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {fDen : DomPoint s → ℝ → ℝ}
    (hvf : ValSound cfg cfg.prec s (.fn .real .real) x₀ vf fDen) :
    ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem cfg.prec t₀ I →
      SoundAt cfg.prec [1] (Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I)))
        (t₀, ()) (fun q => fDen x₀ q.1) := fun I t₀ ht =>
  soundAt_collapseTail ((hvf [1] (t₀, x₀) (Carrier.varBox cfg.prec 1 I) (fun (t, _) => t) rfl
    (valSound_varBox 1 ht)).1)

theorem valSmooth_evalGaussianIntegral {cfg : EvalConfig} {s : Shape}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} :
    ValSmooth s (evalGaussianIntegral cfg s vf) x₀ f := by
  unfold evalGaussianIntegral
  exact valSmooth_nonsmoothValue

theorem valSmooth_evalGammaExpectation {cfg : EvalConfig} {s : Shape}
    {vα : Carrier s} {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} :
    ValSmooth s (evalGammaExpectation cfg s vα vf) x₀ f := by
  unfold evalGammaExpectation
  exact valSmooth_nonsmoothValue

theorem valSmooth_evalPoissonExpectation {cfg : EvalConfig} {s : Shape}
    {vlam : Carrier s} {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} :
    ValSmooth s (evalPoissonExpectation cfg s vlam vf) x₀ f := by
  unfold evalPoissonExpectation
  exact valSmooth_nonsmoothValue


end Smooth.Lang
