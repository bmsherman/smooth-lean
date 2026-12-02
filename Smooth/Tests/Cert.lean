module

public import Smooth.Cert.Basic
public import Smooth.Cert.Generate
public import Smooth.Cert.Probability
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Certificate Kernel-Verification Tests (`Smooth.Tests.Cert`)

Extracted `decide +kernel` tests and axiom checks for `Smooth.Cert.{Basic,Generate,Probability}`.
-/

namespace Smooth.Cert

open Smooth
open Smooth.Probability
open FloatLib.Numerics.Interval

/-! ### Basic Certificates (`Smooth.Cert.Basic`) -/

private def sqrt2Cert : PointBoundCert := ⟨16, 1414 / 1000, 1415 / 1000⟩

theorem sqrt_two_mem_Icc_cert :
    Real.sqrt 2 ∈ Set.Icc (1414 / 1000 : ℝ) (1415 / 1000) := by
  simpa [sqrt2Cert] using checkPointBoundCert_sound (cert := sqrt2Cert)
    (valI := SInterval.sqrt 16 (SInterval.ofInt 16 2))
    (by decide +kernel) (SInterval.mem_sqrt (SInterval.mem_ofInt 16 2))

private def expSubIdCert : Forall01Cert := ⟨8, [(0, 128), (128, 256)]⟩

theorem exp_sub_id_pos_on_Icc01_cert :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.exp x - x := by
  refine checkForall01Cert_sound (cert := expSubIdCert)
    (fI := fun I => SInterval.sub (SInterval.exp 8 12 I) I) ?_ ?_
  · intro I x hx
    exact SInterval.mem_sub (SInterval.mem_exp hx) hx
  · decide +kernel

theorem iteratedDeriv_3_sin_exp_at_zero_cert :
    iteratedDeriv 3 (fun x => Real.sin (Real.exp x)) 0 ∈
      Set.Icc (-253 / 100 : ℝ) (-252 / 100) := by
  have hchk : checkNthDerivBoundCert ⟨16, 3, 0, -253 / 100, -252 / 100⟩
      (fun I => Carrier.sin 16 14 [3] (Carrier.exp 16 14 [3] (Carrier.varBox 16 3 I))) = true := by
    decide +kernel
  have hres := checkNthDerivBoundCert_sound
    (cert := ⟨16, 3, 0, -253 / 100, -252 / 100⟩)
    (f := fun x => Real.sin (Real.exp x))
    (fJet := fun I => Carrier.sin 16 14 [3] (Carrier.exp 16 14 [3] (Carrier.varBox 16 3 I)))
    (fun I x hx => Carrier.soundAt_sin (Carrier.soundAt_exp (soundAt_varBox_1d hx)))
    hchk
  norm_num at hres ⊢
  exact hres

theorem integral01_exp_neg_sq_cert :
    (∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2)) ∈ Set.Icc (74 / 100 : ℝ) (75 / 100) := by
  have hchk : checkIntegral01TaylorCert ⟨12, 4, [(0, 2048), (2048, 4096)], 74 / 100, 75 / 100⟩
      (fun I => Carrier.exp 12 12 [4] (Carrier.neg [4] (Carrier.pow 12 [4] (Carrier.varBox 12 4 I) 2)))
      (fun I => Carrier.exp 12 12 [5] (Carrier.neg [5] (Carrier.pow 12 [5] (Carrier.varBox 12 5 I) 2))) = true := by
    decide +kernel
  have hres := checkIntegral01TaylorCert_sound
    (cert := ⟨12, 4, [(0, 2048), (2048, 4096)], 74 / 100, 75 / 100⟩)
    (f := fun x => Real.exp (-x ^ 2))
    (fMid := fun I => Carrier.exp 12 12 [4] (Carrier.neg [4] (Carrier.pow 12 [4] (Carrier.varBox 12 4 I) 2)))
    (fCell := fun I => Carrier.exp 12 12 [5] (Carrier.neg [5] (Carrier.pow 12 [5] (Carrier.varBox 12 5 I) 2)))
    (fun I x hx => Carrier.soundAt_exp (Carrier.soundAt_neg (Carrier.soundAt_pow (soundAt_varBox_1d hx) 2)))
    (fun I x hx => Carrier.soundAt_exp (Carrier.soundAt_neg (Carrier.soundAt_pow (soundAt_varBox_1d hx) 2)))
    (by fun_prop)
    hchk
  norm_num at hres ⊢
  exact hres

/-! ### Generate-then-Check Certificates (`Smooth.Cert.Generate`) -/

/-- Generate-then-check example for `Forall01Cert`: `∀ x ∈ [0, 1], 0 < exp x - x`. -/
theorem gen_check_exp_sub_id_pos :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.exp x - x := by
  have hgen : (genForall01Cert 8 16 (fun I => SInterval.sub (SInterval.exp 8 12 I) I)).isSome = true := by
    decide +kernel
  obtain ⟨cert, hcert⟩ := Option.isSome_iff_exists.mp hgen
  exact genForall01Cert_sound (fun I x hx => SInterval.mem_sub (SInterval.mem_exp hx) hx) hcert

/-- Generate-then-check example for `Exists01Cert`: `∃ x ∈ [0, 1], 8/10 < sin x`. -/
theorem gen_check_exists_sin_gt :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, (8 / 10 : ℝ) < Real.sin x := by
  have hgen : (genExists01Cert 8 32
      (fun I => SInterval.sub (SInterval.sin 8 10 I) (SInterval.ofRat 8 (8 / 10)))).isSome = true := by
    decide +kernel
  obtain ⟨cert, hcert⟩ := Option.isSome_iff_exists.mp hgen
  have hex := genExists01Cert_sound
    (f := fun x => Real.sin x - (8 / 10 : ℚ))
    (fun I x hx => SInterval.mem_sub (SInterval.mem_sin hx) (SInterval.mem_ofRat 8 (8 / 10)))
    hcert
  rcases hex with ⟨x, hx, hpos⟩
  exact ⟨x, hx, by norm_num at hpos; linarith⟩

/-- Generate-then-check example for `Root01Cert` (`cutRoot`): unique root of `cos x - x` on `[0, 1]`. -/
theorem gen_check_cos_sub_id_unique_root :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, Real.cos r = r := by
  have hok : (match genCutRootCert 8 6
      (fun I => SInterval.sub (SInterval.cos 8 6 I) I)
      (fun I => SInterval.sub (SInterval.neg (SInterval.sin 8 6 I)) (SInterval.ofInt 8 1)) with
      | some c => Int.ble' 0 c.bracket.1 && Int.ble' c.bracket.2 (BinaryGrid.scale 8)
      | none => false) = true := by
    decide +kernel
  cases hcert : genCutRootCert 8 6
      (fun I => SInterval.sub (SInterval.cos 8 6 I) I)
      (fun I => SInterval.sub (SInterval.neg (SInterval.sin 8 6 I)) (SInterval.ofInt 8 1)) with
  | none => rw [hcert] at hok; simp at hok
  | some cert =>
    rw [hcert] at hok
    simp only [Bool.and_eq_true, Int.ble'_eq_true] at hok
    have hp : cert.p = 8 := genCutRootCert_p hcert
    have hcont : ContinuousOn (fun x : ℝ => Real.cos x - x)
        (Set.Icc (BinaryGrid.value cert.p cert.bracket.1) (BinaryGrid.value cert.p cert.bracket.2)) := by
      fun_prop
    have hdiff : DifferentiableOn ℝ (fun x : ℝ => Real.cos x - x)
        (Set.Ioo (BinaryGrid.value cert.p cert.bracket.1) (BinaryGrid.value cert.p cert.bracket.2)) := by
      fun_prop
    obtain ⟨r, ⟨hr_mem, hr0⟩, _⟩ := genCutRootCert_sound
      (f := fun x => Real.cos x - x)
      (fun I x hx => SInterval.mem_sub (SInterval.mem_cos hx) hx)
      (fun I x hx => by
        have hd : deriv (fun x : ℝ => Real.cos x - x) x = -Real.sin x - 1 :=
          ((Real.hasDerivAt_cos x).sub (hasDerivAt_id x)).deriv
        rw [hd]
        exact SInterval.mem_sub (SInterval.mem_neg (SInterval.mem_sin hx))
          (by simpa using SInterval.mem_ofInt 8 1))
      hcont hdiff hcert
    have hsub : Set.Icc (BinaryGrid.value cert.p cert.bracket.1)
        (BinaryGrid.value cert.p cert.bracket.2) ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [hp]
      apply Set.Icc_subset_Icc
      · simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff 8 0 cert.bracket.1).2 hok.1
      · simpa [BinaryGrid.value_scale] using
          (BinaryGrid.value_le_value_iff 8 cert.bracket.2 (BinaryGrid.scale 8)).2 hok.2
    exact ⟨r, hsub hr_mem, sub_eq_zero.mp hr0⟩

/-- Generate-then-check example for `Max01Cert`: supremum of `x * (1 - x)` on `[0, 1]` lies in `[1/4, 26/100]`. -/
theorem gen_check_quad_max01 :
    sSup ((fun x : ℝ => x * (1 - x)) '' Set.Icc (0 : ℝ) 1) ∈
      Set.Icc (1 / 4 : ℝ) (26 / 100) := by
  let fI : SInterval → SInterval := fun I => SInterval.mul 8 I (SInterval.sub (SInterval.ofInt 8 1) I)
  let f1 : SInterval → Carrier [1] := fun I =>
    let x := Carrier.varBox 8 1 I
    Carrier.mul 8 [1] x (Carrier.sub [1] (Carrier.one 8 [1]) x)
  have hok : (match genMax01Cert 8 32 fI f1 with
      | some c => decide ((1 / 4 : Rat) ≤ c.lo) && decide (c.hi ≤ (26 / 100 : Rat))
      | none => false) = true := by
    decide +kernel
  cases hcert : genMax01Cert 8 32 fI f1 with
  | none => rw [hcert] at hok; simp at hok
  | some cert =>
    rw [hcert] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hsup := genMax01Cert_sound (f := fun x => x * (1 - x))
      (fun I x hx => SInterval.mem_mul hx
        (SInterval.mem_sub (by simpa using SInterval.mem_ofInt 8 1) hx))
      hcert
    have hlo : (1 / 4 : ℝ) ≤ (cert.lo : ℝ) :=
      le_trans (by norm_num) (Rat.cast_le (K := ℝ).mpr hok.1)
    have hhi : (cert.hi : ℝ) ≤ (26 / 100 : ℝ) :=
      le_trans (Rat.cast_le (K := ℝ).mpr hok.2) (by norm_num)
    exact ⟨hlo.trans hsup.1, hsup.2.trans hhi⟩

/-! ### Probability Certificates (`Smooth.Cert.Probability`) -/

/-- 4th standard normal moment `E[X^4] ∈ [2999/1000, 3001/1000]` via exact polynomial fast path. -/
theorem gaussian_fourth_moment_cert :
    (∫ x : ℝ, (x : ℝ) ^ 4 ∂(ProbabilityTheory.gaussianReal 0 1)) ∈
      Set.Icc (2999 / 1000 : ℝ) (3001 / 1000) := by
  have hchk : checkGaussianMomentCert ⟨8, 5, 2999 / 1000, 3001 / 1000⟩
      (fun I => Carrier.pow (8 + 32) [5] (Carrier.varBox (8 + 32) 5 I) 4) = true := by
    decide +kernel
  have hres := (checkGaussianMomentCert_sound
    (cert := ⟨8, 5, 2999 / 1000, 3001 / 1000⟩) (f := fun x : ℝ => x ^ 4)
    (fun I x hx => Carrier.soundAt_pow (soundAt_varBox_1d hx) 4) hchk).2
  simpa using hres

/-- `E[cos X] ∈ [606/1000, 607/1000]` for `X ~ N(0, 1)`. -/
theorem gaussian_cos_expectation_cert :
    (∫ x : ℝ, Real.cos x ∂(ProbabilityTheory.gaussianReal 0 1)) ∈
      Set.Icc (606 / 1000 : ℝ) (607 / 1000) := by
  have hchk : checkGaussianIntCert ⟨12, 6, 4, 4, 606 / 1000, 607 / 1000⟩
      (fun d x => Carrier.cos (12 + 32) 18 [d] x) = true := by
    decide +kernel
  have hres := (checkGaussianIntCert_sound
    (cert := ⟨12, 6, 4, 4, 606 / 1000, 607 / 1000⟩) (f := Real.cos)
    (fun d I x hx => Carrier.soundAt_cos (soundAt_varBox_1d hx)) hchk).2
  simpa using hres

/-- `E[(1 + K)⁻¹] ∈ [432/1000, 433/1000]` for `K ~ Poisson(2)`. -/
theorem poisson_inv_expectation_cert :
    (∑' k : ℕ, Real.exp (-2) * 2 ^ k / (k.factorial : ℝ) * (1 / (1 + (k : ℝ)))) ∈
      Set.Icc (432 / 1000 : ℝ) (433 / 1000) := by
  have hchk : checkPoissonExpCert ⟨12, 14, 0, 2, 432 / 1000, 433 / 1000⟩
      (SInterval.ofInt (12 + 32) 1)
      (fun I => SInterval.div (12 + 32) (SInterval.ofInt (12 + 32) 1)
        (SInterval.add (SInterval.ofInt (12 + 32) 1) I)) = true := by
    decide +kernel
  have hres := checkPoissonExpCert_sound
    (cert := ⟨12, 14, 0, 2, 432 / 1000, 433 / 1000⟩)
    (C := (1 : ℝ)) (cI := SInterval.ofInt (12 + 32) 1)
    (f := fun x : ℝ => 1 / (1 + x))
    (fI := fun I => SInterval.div (12 + 32) (SInterval.ofInt (12 + 32) 1)
      (SInterval.add (SInterval.ofInt (12 + 32) 1) I))
    (by simpa using SInterval.mem_ofInt (12 + 32) 1)
    (fun I x hx => SInterval.mem_div
      (by simpa using SInterval.mem_ofInt (12 + 32) 1)
      (SInterval.mem_add (by simpa using SInterval.mem_ofInt (12 + 32) 1) hx))
    (fun k => by
      rw [pow_zero, mul_one, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity))
    hchk
  simpa using hres.2

/-- `erf(1) ∈ [842/1000, 843/1000]`. -/
theorem erf_one_cert :
    erfReal 1 ∈ Set.Icc (842 / 1000 : ℝ) (843 / 1000) := by
  have hchk : checkErfBoundCert ⟨12, 4, 1, 842 / 1000, 843 / 1000⟩ = true := by
    decide +kernel
  simpa using checkErfBoundCert_sound hchk

/-- `Γ(3/2) ∈ [886/1000, 887/1000]` proved via `checkGammaFnBoundCert` and `decide +kernel`. -/
theorem gamma_three_halves_cert :
    Real.Gamma (3 / 2 : ℝ) ∈ Set.Icc (886 / 1000 : ℝ) (887 / 1000) := by
  have hchk : checkGammaFnBoundCert ⟨16, 14, 3 / 2, 886 / 1000, 887 / 1000⟩ = true := by
    decide +kernel
  simpa using checkGammaFnBoundCert_sound hchk

/-- `E[(1 + X)⁻¹] ∈ [48/100, 49/100]` for `X ~ Gamma(3/2, 1)` via `checkGammaExpCert` and `decide +kernel`. -/
theorem gamma_inv_three_halves_cert :
    ((Real.Gamma (3 / 2 : ℝ))⁻¹ *
      ∫ x in Set.Ioi (0 : ℝ), x ^ ((3 / 2 : ℝ) - 1) * Real.exp (-x) * (1 + x)⁻¹) ∈
      Set.Icc (48 / 100 : ℝ) (49 / 100) := by
  have hchk : checkGammaExpCert ⟨10, 4, 12, 6, 3 / 2, 48 / 100, 49 / 100⟩
      (SInterval.ofInt (10 + 32) 1) 0
      (fun d x => Carrier.recip (10 + 32) [d]
        (Carrier.add [d] (Carrier.one (10 + 32) [d]) x)) = true := by
    decide +kernel
  have hres := checkGammaExpCert_sound
    (cert := ⟨10, 4, 12, 6, 3 / 2, 48 / 100, 49 / 100⟩)
    (C := (1 : ℝ)) (cI := SInterval.ofInt (10 + 32) 1) (m := 0)
    (f := fun x : ℝ => (1 + x)⁻¹)
    (eval := fun d x => Carrier.recip (10 + 32) [d]
      (Carrier.add [d] (Carrier.one (10 + 32) [d]) x))
    (by simpa using SInterval.mem_ofInt (10 + 32) 1)
    (fun d I x hx =>
      Carrier.soundAt_recip
        (Carrier.soundAt_add (Carrier.soundAt_one (10 + 32) [d] (x, ()))
          (soundAt_varBox_1d hx)))
    (fun x hx => by
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      rw [pow_zero, mul_one, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith))
    hchk
  simpa using hres.2

/-! ### Axiom Hygiene Verification (`Lean.collectAxioms`) -/

section AxiomCheck

private meta def assertStandardAxioms (thmNames : List Lean.Name) :
    Lean.Elab.Command.CommandElabM Unit := do
  for nm in thmNames do
    let axs ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms nm)
    for ax in axs do
      if ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
        throwError "theorem '{nm}' depends on non-standard axiom '{ax}'"

local elab "#check_prob_cert_axioms" : command =>
  assertStandardAxioms [
    ``Smooth.Cert.checkErfBoundCert_sound,
    ``Smooth.Cert.checkGammaFnBoundCert_sound,
    ``Smooth.Cert.checkGaussianMomentCert_sound,
    ``Smooth.Cert.checkGaussianIntCert_sound,
    ``Smooth.Cert.checkPoissonExpCert_sound,
    ``Smooth.Cert.checkGammaExpCert_sound,
    ``Smooth.Cert.mem_gammaEulerOn12,
    ``Smooth.Cert.mem_gammaKernelPoint,
    ``Smooth.Cert.gaussian_fourth_moment_cert,
    ``Smooth.Cert.gaussian_cos_expectation_cert,
    ``Smooth.Cert.poisson_inv_expectation_cert,
    ``Smooth.Cert.erf_one_cert,
    ``Smooth.Cert.gamma_three_halves_cert,
    ``Smooth.Cert.gamma_inv_three_halves_cert
  ]

#check_prob_cert_axioms

end AxiomCheck

end Smooth.Cert
