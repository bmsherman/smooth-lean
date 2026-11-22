module

public import Smooth.Tactic.SmoothDecide
public import Smooth.Lang.Stdlib
public import Smooth.Cert.Basic
public import Smooth.Cert.Generate
public import Smooth.Cert.Probability

@[expose] public section

/-!
# End-to-End Showcase of Verified Real Analysis (`Smooth.Examples.Showcase`)

All theorems in this file verify concrete Mathlib `ℝ` statements across 6 tiers using
kernel-checked interval/Taylor-jet reflection (`smooth_decide` / `decide +kernel`),
with zero `sorry`s, zero `native_decide`, and zero custom axioms (`Lean.collectAxioms`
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
  let cells : List (Int × Int) :=
    [(0, 2097152), (2097152, 4194304), (4194304, 6291456), (6291456, 8388608),
     (8388608, 10485760), (10485760, 12582912), (12582912, 14680064), (14680064, 16777216)]
  let cert : Integral01Cert :=
    { p := 24, order := 6, cells := cells, lo := 7468 / 10000, hi := 7469 / 10000 }
  have hchk : checkIntegral01TaylorCert cert
      (fun I => Carrier.exp 24 18 [6] (Carrier.neg [6] (Carrier.pow 24 [6] (Carrier.varBox 24 6 I) 2)))
      (fun I => Carrier.exp 24 18 [7] (Carrier.neg [7] (Carrier.pow 24 [7] (Carrier.varBox 24 7 I) 2))) = true := by
    decide +kernel
  have hres := checkIntegral01TaylorCert_sound
    (cert := cert)
    (f := fun x => Real.exp (-(x ^ 2)))
    (fMid := fun I => Carrier.exp 24 18 [6] (Carrier.neg [6] (Carrier.pow 24 [6] (Carrier.varBox 24 6 I) 2)))
    (fCell := fun I => Carrier.exp 24 18 [7] (Carrier.neg [7] (Carrier.pow 24 [7] (Carrier.varBox 24 7 I) 2)))
    (fun I x hx => Carrier.soundAt_exp (Carrier.soundAt_neg (Carrier.soundAt_pow (soundAt_varBox_1d hx) 2)))
    (fun I x hx => Carrier.soundAt_exp (Carrier.soundAt_neg (Carrier.soundAt_pow (soundAt_varBox_1d hx) 2)))
    (by fun_prop)
    hchk
  simpa [cert] using hres

theorem fresnel_sin_integral :
    (∫ x in (0 : ℝ)..1, Real.sin (x ^ 2)) ∈ Set.Icc (310 / 1000 : ℝ) (311 / 1000) := by
  let cells : List (Int × Int) :=
    [(0, 2097152), (2097152, 4194304), (4194304, 6291456), (6291456, 8388608),
     (8388608, 10485760), (10485760, 12582912), (12582912, 14680064), (14680064, 16777216)]
  let cert : Integral01Cert :=
    { p := 24, order := 6, cells := cells, lo := 310 / 1000, hi := 311 / 1000 }
  have hchk : checkIntegral01TaylorCert cert
      (fun I => Carrier.sin 24 18 [6] (Carrier.pow 24 [6] (Carrier.varBox 24 6 I) 2))
      (fun I => Carrier.sin 24 18 [7] (Carrier.pow 24 [7] (Carrier.varBox 24 7 I) 2)) = true := by
    decide +kernel
  have hres := checkIntegral01TaylorCert_sound
    (cert := cert)
    (f := fun x => Real.sin (x ^ 2))
    (fMid := fun I => Carrier.sin 24 18 [6] (Carrier.pow 24 [6] (Carrier.varBox 24 6 I) 2))
    (fCell := fun I => Carrier.sin 24 18 [7] (Carrier.pow 24 [7] (Carrier.varBox 24 7 I) 2))
    (fun I x hx => Carrier.soundAt_sin (Carrier.soundAt_pow (soundAt_varBox_1d hx) 2))
    (fun I x hx => Carrier.soundAt_sin (Carrier.soundAt_pow (soundAt_varBox_1d hx) 2))
    (by fun_prop)
    hchk
  simpa [cert] using hres

private theorem hasDerivAt_integral_exp_mul (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x))
      (∫ x in (0 : ℝ)..1, x * Real.exp (t₀ * x)) t₀ := by
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun t x => Real.exp (t * x))
    (F' := fun t x => x * Real.exp (t * x))
    (x₀ := t₀) (s := Metric.ball t₀ 1) (a := 0) (b := 1)
    (bound := fun _ => Real.exp (|t₀| + 1))
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Filter.Eventually.of_forall fun t =>
      (by fun_prop : Continuous fun x => Real.exp (t * x)).aestronglyMeasurable)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (by fun_prop : Continuous fun x => x * Real.exp (t₀ * x)).aestronglyMeasurable
    (by
      filter_upwards with x hx t ht
      rw [Set.uIoc_of_le zero_le_one] at hx
      have ht_abs : |t| ≤ |t₀| + 1 := by
        have hd : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t t₀]
      have htx : t * x ≤ |t₀| + 1 := by
        calc t * x ≤ |t * x| := le_abs_self _
          _ = |t| * |x| := abs_mul t x
          _ = |t| * x := by rw [abs_of_pos hx.1]
          _ ≤ (|t₀| + 1) * 1 := mul_le_mul ht_abs hx.2 hx.1.le (by positivity)
          _ = |t₀| + 1 := mul_one _
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hx.1 (Real.exp_pos _))]
      calc x * Real.exp (t * x) ≤ 1 * Real.exp (t * x) :=
            mul_le_mul_of_nonneg_right hx.2 (Real.exp_pos _).le
        _ = Real.exp (t * x) := one_mul _
        _ ≤ Real.exp (|t₀| + 1) := Real.exp_le_exp.mpr htx)
    intervalIntegrable_const
    (by
      filter_upwards with x _ t _
      have hd := ((hasDerivAt_id t).mul_const x).exp
      simpa [mul_comm] using hd)
  exact h.2

private theorem iteratedDeriv_two_integral_exp_mul :
    iteratedDeriv 2 (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1 =
      ∫ x in (0 : ℝ)..1, x ^ 2 * Real.exp x := by
  have h1 : deriv (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) =
      fun t => ∫ x in (0 : ℝ)..1, x * Real.exp (t * x) := by
    funext t
    exact (hasDerivAt_integral_exp_mul t).deriv
  have h2 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun t x => x * Real.exp (t * x))
    (F' := fun t x => x ^ 2 * Real.exp (t * x))
    (x₀ := (1 : ℝ)) (s := Metric.ball (1 : ℝ) 1) (a := 0) (b := 1)
    (bound := fun _ => Real.exp 2)
    (Metric.ball_mem_nhds (1 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun t =>
      (by fun_prop : Continuous fun x => x * Real.exp (t * x)).aestronglyMeasurable)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (by fun_prop : Continuous fun x => x ^ 2 * Real.exp (1 * x)).aestronglyMeasurable
    (by
      filter_upwards with x hx t ht
      rw [Set.uIoc_of_le zero_le_one] at hx
      have ht_le : t ≤ 2 := by
        have hd : |t - 1| < 1 := by simpa [Real.dist_eq] using ht
        linarith [(abs_lt.mp hd).2]
      have htx : t * x ≤ 2 := by nlinarith [hx.1, hx.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)]
      calc x ^ 2 * Real.exp (t * x) ≤ 1 * Real.exp (t * x) :=
            mul_le_mul_of_nonneg_right (by nlinarith [hx.1, hx.2]) (Real.exp_pos _).le
        _ = Real.exp (t * x) := one_mul _
        _ ≤ Real.exp 2 := Real.exp_le_exp.mpr htx)
    intervalIntegrable_const
    (by
      filter_upwards with x _ t _
      have hd := (((hasDerivAt_id t).mul_const x).exp).const_mul x
      simpa [sq, mul_assoc, mul_left_comm, mul_comm] using hd)
  have hderiv2 : deriv (fun t => ∫ x in (0 : ℝ)..1, x * Real.exp (t * x)) 1 =
      ∫ x in (0 : ℝ)..1, x ^ 2 * Real.exp x := by
    simpa using h2.2.deriv
  rw [iteratedDeriv_succ', iteratedDeriv_one, h1, hderiv2]

theorem second_deriv_parametric_integral :
    iteratedDeriv 2 (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1 ∈
      Set.Icc (718 / 1000 : ℝ) (719 / 1000) := by
  rw [iteratedDeriv_two_integral_exp_mul]
  let cells : List (Int × Int) :=
    [(0, 2097152), (2097152, 4194304), (4194304, 6291456), (6291456, 8388608),
     (8388608, 10485760), (10485760, 12582912), (12582912, 14680064), (14680064, 16777216)]
  let cert : Integral01Cert :=
    { p := 24, order := 6, cells := cells, lo := 718 / 1000, hi := 719 / 1000 }
  have hchk : checkIntegral01TaylorCert cert
      (fun I => let x := Carrier.varBox 24 6 I
        Carrier.mul 24 [6] (Carrier.pow 24 [6] x 2) (Carrier.exp 24 18 [6] x))
      (fun I => let x := Carrier.varBox 24 7 I
        Carrier.mul 24 [7] (Carrier.pow 24 [7] x 2) (Carrier.exp 24 18 [7] x)) = true := by
    decide +kernel
  have hres := checkIntegral01TaylorCert_sound
    (cert := cert)
    (f := fun x => x ^ 2 * Real.exp x)
    (fMid := fun I => let x := Carrier.varBox 24 6 I
      Carrier.mul 24 [6] (Carrier.pow 24 [6] x 2) (Carrier.exp 24 18 [6] x))
    (fCell := fun I => let x := Carrier.varBox 24 7 I
      Carrier.mul 24 [7] (Carrier.pow 24 [7] x 2) (Carrier.exp 24 18 [7] x))
    (fun I x hx => Carrier.soundAt_mul (Carrier.soundAt_pow (soundAt_varBox_1d hx) 2)
      (Carrier.soundAt_exp (soundAt_varBox_1d hx)))
    (fun I x hx => Carrier.soundAt_mul (Carrier.soundAt_pow (soundAt_varBox_1d hx) 2)
      (Carrier.soundAt_exp (soundAt_varBox_1d hx)))
    (by fun_prop)
    hchk
  simpa [cert] using hres

/-- Direct `Smooth.Integral.soundAt_integral01Carrier` + `Carrier.extractDeriv` certification
    of the parametric second derivative without manual differentiation under the integral sign. -/
theorem second_deriv_parametric_integral_carrier :
    iteratedDeriv 2 (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1 ∈
      Set.Icc (69 / 100 : ℝ) (75 / 100) := by
  let fC : SInterval → Carrier [2] := fun I =>
    Carrier.exp 16 12 [2]
      (Carrier.mul 16 [2] (Carrier.varBox 16 2 (SInterval.ofInt 16 1)) (Carrier.ofSInterval [2] I))
  have hchk : checkRealBound 16
      (Carrier.extractDeriv 16 2 (Smooth.Integral.integral01Carrier 16 6 [2] fC))
      (69 / 100) (75 / 100) = true := by
    decide +kernel
  have hsound : SoundAt 16 [2] (Smooth.Integral.integral01Carrier 16 6 [2] fC) (1, Unit.unit)
      (fun y => ∫ x in (0 : ℝ)..1, Real.exp (y.1 * x)) := by
    refine Smooth.Integral.soundAt_integral01Carrier (s := [2]) (y₀ := (1, Unit.unit))
      (f := fun q => Real.exp (q.2.1 * q.1)) (fC := fC) ?_ ?_
    · intro I x hx
      exact Carrier.soundAt_exp
        (Carrier.soundAt_mul (Carrier.soundAt_varBox 2 (by simpa using SInterval.mem_ofInt 16 1))
          (Carrier.soundAt_ofSInterval (s := [2]) hx ((1 : ℝ), Unit.unit)))
    · exact Smooth.Integral.paramSmoothOn_of_contDiff (by fun_prop)
  have hderiv := Carrier.soundAt_extractDeriv hsound
  have hmem := mem_Icc_of_checkRealBound hchk hderiv
  simpa using hmem

/-! ### Tier 5: Optimization, Root-Finding & Implicit Differentiation -/

theorem max_sin_sub_sq :
    sSup ((fun x => Real.sin (2 * x) - x ^ 2) '' Set.Icc (0 : ℝ) 1) ∈
      Set.Icc (592 / 1000 : ℝ) (593 / 1000) := by
  let fI : SInterval → SInterval := fun I =>
    SInterval.sub (SInterval.sin 13 13 (SInterval.mul 13 (SInterval.ofInt 13 2) I))
      (SInterval.pow 13 I 2)
  let cert : Max01Cert :=
    { p := 13
      cells :=
        [(0, 2048), (2048, 2560), (2560, 2816), (2816, 3072), (3072, 3200), (3200, 3328),
         (3328, 3456), (3456, 3520), (3520, 3584), (3584, 3648), (3648, 3712), (3712, 3744),
         (3744, 3776), (3776, 3808), (3808, 3840), (3840, 3872), (3872, 3888), (3888, 3904),
         (3904, 3920), (3920, 3936), (3936, 3952), (3952, 3968), (3968, 3984), (3984, 3992),
         (3992, 4000), (4000, 4008), (4008, 4016), (4016, 4024), (4024, 4032), (4032, 4040),
         (4040, 4048), (4048, 4056), (4056, 4064), (4064, 4072), (4072, 4080), (4080, 4088),
         (4088, 4092), (4092, 4096), (4096, 4100), (4100, 4104), (4104, 4108), (4108, 4112),
         (4112, 4116), (4116, 4120), (4120, 4124), (4124, 4128), (4128, 4132), (4132, 4136),
         (4136, 4140), (4140, 4144), (4144, 4148), (4148, 4152), (4152, 4156), (4156, 4160),
         (4160, 4164), (4164, 4168), (4168, 4172), (4172, 4176), (4176, 4180), (4180, 4184),
         (4184, 4188), (4188, 4192), (4192, 4196), (4196, 4200), (4200, 4204), (4204, 4208),
         (4208, 4212), (4212, 4216), (4216, 4218), (4218, 4220), (4220, 4222), (4222, 4224),
         (4224, 4228), (4228, 4232), (4232, 4236), (4236, 4240), (4240, 4244), (4244, 4248),
         (4248, 4252), (4252, 4256), (4256, 4260), (4260, 4264), (4264, 4268), (4268, 4272),
         (4272, 4276), (4276, 4280), (4280, 4284), (4284, 4288), (4288, 4292), (4292, 4296),
         (4296, 4300), (4300, 4304), (4304, 4308), (4308, 4312), (4312, 4316), (4316, 4320),
         (4320, 4324), (4324, 4328), (4328, 4332), (4332, 4336), (4336, 4340), (4340, 4344),
         (4344, 4348), (4348, 4352), (4352, 4360), (4360, 4368), (4368, 4376), (4376, 4384),
         (4384, 4392), (4392, 4400), (4400, 4408), (4408, 4416), (4416, 4424), (4424, 4432),
         (4432, 4440), (4440, 4448), (4448, 4464), (4464, 4480), (4480, 4496), (4496, 4512),
         (4512, 4528), (4528, 4544), (4544, 4560), (4560, 4576), (4576, 4608), (4608, 4640),
         (4640, 4672), (4672, 4704), (4704, 4736), (4736, 4800), (4800, 4864), (4864, 4928),
         (4928, 4992), (4992, 5120), (5120, 5248), (5248, 5376), (5376, 5632), (5632, 6144),
         (6144, 8192)]
      witness := 4218
      lo := 592 / 1000
      hi := 593 / 1000 }
  have hchk : checkMax01Cert cert fI = true := by
    decide +kernel
  have hres := checkMax01Cert_sound
    (cert := cert) (f := fun x => Real.sin (2 * x) - x ^ 2) (fI := fI)
    (fun I x hx => SInterval.mem_sub
      (SInterval.mem_sin (SInterval.mem_mul (by simpa using SInterval.mem_ofInt 13 2) hx))
      (SInterval.mem_pow hx 2))
    hchk
  simpa [cert] using hres

private def dottieFI : SInterval → SInterval := fun I => SInterval.sub (SInterval.cos 20 12 I) I
private def dottieDfI : SInterval → SInterval := fun I =>
  SInterval.sub (SInterval.neg (SInterval.sin 20 12 I)) (SInterval.ofInt 20 1)
private def dottieCertTight : Root01Cert := ⟨20, (774985, 774988), []⟩
private def dottieCertWide : Root01Cert := ⟨20, (774980, 774995), []⟩

private theorem dottie_chkTight :
    checkCutRootCert dottieCertTight dottieFI dottieDfI = true := by
  decide +kernel

private theorem dottie_chkWide :
    checkCutRootCert dottieCertWide dottieFI dottieDfI = true := by
  decide +kernel

private theorem dottie_hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem 20 x I →
    SInterval.mem 20 (Real.cos x - x) (dottieFI I) :=
  fun _ _ hx => SInterval.mem_sub (SInterval.mem_cos hx) hx

private theorem dottie_hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem 20 x I →
    SInterval.mem 20 (deriv (fun t : ℝ => Real.cos t - t) x) (dottieDfI I) := fun _ x hx => by
  have hd : deriv (fun t : ℝ => Real.cos t - t) x = -Real.sin x - 1 :=
    ((Real.hasDerivAt_cos x).sub (hasDerivAt_id x)).deriv
  rw [hd]
  exact SInterval.mem_sub (SInterval.mem_neg (SInterval.mem_sin hx))
    (by simpa using SInterval.mem_ofInt 20 1)

private theorem dottie_tight :
    ∃ r, r ∈ Set.Icc (BinaryGrid.value 20 774985) (BinaryGrid.value 20 774988) ∧
      Real.cos r - r = 0 := by
  have hc : ContinuousOn (fun x : ℝ => Real.cos x - x)
      (Set.Icc (BinaryGrid.value 20 774985) (BinaryGrid.value 20 774988)) :=
    Real.continuous_cos.continuousOn.sub continuousOn_id
  have hd : DifferentiableOn ℝ (fun x : ℝ => Real.cos x - x)
      (Set.Ioo (BinaryGrid.value 20 774985) (BinaryGrid.value 20 774988)) :=
    Real.differentiable_cos.differentiableOn.sub differentiableOn_id
  obtain ⟨r, hr, _⟩ := checkCutRootCert_sound
    (cert := dottieCertTight) (f := fun x : ℝ => Real.cos x - x) (fI := dottieFI) (dfI := dottieDfI)
    dottie_hfI dottie_hdfI hc hd dottie_chkTight
  exact ⟨r, hr⟩

private theorem dottie_wide :
    ∀ r y, r ∈ Set.Icc (BinaryGrid.value 20 774980) (BinaryGrid.value 20 774995) →
      Real.cos r - r = 0 →
      y ∈ Set.Icc (BinaryGrid.value 20 774980) (BinaryGrid.value 20 774995) →
      Real.cos y - y = 0 → y = r := by
  have hc : ContinuousOn (fun x : ℝ => Real.cos x - x)
      (Set.Icc (BinaryGrid.value 20 774980) (BinaryGrid.value 20 774995)) :=
    Real.continuous_cos.continuousOn.sub continuousOn_id
  have hd : DifferentiableOn ℝ (fun x : ℝ => Real.cos x - x)
      (Set.Ioo (BinaryGrid.value 20 774980) (BinaryGrid.value 20 774995)) :=
    Real.differentiable_cos.differentiableOn.sub differentiableOn_id
  obtain ⟨z, _, hz_uniq⟩ := checkCutRootCert_sound
    (cert := dottieCertWide) (f := fun x : ℝ => Real.cos x - x) (fI := dottieFI) (dfI := dottieDfI)
    dottie_hfI dottie_hdfI hc hd dottie_chkWide
  intro r y hr hr0 hy hy0
  exact (hz_uniq y ⟨hy, hy0⟩).trans (hz_uniq r ⟨hr, hr0⟩).symm

private theorem dottie_hsc : (BinaryGrid.scale 20 : ℝ) = (1048576 : ℝ) := by
  exact_mod_cast (by decide +kernel : BinaryGrid.scale 20 = (1048576 : ℤ))

private theorem dottie_subTight :
    Set.Icc (BinaryGrid.value 20 774985) (BinaryGrid.value 20 774988) ⊆
      Set.Icc (73908 / 100000 : ℝ) (73909 / 100000) := by
  apply Set.Icc_subset_Icc <;> norm_num [BinaryGrid.value, dottie_hsc]

private theorem dottie_subWide :
    Set.Icc (73908 / 100000 : ℝ) (73909 / 100000) ⊆
      Set.Icc (BinaryGrid.value 20 774980) (BinaryGrid.value 20 774995) := by
  apply Set.Icc_subset_Icc <;> norm_num [BinaryGrid.value, dottie_hsc]

theorem dottie_number :
    ∃! r ∈ Set.Icc (73908 / 100000 : ℝ) (73909 / 100000), Real.cos r = r := by
  obtain ⟨r, hr_mem, hr0⟩ := dottie_tight
  refine ⟨r, ⟨dottie_subTight hr_mem, sub_eq_zero.mp hr0⟩, ?_⟩
  intro y ⟨hy_mem, hy_eq⟩
  exact dottie_wide r y (dottie_subWide (dottie_subTight hr_mem)) hr0
    (dottie_subWide hy_mem) (sub_eq_zero.mpr hy_eq)

theorem first_root_cos5 :
    sInf { x ∈ Set.Icc (0 : ℝ) 1 | Real.cos (5 * x) ≤ 0 } ∈
      Set.Icc (314 / 1000 : ℝ) (315 / 1000) := by
  let cert : Root01Cert :=
    { p := 14, bracket := (5145, 5150), prefixCells := [(0, 4096), (4096, 5120), (5120, 5145)] }
  let fI : SInterval → SInterval := fun I =>
    SInterval.cos 14 12 (SInterval.mul 14 (SInterval.ofInt 14 5) I)
  have hchk : checkFirstRootCert cert fI = true := by decide +kernel
  have hres := checkFirstRootCert_sound
    (cert := cert) (f := fun x => Real.cos (5 * x)) (fI := fI)
    (fun I x hx => SInterval.mem_cos
      (SInterval.mem_mul (by simpa using SInterval.mem_ofInt 14 5) hx))
    (by fun_prop)
    hchk
  have hbr := hres.2.1
  have hmem : SInterval.mem 14 (sInf { x ∈ Set.Icc (0 : ℝ) 1 | Real.cos (5 * x) ≤ 0 })
      ⟨.finite cert.bracket.1, .finite cert.bracket.2⟩ :=
    ⟨by simpa only [cert, EBound.toEReal_finite, EReal.coe_le_coe_iff] using hbr.1,
     by simpa only [cert, EBound.toEReal_finite, EReal.coe_le_coe_iff] using hbr.2⟩
  have hchkB : checkRealBound 14 ⟨.finite cert.bracket.1, .finite cert.bracket.2⟩
      (314 / 1000) (315 / 1000) = true := by decide +kernel
  simpa using mem_Icc_of_checkRealBound hchkB hmem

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
  have hchk : checkGaussianMomentCert ⟨8, 5, 2999 / 1000, 3001 / 1000⟩
      (fun I => Carrier.pow (8 + 32) [5] (Carrier.varBox (8 + 32) 5 I) 4) = true := by
    decide +kernel
  have hres := (checkGaussianMomentCert_sound
    (cert := ⟨8, 5, 2999 / 1000, 3001 / 1000⟩) (f := fun x : ℝ => x ^ 4)
    (fun I x hx => Carrier.soundAt_pow (soundAt_varBox_1d hx) 4) hchk).2
  simpa using hres

theorem gaussian_cos_expectation :
    (∫ x : ℝ, Real.cos x ∂(ProbabilityTheory.gaussianReal 0 1)) ∈
      Set.Icc (606 / 1000 : ℝ) (607 / 1000) := by
  have hchk : checkGaussianIntCert ⟨12, 6, 4, 4, 606 / 1000, 607 / 1000⟩
      (fun d x => Carrier.cos (12 + 32) 18 [d] x) = true := by
    decide +kernel
  have hres := (checkGaussianIntCert_sound
    (cert := ⟨12, 6, 4, 4, 606 / 1000, 607 / 1000⟩) (f := Real.cos)
    (fun d I x hx => Carrier.soundAt_cos (soundAt_varBox_1d hx)) hchk).2
  simpa using hres

theorem poisson_inv_expectation :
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

/-! #### 6(a). `mHausdorffDist` between `[0, 1]` and `[1/2, 2]` -/

def mHausdorffExample : Term [] smooth_ty[ R ] := smooth[
  mHausdorffDist mUnitInterval (mInterval (1 / 2) 2)
]

private def mHausdorffReduced : Term [] smooth_ty[ R ] := smooth[
  max (max01 (fun x => -(max01 (fun t => -(abs (x - (1 / 2 + (2 - 1 / 2) * t)))))))
      (max01 (fun t => -(max01 (fun x => -(abs (x - (1 / 2 + (2 - 1 / 2) * t)))))))
]

private theorem denote_mHausdorffExample_eq :
    mHausdorffExample.denote .nil = mHausdorffReduced.denote .nil := by
  simp only [mHausdorffExample, mHausdorffReduced, mHausdorffDist, mHausdorffDistBy,
    mUnitInterval, mInterval, SmoothMetric.dist, Term.denote, UnaryOp.denote, BinaryOp.denote,
    DenoteEnv.lookup]

private theorem termRegular_mHausdorffReduced (cfg : EvalConfig) :
    TermRegular cfg [] mHausdorffReduced (fun _ => .nil) := by
  apply Smooth.Tactic.termRegular_closed_of_with
  constructor
  · constructor
    · intro ext y₀ varg argDen _ _
      dsimp only [TermRegularWith]
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _
        simp only [and_self]
      · simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
        fun_prop
    · simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
      refine ContinuousOn.neg ?_
      apply Smooth.Tactic.continuousOn_sSup01_param
      fun_prop
  · constructor
    · intro ext y₀ varg argDen _ _
      dsimp only [TermRegularWith]
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _
        simp only [and_self]
      · simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
        fun_prop
    · simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
      refine ContinuousOn.neg ?_
      apply Smooth.Tactic.continuousOn_sSup01_param
      fun_prop

theorem hausdorff_unit_shifted_bounds :
    mHausdorffExample.denote .nil ∈ Set.Icc (9 / 10 : ℝ) (11 / 10) := by
  let cfg : EvalConfig := { prec := 16, optSteps := 2 }
  have hchk : checkClosedBound cfg mHausdorffReduced (9 / 10) (11 / 10) = true := by
    decide +kernel
  have hmem := eval_sound cfg [] mHausdorffReduced Unit.unit .nil (fun _ => .nil) (EnvSound.nil _)
    (termRegular_mHausdorffReduced cfg)
  rw [denote_mHausdorffExample_eq]
  simpa using Smooth.Cert.mem_Icc_of_checkRealBound hchk hmem

/-! #### 6(b). `Smooth.Lang.Stdlib` DSL Showcase (`sinExpThirdDeriv`, `normalMeanExample`, `unitCircleDist`) -/

theorem sin_exp_third_deriv_dsl :
    sinExpThirdDeriv.denote .nil ∈ Set.Icc (-2525 / 1000 : ℝ) (-2524 / 1000) := by
  let cfg : EvalConfig := { prec := 24 }
  have hchk : checkClosedBound cfg sinExpThirdDeriv (-2525 / 1000) (-2524 / 1000) = true := by
    decide +kernel
  have hmem := eval_sound_pure cfg [] sinExpThirdDeriv (by decide) Unit.unit .nil (fun _ => .nil)
    (EnvSound.nil _)
  simpa using Smooth.Cert.mem_Icc_of_checkRealBound hchk hmem

theorem normal_mean_dsl :
    normalMeanExample.denote .nil ∈ Set.Icc (24 / 10 : ℝ) (26 / 10) := by
  let cfg : EvalConfig := { prec := 16 }
  have hchk : checkClosedBound cfg normalMeanExample (24 / 10) (26 / 10) = true := by
    decide +kernel
  have hmem := eval_sound_pure cfg [] normalMeanExample (by decide) Unit.unit .nil (fun _ => .nil)
    (EnvSound.nil _)
  simpa using Smooth.Cert.mem_Icc_of_checkRealBound hchk hmem

def unitCircleDistExample : Term [] smooth_ty[ R ] := smooth[
  unitCircleDist (0.6, 0.8)
]

private def unitCircleDistReduced : Term [] smooth_ty[ R ] := smooth[
  -(max01 (fun t => -(sqrt ((cos (2 * pi * t) - 0.6) ^ 2 + (sin (2 * pi * t) - 0.8) ^ 2))))
]

theorem unit_circle_dist_dsl :
    unitCircleDistExample.denote .nil ∈ Set.Icc (0 : ℝ) (1 / 100) := by
  let cfg : EvalConfig := { prec := 16, optSteps := 8 }
  have hchk : checkClosedBound cfg unitCircleDistExample 0 (1 / 100) = true := by
    decide +kernel
  have heq_eval : evalClosed cfg unitCircleDistExample = evalClosed cfg unitCircleDistReduced := by
    decide +kernel
  have hden : unitCircleDistExample.denote .nil = unitCircleDistReduced.denote .nil := by
    dsimp only [unitCircleDistExample, unitCircleDistReduced, unitCircleDist, unitCircle,
      mDist, mDistBy, mMap, mUnitInterval, SmoothMetric.dist, SmoothMetric.sqDist]
    simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
    simp only [denote_wkClosed]
    simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
    simp only [denote_wkClosed]
    simp only [Term.denote, BinaryOp.denote, DenoteEnv.lookup]
  have hreg : TermRegular cfg [] unitCircleDistReduced (fun _ => .nil) := by
    apply Smooth.Tactic.termRegular_closed_of_with
    constructor
    · apply termRegularWith_of_isPureTerm
      decide
    · simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
      fun_prop
  have hmem := eval_sound cfg [] unitCircleDistReduced Unit.unit .nil (fun _ => .nil) (EnvSound.nil _) hreg
  have hmem' : SInterval.mem cfg.prec (unitCircleDistExample.denote .nil)
      (evalClosed cfg unitCircleDistExample) := by
    rw [hden, heq_eval]
    exact hmem
  simpa using Smooth.Cert.mem_Icc_of_checkRealBound hchk hmem'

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

private def raytraceCircleReduced : Term [] smooth_ty[ R ] := smooth[
  let tStar := firstRoot (fun t => (t * 1 - 1) ^ 2 + (t * 0 - (-0.75)) ^ 2 - 1);
  let nx := deriv (fun z => (z - 1) ^ 2 + (tStar * 0 - (-0.75)) ^ 2 - 1) (tStar * 1);
  let ny := deriv (fun z => (tStar * 1 - 1) ^ 2 + (z - (-0.75)) ^ 2 - 1) (tStar * 0);
  let nScale := 1 / sqrt (nx ^ 2 + ny ^ 2);
  let lScale := 1 / sqrt ((1 - tStar * 1) ^ 2 + (1 - tStar * 0) ^ 2);
  max 0 ((nScale * nx) * (lScale * (1 - tStar * 1)) + (nScale * ny) * (lScale * (1 - tStar * 0))) /
    (((tStar * 1) ^ 2 + (tStar * 0) ^ 2) * ((1 - tStar * 1) ^ 2 + (1 - tStar * 0) ^ 2))
]

private theorem raytrace_chk :
    checkClosedBound { prec := 20, rootSteps := 20 } raytraceScene (158 / 100) (159 / 100) = true := by
  decide +kernel

private theorem raytrace_eq_eval :
    evalClosed { prec := 20, rootSteps := 20 } raytraceScene =
      evalClosed { prec := 20, rootSteps := 20 } raytraceCircleReduced := by
  decide +kernel

theorem raytrace_first_hit_bounds :
    raytraceScene.denote .nil ∈ Set.Icc (158 / 100 : ℝ) (159 / 100) := by
  let cfg : EvalConfig := { prec := 20, rootSteps := 20 }
  have hden : raytraceScene.denote .nil = raytraceCircleReduced.denote .nil := by
    simp only [raytraceScene, raytrace2D, circleSurface, raytraceCircleReduced,
      Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
  have hreg : TermRegular cfg [] raytraceCircleReduced (fun _ => .nil) := by
    apply Smooth.Tactic.termRegular_closed_of_with
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩
      · apply termRegularWith_of_isPureTerm
        decide
      · simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
        fun_prop
      · simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
        fun_prop
      · simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
        refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        norm_num
    · apply termRegularWith_of_isPureTerm
      decide
  have hmem := eval_sound cfg [] raytraceCircleReduced Unit.unit .nil (fun _ => .nil)
    (EnvSound.nil _) hreg
  have hmem' : SInterval.mem cfg.prec (raytraceScene.denote .nil)
      (evalClosed cfg raytraceScene) := by
    rw [hden, raytrace_eq_eval]
    exact hmem
  simpa using Smooth.Cert.mem_Icc_of_checkRealBound raytrace_chk hmem'

theorem raytrace_first_hit_tStar :
    (smooth[ firstRoot (fun t => (t - 1) ^ 2 + (-0.75) ^ 2 - 1) ] : Term [] smooth_ty[ R ]).denote .nil ∈
      Set.Icc (338 / 1000 : ℝ) (339 / 1000) := by
  let tTerm : Term [] smooth_ty[ R ] := smooth[ firstRoot (fun t => (t - 1) ^ 2 + (-0.75) ^ 2 - 1) ]
  let cfg : EvalConfig := { prec := 20, rootSteps := 20 }
  have hchk : checkClosedBound cfg tTerm (338 / 1000) (339 / 1000) = true := by
    decide +kernel
  have hreg : TermRegular cfg [] tTerm (fun _ => .nil) := by
    apply Smooth.Tactic.termRegular_closed_of_with
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply termRegularWith_of_isPureTerm
      decide
    · simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
      fun_prop
    · simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
      fun_prop
    · simp only [Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      norm_num
  have hmem := eval_sound cfg [] tTerm Unit.unit .nil (fun _ => .nil) (EnvSound.nil _) hreg
  simpa using Smooth.Cert.mem_Icc_of_checkRealBound hchk hmem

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
    ``Smooth.Examples.second_deriv_parametric_integral_carrier,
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
    ``Smooth.Examples.raytrace_first_hit_tStar
  ]

#check_showcase_axioms

end AxiomCheck

end Smooth.Examples
