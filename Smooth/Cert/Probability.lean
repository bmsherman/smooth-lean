module

public import Smooth.Primitives.Probability
public import Smooth.Cert.Basic
meta import Lean

@[expose] public section

/-!
# Reflective Kernel-Checked Probability & Special-Function Certificates (`Smooth.Cert.Probability`)

Provides compact, kernel-friendly certificate structures (`deriving DecidableEq, Repr`),
one-pass computable `Bool` checkers, and full Mathlib `ℝ` soundness theorems wrapping
`Smooth.Primitives.Probability`:

- `ErfBoundCert` (`erfPoint` / `erfReal`)
- `GammaFnBoundCert` (`gammaPoint` / `Real.Gamma`)
- `GaussianMomentCert` (exact polynomial fast path for `gaussianReal 0 1`)
- `GaussianIntCert` (`gaussianIntegralWith` + `Integrable` certification)
- `PoissonExpCert` (`poissonExpectationWith` + `Summable` certification)
- `GammaExpCert` (`gammaExpectationWith` + `IntegrableOn` certification)
-/

namespace Smooth.Cert

open Smooth
open Smooth.Probability
open FloatLib.Numerics.Interval
open FloatLib.Numerics.Kernel
open MeasureTheory

/-! ### Measure & Interval Helpers -/

private theorem nonneg_of_isNonneg {p : Nat} {x : ℝ} {I : SInterval}
    (hnn : I.lo.isNonneg = true) (hx : SInterval.mem p x I) : 0 ≤ x := by
  cases hlo : I.lo with
  | negInf => simp [EBound.isNonneg, hlo] at hnn
  | posInf =>
      have := hx.1
      rw [hlo] at this
      simp at this
  | finite z =>
      simp only [EBound.isNonneg, hlo, decide_eq_true_eq] at hnn
      have hle := hx.1
      rw [hlo, EBound.toEReal_finite, EReal.coe_le_coe_iff] at hle
      have hz0 : 0 ≤ BinaryGrid.value p z := by
        rw [← BinaryGrid.value_zero p]
        exact (BinaryGrid.value_le_value_iff p 0 z).2 hnn
      linarith

private theorem mem_midpointInterval (p : Nat) (a b : Int) :
    SInterval.mem p ((BinaryGrid.value p a + BinaryGrid.value p b) / 2)
      (SInterval.mulPow2 (-1) (SInterval.point (a + b))) := by
  have hm := SInterval.mem_mulPow2 (p := p) (-1 : Int)
    (x := BinaryGrid.value p (a + b)) (I := SInterval.point (a + b))
    (by rw [SInterval.mem_point_iff])
  have heq : BinaryGrid.value p (a + b) * (2 : ℝ) ^ (-1 : Int) =
      (BinaryGrid.value p a + BinaryGrid.value p b) / 2 := by
    rw [BinaryGrid.value_add, show (2 : ℝ) ^ (-1 : Int) = 2⁻¹ by norm_num]
    ring
  rwa [heq] at hm

private theorem mem_cellSInterval {p : Nat} {a b : Int} {t : ℝ}
    (ht : t ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)) :
    SInterval.mem p t ⟨.finite a, .finite b⟩ :=
  ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.1,
   by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using ht.2⟩

/-- Equivalence between `Integrable f (gaussianReal 0 1)` and `Integrable (f · * gaussianPDFReal 0 1 ·) volume`. -/
theorem integrable_gaussianReal_iff_mul_pdf {f : ℝ → ℝ} :
    Integrable f (ProbabilityTheory.gaussianReal 0 1) ↔
      Integrable (fun x : ℝ => f x * ProbabilityTheory.gaussianPDFReal 0 1 x) volume := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul'
      (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
  constructor <;> intro h <;> refine h.congr (ae_of_all _ fun x => ?_)
  · simp only [ProbabilityTheory.gaussianPDF, ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x),
      smul_eq_mul, mul_comm]
  · simp only [ProbabilityTheory.gaussianPDF, ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x),
      smul_eq_mul, mul_comm]

/-! ### 1. Special-Function Point Certificates (`ErfBoundCert`, `GammaFnBoundCert`) -/

/-- Certificate for `erfReal (x : ℝ) ∈ Set.Icc (lo : ℝ) (hi : ℝ)`. -/
structure ErfBoundCert where
  p : Nat
  terms : Nat
  x : Rat
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

/-- Check an `ErfBoundCert` via `Smooth.Probability.erfPoint`. -/
def checkErfBoundCert (cert : ErfBoundCert) : Bool :=
  checkRealBound cert.p (erfPoint cert.p cert.terms cert.x) cert.lo cert.hi

theorem checkErfBoundCert_sound {cert : ErfBoundCert}
    (hchk : checkErfBoundCert cert = true) :
    erfReal (cert.x : ℝ) ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) :=
  mem_Icc_of_checkRealBound hchk (mem_erfPoint cert.p cert.terms cert.x)

/-- Kernel-friendly `Real.Gamma` enclosure on `[1, 2]` built from `Smooth.Probability`'s
    `gamma01Encl`, `gammaMidEncl`, and `gammaTailUpper`. -/
def gammaEulerOn12 (pWork n0 terms order depth rCut : Nat) (x : Rat) : SInterval :=
  let xI := SInterval.ofRat pWork x
  SInterval.add (gamma01Encl pWork n0 xI)
    (SInterval.add (gammaMidEncl pWork terms order depth rCut xI) (gammaTailUpper pWork rCut))

theorem mem_gammaEulerOn12 {pWork n0 terms order depth rCut : Nat} (hR : 1 ≤ rCut)
    {x : Rat} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    SInterval.mem pWork (Real.Gamma (x : ℝ)) (gammaEulerOn12 pWork n0 terms order depth rCut x) := by
  have hx12 : (x : ℝ) ∈ Set.Icc 1 2 := ⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩
  have hxpos : 0 < (x : ℝ) := lt_of_lt_of_le zero_lt_one hx12.1
  have h1r : (1 : ℝ) ≤ (rCut : ℝ) := by exact_mod_cast hR
  have hsplit : Real.Gamma (x : ℝ) =
      (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ ((x : ℝ) - 1)) +
      ((∫ t in Set.Ioc (1 : ℝ) (rCut : ℝ), Real.exp (-t) * t ^ ((x : ℝ) - 1)) +
       (∫ t in Set.Ioi (rCut : ℝ), Real.exp (-t) * t ^ ((x : ℝ) - 1))) := by
    rw [Real.Gamma_eq_integral hxpos]
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((x : ℝ) - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent hxpos
    have h1 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((x : ℝ) - 1)) =
        (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ ((x : ℝ) - 1)) +
        (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ ((x : ℝ) - 1)) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
    have h2 : (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ ((x : ℝ) - 1)) =
        (∫ t in Set.Ioc (1 : ℝ) (rCut : ℝ), Real.exp (-t) * t ^ ((x : ℝ) - 1)) +
        (∫ t in Set.Ioi (rCut : ℝ), Real.exp (-t) * t ^ ((x : ℝ) - 1)) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi h1r, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi
        (hint.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one)))
        (hint.mono_set (Set.Ioi_subset_Ioi (by linarith)))]
    linarith
  rw [hsplit]
  have hxW := SInterval.mem_ofRat pWork x
  exact SInterval.mem_add (mem_gamma01Encl pWork n0 hxpos hxW)
    (SInterval.mem_add
      (mem_gammaMidEncl (pWork := pWork) (terms := terms) (order := order) (depth := depth) hR hxW)
      (mem_gammaTailUpper (pWork := pWork) hR hx12))

def gammaKernelBase (p terms : Nat) (x : Rat) : SInterval :=
  let shift := 22 - p
  coarsen shift (gammaEulerOn12 (p + shift) (max terms 12) (max terms 14) 4 4 13 x)

private theorem mem_gammaKernelBase {p terms : Nat} {x : Rat} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    SInterval.mem p (Real.Gamma (x : ℝ)) (gammaKernelBase p terms x) :=
  mem_coarsen (mem_gammaEulerOn12 (by omega) hx1 hx2)

def gammaKernelAboveOne (p terms : Nat) (q : Rat) : Nat → SInterval
  | 0 => gammaKernelBase p terms q
  | fuel + 1 =>
      if q ≤ 2 then gammaKernelBase p terms q
      else SInterval.mul p (SInterval.ofRat p (q - 1))
        (gammaKernelAboveOne p terms (q - 1) fuel)

private theorem mem_gammaKernelAboveOne {p terms : Nat} :
    ∀ (fuel : Nat) {q : Rat}, 1 ≤ q → q ≤ (fuel : Rat) + 2 →
      SInterval.mem p (Real.Gamma (q : ℝ)) (gammaKernelAboveOne p terms q fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro q h1 h2
      simp only [Nat.cast_zero, zero_add] at h2
      simpa [gammaKernelAboveOne] using mem_gammaKernelBase h1 h2
  | succ fuel ih =>
      intro q h1 h2
      unfold gammaKernelAboveOne
      by_cases hq2 : q ≤ 2
      · simp only [hq2, ↓reduceIte]
        exact mem_gammaKernelBase h1 hq2
      · simp only [hq2, ↓reduceIte]
        have hqgt2 : 2 < q := lt_of_not_ge hq2
        have hq1_ge : 1 ≤ q - 1 := by linarith
        have hq1_le : q - 1 ≤ (fuel : Rat) + 2 := by push_cast at h2 ⊢; linarith
        have hrec := ih hq1_ge hq1_le
        have hm := SInterval.mem_mul
          (by have h := SInterval.mem_ofRat p (q - 1); push_cast at h; exact h) hrec
        push_cast at hm
        have hne : (q : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by linarith : (1 : ℚ) < q)
          linarith
        have heq : ((q : ℝ) - 1) * Real.Gamma ((q : ℝ) - 1) = Real.Gamma (q : ℝ) := by
          have hadd := Real.Gamma_add_one hne
          simpa [sub_add_cancel] using hadd.symm
        rwa [heq] at hm

/-- Kernel-friendly `Real.Gamma` enclosure on `(0, ∞)` using `gammaEulerOn12` for `p ≤ 16`
    and `Smooth.Probability.gammaPoint` for higher precisions. -/
def gammaKernelPoint (p terms : Nat) (x : Rat) : SInterval :=
  if 16 < p then gammaPoint p terms x
  else if x ≤ 0 then SInterval.realLine
  else if x < 1 then
    SInterval.div p (gammaKernelBase p terms (x + 1)) (SInterval.ofRat p x)
  else
    gammaKernelAboveOne p terms x ⌈x⌉.toNat

theorem mem_gammaKernelPoint (p terms : Nat) (x : Rat) :
    SInterval.mem p (Real.Gamma (x : ℝ)) (gammaKernelPoint p terms x) := by
  unfold gammaKernelPoint
  by_cases hp : 16 < p
  · simp only [hp, ↓reduceIte]
    exact mem_gammaPoint p terms x
  · simp only [hp, ↓reduceIte]
    by_cases hx0 : x ≤ 0
    · simp only [hx0, ↓reduceIte]
      exact SInterval.mem_realLine p _
    · simp only [hx0, ↓reduceIte]
      have hxpos : 0 < x := lt_of_not_ge hx0
      have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxpos
      by_cases hx1 : x < 1
      · simp only [hx1, ↓reduceIte]
        have hg : SInterval.mem p (Real.Gamma ((x : ℝ) + 1)) (gammaKernelBase p terms (x + 1)) := by
          have hb := mem_gammaKernelBase (p := p) (terms := terms) (x := x + 1)
            (by linarith) (by linarith)
          simpa [Rat.cast_add, Rat.cast_one] using hb
        have hdiv := SInterval.mem_div hg (SInterval.mem_ofRat p x)
        rw [Real.Gamma_add_one hxr.ne', mul_div_cancel_left₀ _ hxr.ne'] at hdiv
        exact hdiv
      · simp only [hx1, ↓reduceIte]
        have hge1 : 1 ≤ x := le_of_not_gt hx1
        have hle : x ≤ (⌈x⌉.toNat : Rat) + 2 := by
          have hceil : x ≤ (⌈x⌉ : Rat) := Int.le_ceil x
          have hceil_nn : 0 ≤ ⌈x⌉ := Int.ceil_nonneg (by linarith)
          have hcast : (⌈x⌉.toNat : Rat) = (⌈x⌉ : Rat) := by
            exact_mod_cast Int.toNat_of_nonneg hceil_nn
          linarith
        exact mem_gammaKernelAboveOne ⌈x⌉.toNat hge1 hle

/-- Certificate for `Real.Gamma (x : ℝ) ∈ Set.Icc (lo : ℝ) (hi : ℝ)` on `x > 0`. -/
structure GammaFnBoundCert where
  p : Nat
  terms : Nat
  x : Rat
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

/-- Check a `GammaFnBoundCert` via `gammaKernelPoint` (wrapping `gamma01Encl`, `gammaMidEncl`,
    `gammaTailUpper`, and `gammaPoint`). -/
def checkGammaFnBoundCert (cert : GammaFnBoundCert) : Bool :=
  decide (0 < cert.x) &&
    checkRealBound cert.p (gammaKernelPoint cert.p cert.terms cert.x) cert.lo cert.hi

theorem checkGammaFnBoundCert_sound {cert : GammaFnBoundCert}
    (hchk : checkGammaFnBoundCert cert = true) :
    Real.Gamma (cert.x : ℝ) ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  simp only [checkGammaFnBoundCert, Bool.and_eq_true] at hchk
  exact mem_Icc_of_checkRealBound hchk.2 (mem_gammaKernelPoint cert.p cert.terms cert.x)

/-! ### 2. Exact Gaussian Polynomial Moment Certificate (`GaussianMomentCert`) -/

/-- Certificate for exact polynomial expectations under `N(0, 1)` (`gaussianIntegralWith` fast path). -/
structure GaussianMomentCert where
  p : Nat
  n : Nat
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

/-- Check a `GaussianMomentCert` by verifying `f^(n) ≡ 0` globally and evaluating
    `gaussianIntegralWith` on the exact-moment fast path. -/
def checkGaussianMomentCert (cert : GaussianMomentCert)
    (fJet : SInterval → Carrier [cert.n]) : Bool :=
  let pWork := cert.p + 32
  let j0 := fJet SInterval.zero
  let jGlobal := fJet SInterval.realLine
  let dN := Carrier.extractDeriv pWork cert.n jGlobal
  let v0 := Carrier.valInterval [cert.n] j0
  let fMid : Int → Int → Carrier [0] := fun _ _ => Jet.ofFn false fun _ => v0
  let fCell : Int → Int → Carrier [1] := fun _ _ =>
    Jet.ofFn false fun k => if k.1 = 0 then v0 else SInterval.realLine
  jGlobal.smooth && dN.isExactZero && (cert.n == 0 || j0.smooth) &&
    checkRealBound cert.p
      (gaussianIntegralWith cert.p cert.n 0 0 0 j0 dN fMid fCell)
      cert.lo cert.hi

theorem checkGaussianMomentCert_sound {cert : GaussianMomentCert} {f : ℝ → ℝ}
    {fJet : SInterval → Carrier [cert.n]}
    (hfJet : ∀ (I : SInterval) (x : ℝ), SInterval.mem (cert.p + 32) x I →
      SoundAt (cert.p + 32) [cert.n] (fJet I) (x, ()) (fun q => f q.1))
    (hchk : checkGaussianMomentCert cert fJet = true) :
    Integrable f (ProbabilityTheory.gaussianReal 0 1) ∧
      (∫ x : ℝ, f x ∂(ProbabilityTheory.gaussianReal 0 1)) ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  set pWork := cert.p + 32
  simp only [checkGaussianMomentCert, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hsm_glob, hz_exact⟩, hsm0⟩, hbound⟩
  let j0 := fJet SInterval.zero
  let jGlobal := fJet SInterval.realLine
  let dN := Carrier.extractDeriv pWork cert.n jGlobal
  let v0 := Carrier.valInterval [cert.n] j0
  let fMid : Int → Int → Carrier [0] := fun _ _ => Jet.ofFn false fun _ => v0
  let fCell : Int → Int → Carrier [1] := fun _ _ =>
    Jet.ofFn false fun k => if k.1 = 0 then v0 else SInterval.realLine
  have hcd : ContDiff ℝ cert.n f := contDiff_iff_contDiffAt.mpr fun x =>
    ((hfJet SInterval.realLine x (SInterval.mem_realLine pWork x)).2 hsm_glob).2.1.self_of_nhds
  have hj0 : SoundAt pWork [cert.n] j0 (0, ()) (fun q => f q.1) :=
    hfJet SInterval.zero 0 (by simp [SInterval.mem_zero_iff])
  have hv0 : SInterval.mem pWork (f 0) v0 := by
    simpa [v0] using Carrier.mem_valInterval hj0
  have hdN : ∀ x : ℝ, SInterval.mem pWork (iteratedDeriv cert.n f x) dN := fun x =>
    Carrier.soundAt_extractDeriv (hfJet SInterval.realLine x (SInterval.mem_realLine pWork x))
  have hz : ∀ t : ℝ, iteratedDeriv cert.n f t = 0 := fun t =>
    SInterval.eq_zero_of_isExactZero hz_exact (hdN t)
  have hint_pdf : Integrable (fun x : ℝ => f x * ProbabilityTheory.gaussianPDFReal 0 1 x) volume :=
    integrable_mul_gaussianPDFReal_of_iteratedDeriv_bound hcd fun t => by
      rw [hz t, abs_zero]
  have hint : Integrable f (ProbabilityTheory.gaussianReal 0 1) :=
    integrable_gaussianReal_iff_mul_pdf.mpr hint_pdf
  have hmem := mem_gaussianIntegralWith (p := cert.p) (n := cert.n) (order := 0) (depth := 0)
    (rCut := 0) (f := f) (j0 := j0) (dN := dN) (fMid := fMid) (fCell := fCell)
    hcd hj0 hdN
    (fun c hc => by
      simp only [uniformPartition, List.mem_singleton] at hc
      subst hc
      have hmid0 : (BinaryGrid.value (cert.p + 32) (-↑(0 : Nat) * BinaryGrid.scale (cert.p + 32)) +
          BinaryGrid.value (cert.p + 32) (↑(0 : Nat) * BinaryGrid.scale (cert.p + 32))) / 2 = 0 := by
        simp [BinaryGrid.value_zero]
      change SoundAt (cert.p + 32) [0] (fMid 0 0)
        ((BinaryGrid.value (cert.p + 32) (-↑(0 : Nat) * BinaryGrid.scale (cert.p + 32)) +
          BinaryGrid.value (cert.p + 32) (↑(0 : Nat) * BinaryGrid.scale (cert.p + 32))) / 2, ())
        (fun q => f q.1)
      rw [hmid0]
      refine ⟨?_, fun h => by simp [fMid, Jet.ofFn] at h⟩
      have hget : (fMid 0 0).get ⟨0, Nat.zero_lt_succ 0⟩ = v0 := rfl
      simpa only [SoundAt, hget] using hv0)
    (fun c hc x hx => by
      simp only [uniformPartition, List.mem_singleton] at hc
      subst hc
      have hlo : BinaryGrid.value (cert.p + 32) (-↑(0 : Nat) * BinaryGrid.scale (cert.p + 32)) = 0 := by
        simp [BinaryGrid.value_zero]
      have hhi : BinaryGrid.value (cert.p + 32) (↑(0 : Nat) * BinaryGrid.scale (cert.p + 32)) = 0 := by
        simp [BinaryGrid.value_zero]
      have hx0 : x = 0 := le_antisymm (hhi ▸ hx.2) (hlo ▸ hx.1)
      subst hx0
      refine ⟨?_, fun h => by simp [fCell] at h⟩
      simpa [fCell, SoundAt] using hv0)
  exact ⟨hint, mem_Icc_of_checkRealBound hbound hmem⟩

/-! ### 3. General Gaussian Expectation Certificate (`GaussianIntCert`) -/

/-- Certificate for `∫ x, f x ∂(gaussianReal 0 1) ∈ Set.Icc (lo : ℝ) (hi : ℝ)` and `Integrable`. -/
structure GaussianIntCert where
  p : Nat
  order : Nat
  radius : Nat
  depth : Nat
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

/-- Find the smallest derivative order `n < fuel + k` for which `eval n (varBox ... realLine)` is
    globally smooth and has a bounded `n`-th derivative. -/
def findGaussianBoundedOrder (pWork : Nat)
    (eval : (d : Nat) → Carrier [d] → Carrier [d]) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
      let jGlobal := eval k (Carrier.varBox pWork k SInterval.realLine)
      if jGlobal.smooth && (Carrier.extractDeriv pWork k jGlobal).isBounded then
        some k
      else
        findGaussianBoundedOrder pWork eval fuel (k + 1)

private theorem findGaussianBoundedOrder_sound {pWork : Nat}
    {eval : (d : Nat) → Carrier [d] → Carrier [d]} :
    ∀ (fuel k n : Nat),
      findGaussianBoundedOrder pWork eval fuel k = some n →
      let jGlobal := eval n (Carrier.varBox pWork n SInterval.realLine)
      jGlobal.smooth = true ∧ (Carrier.extractDeriv pWork n jGlobal).isBounded = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro k n h
      simp [findGaussianBoundedOrder] at h
  | succ fuel ih =>
      intro k n h
      unfold findGaussianBoundedOrder at h
      dsimp only at h
      split at h
      · rename_i hok
        simp only [Option.some.injEq] at h
        subst h
        simpa [Bool.and_eq_true] using hok
      · exact ih (k + 1) n h

/-- Check a `GaussianIntCert` via global derivative-tower boundedness + `gaussianIntegralWith`. -/
def checkGaussianIntCert (cert : GaussianIntCert)
    (eval : (d : Nat) → Carrier [d] → Carrier [d]) : Bool :=
  let pWork := cert.p + 32
  match findGaussianBoundedOrder pWork eval (cert.order + 1) 0 with
  | none => false
  | some n =>
      let j0 := eval n (Carrier.varBox pWork n SInterval.zero)
      let dN := Carrier.extractDeriv pWork n (eval n (Carrier.varBox pWork n SInterval.realLine))
      let fMid := fun a b => eval cert.order
        (Carrier.varBox pWork cert.order (SInterval.mulPow2 (-1) (SInterval.point (a + b))))
      let fCell := fun a b => eval (cert.order + 1)
        (Carrier.varBox pWork (cert.order + 1) ⟨.finite a, .finite b⟩)
      (n == 0 || j0.smooth) && decide (0 < cert.radius) &&
        checkRealBound cert.p
          (gaussianIntegralWith cert.p n cert.order cert.depth cert.radius j0 dN fMid fCell)
          cert.lo cert.hi

theorem checkGaussianIntCert_sound {cert : GaussianIntCert} {f : ℝ → ℝ}
    {eval : (d : Nat) → Carrier [d] → Carrier [d]}
    (heval : ∀ d (I : SInterval) (x : ℝ), SInterval.mem (cert.p + 32) x I →
      SoundAt (cert.p + 32) [d] (eval d (Carrier.varBox (cert.p + 32) d I)) (x, ()) (fun q => f q.1))
    (hchk : checkGaussianIntCert cert eval = true) :
    Integrable f (ProbabilityTheory.gaussianReal 0 1) ∧
      (∫ x : ℝ, f x ∂(ProbabilityTheory.gaussianReal 0 1)) ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  set pWork := cert.p + 32
  unfold checkGaussianIntCert at hchk
  dsimp only at hchk
  cases hord : findGaussianBoundedOrder pWork eval (cert.order + 1) 0 with
  | none =>
      rw [hord] at hchk
      simp at hchk
  | some n =>
      rw [hord] at hchk
      dsimp only at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨_, _⟩, hbound⟩
      obtain ⟨hsm, hbd⟩ := findGaussianBoundedOrder_sound (cert.order + 1) 0 n hord
      have hint_pdf : Integrable (fun x : ℝ => f x * ProbabilityTheory.gaussianPDFReal 0 1 x) volume :=
        integrable_of_gaussianIntegral heval hsm hbd
      have hint : Integrable f (ProbabilityTheory.gaussianReal 0 1) :=
        integrable_gaussianReal_iff_mul_pdf.mpr hint_pdf
      have hcd : ContDiff ℝ n f := contDiff_iff_contDiffAt.mpr fun x =>
        ((heval n SInterval.realLine x (SInterval.mem_realLine pWork x)).2 hsm).2.1.self_of_nhds
      have hj0 := heval n SInterval.zero 0 (by simp [SInterval.mem_zero_iff])
      have hdN : ∀ x : ℝ, SInterval.mem pWork (iteratedDeriv n f x)
          (Carrier.extractDeriv pWork n (eval n (Carrier.varBox pWork n SInterval.realLine))) :=
        fun x => Carrier.soundAt_extractDeriv
          (heval n SInterval.realLine x (SInterval.mem_realLine pWork x))
      have hmem := mem_gaussianIntegralWith (p := cert.p) (n := n) (order := cert.order)
        (depth := cert.depth) (rCut := cert.radius) (f := f)
        (j0 := eval n (Carrier.varBox pWork n SInterval.zero))
        (dN := Carrier.extractDeriv pWork n (eval n (Carrier.varBox pWork n SInterval.realLine)))
        (fMid := fun a b => eval cert.order
          (Carrier.varBox pWork cert.order (SInterval.mulPow2 (-1) (SInterval.point (a + b)))))
        (fCell := fun a b => eval (cert.order + 1)
          (Carrier.varBox pWork (cert.order + 1) ⟨.finite a, .finite b⟩))
        hcd hj0 hdN
        (fun c _ => heval cert.order (SInterval.mulPow2 (-1) (SInterval.point (c.1 + c.2)))
          ((BinaryGrid.value pWork c.1 + BinaryGrid.value pWork c.2) / 2)
          (mem_midpointInterval pWork c.1 c.2))
        (fun c _ t ht => heval (cert.order + 1) ⟨.finite c.1, .finite c.2⟩ t (mem_cellSInterval ht))
      exact ⟨hint, mem_Icc_of_checkRealBound hbound hmem⟩

/-! ### 4. Poisson Expectation Certificate (`PoissonExpCert`) -/

/-- Certificate for `∑' k : ℕ, exp(-lam) * lam^k / k! * f(k) ∈ Set.Icc (lo : ℝ) (hi : ℝ)`
    and `Summable`. -/
structure PoissonExpCert where
  p : Nat
  terms : Nat
  m : Nat
  lam : Rat
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

/-- Check a `PoissonExpCert` via `Smooth.Probability.poissonExpectationWith`. -/
def checkPoissonExpCert (cert : PoissonExpCert) (cI : SInterval)
    (fI : SInterval → SInterval) : Bool :=
  let pWork := cert.p + 32
  decide (0 ≤ cert.lam) && !cI.isEmpty && cI.lo.isNonneg && cI.isBounded &&
    checkRealBound cert.p
      (poissonExpectationWith cert.p cert.terms (SInterval.ofRat pWork cert.lam) cI cert.m
        (fun k => fI (SInterval.ofInt pWork k)))
      cert.lo cert.hi

theorem checkPoissonExpCert_sound {cert : PoissonExpCert} {C : ℝ} {cI : SInterval}
    {f : ℝ → ℝ} {fI : SInterval → SInterval}
    (hC : SInterval.mem (cert.p + 32) C cI)
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem (cert.p + 32) x I →
      SInterval.mem (cert.p + 32) (f x) (fI I))
    (hbound : ∀ k : ℕ, |f (k : ℝ)| ≤ C * (1 + (k : ℝ)) ^ cert.m)
    (hchk : checkPoissonExpCert cert cI fI = true) :
    Summable (fun k : ℕ =>
      Real.exp (-(cert.lam : ℝ)) * (cert.lam : ℝ) ^ k / (k.factorial : ℝ) * f (k : ℝ)) ∧
    (∑' k : ℕ,
      Real.exp (-(cert.lam : ℝ)) * (cert.lam : ℝ) ^ k / (k.factorial : ℝ) * f (k : ℝ)) ∈
      Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  set pWork := cert.p + 32
  simp only [checkPoissonExpCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hlam_q, _⟩, hc_nn_b⟩, _⟩, hreal⟩
  have hlam_nn : (0 : ℝ) ≤ (cert.lam : ℝ) := by exact_mod_cast hlam_q
  have hC_nn : 0 ≤ C := nonneg_of_isNonneg hc_nn_b hC
  have hsum : Summable (fun k : ℕ =>
      Real.exp (-(cert.lam : ℝ)) * (cert.lam : ℝ) ^ k / (k.factorial : ℝ) * f (k : ℝ)) := by
    simpa [poissonPMF] using
      summable_poisson_of_polyGrowth (lam := (cert.lam : ℝ)) (C := C) (m := cert.m)
        (f := fun k : ℕ => f (k : ℝ)) hlam_nn hC_nn hbound
  have hmem := mem_poissonExpectationWith (p := cert.p) (N := cert.terms)
    (lam := (cert.lam : ℝ)) (C := C) (lamI := SInterval.ofRat pWork cert.lam) (cI := cI)
    (m := cert.m) (f := fun k : ℕ => f (k : ℝ))
    (fI := fun k : ℕ => fI (SInterval.ofInt pWork k))
    (SInterval.mem_ofRat pWork cert.lam) hC
    (fun k => hfI (SInterval.ofInt pWork k) (k : ℝ) (by simpa using SInterval.mem_ofInt pWork (k : Int)))
    hbound
  exact ⟨hsum, mem_Icc_of_checkRealBound hreal (by simpa [poissonPMF] using hmem)⟩

/-! ### 5. Gamma Expectation Certificate (`GammaExpCert`) -/

/-- Certificate for `(Real.Gamma α)⁻¹ * ∫ x in Ioi 0, x^(α-1) * exp(-x) * f x ∈ Set.Icc lo hi`
    and `IntegrableOn`. -/
structure GammaExpCert where
  p : Nat
  terms : Nat
  radius : Nat
  depth : Nat
  alpha : Rat
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

/-- Check a `GammaExpCert` via `Smooth.Probability.gammaExpectationWith`. -/
def checkGammaExpCert (cert : GammaExpCert) (cI : SInterval) (m : Nat)
    (eval : (d : Nat) → Carrier [d] → Carrier [d]) : Bool :=
  let pWork := cert.p + 32
  let αI := SInterval.ofRat pWork cert.alpha
  let jNonneg := eval 0 (Carrier.varBox pWork 0 SInterval.nonnegRay)
  if !decide (0 < cert.alpha) || !αI.isPos || !αI.isBounded || cI.isEmpty ||
      !cI.lo.isNonneg || !cI.isBounded || !jNonneg.smooth || cert.radius == 0 then
    false
  else
    match αI.hi with
    | .finite aHi =>
        let K := ⌈BinaryGrid.toRat pWork aHi⌉.toNat + m
        let epsGrid := BinaryGrid.scale (cert.p + 29)
        let gEval := fun d (tJet : Carrier [d]) =>
          Carrier.mul pWork [d]
            (Carrier.exp pWork (SInterval.defaultTerms pWork) [d] (Carrier.neg [d] tJet))
            (eval d tJet)
        let jG0 := gEval cert.terms (Carrier.varBox pWork cert.terms SInterval.zero)
        let jGCell := gEval (cert.terms + 1)
          (Carrier.varBox pWork (cert.terms + 1) ⟨.finite 0, .finite epsGrid⟩)
        let fMid := fun a b =>
          eval cert.terms
            (Carrier.varBox pWork cert.terms (SInterval.mulPow2 (-1) (SInterval.point (a + b))))
        let fCell := fun a b =>
          eval (cert.terms + 1)
            (Carrier.varBox pWork (cert.terms + 1) ⟨.finite a, .finite b⟩)
        checkRealBound cert.p
          (gammaExpectationWith cert.p cert.terms cert.terms cert.depth cert.radius
            epsGrid αI cI m K jG0 jGCell fMid fCell)
          cert.lo cert.hi
    | _ => false

theorem checkGammaExpCert_sound {cert : GammaExpCert} {C : ℝ} {cI : SInterval} {m : Nat}
    {f : ℝ → ℝ} {eval : (d : Nat) → Carrier [d] → Carrier [d]}
    (hC : SInterval.mem (cert.p + 32) C cI)
    (heval : ∀ d (I : SInterval) (x : ℝ), SInterval.mem (cert.p + 32) x I →
      SoundAt (cert.p + 32) [d] (eval d (Carrier.varBox (cert.p + 32) d I)) (x, ()) (fun q => f q.1))
    (hbound : ∀ x ∈ Set.Ioi (0 : ℝ), |f x| ≤ C * (1 + x) ^ m)
    (hchk : checkGammaExpCert cert cI m eval = true) :
    IntegrableOn
      (fun x : ℝ => x ^ ((cert.alpha : ℝ) - 1) * Real.exp (-x) * f x) (Set.Ioi 0) ∧
    ((Real.Gamma (cert.alpha : ℝ))⁻¹ *
      ∫ x in Set.Ioi (0 : ℝ), x ^ ((cert.alpha : ℝ) - 1) * Real.exp (-x) * f x) ∈
      Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  set pWork := cert.p + 32
  set αI := SInterval.ofRat pWork cert.alpha
  unfold checkGammaExpCert at hchk
  dsimp only at hchk
  split_ifs at hchk with hbad
  have hα_pos : (0 : ℝ) < (cert.alpha : ℝ) := by
    have hq : 0 < cert.alpha := by
      by_contra hnot
      have hd : decide (0 < cert.alpha) = false := decide_eq_false hnot
      exact hbad (by simp [hd])
    exact_mod_cast hq
  have hc_nn_b : cI.lo.isNonneg = true := by
    by_contra hneg
    have hf : cI.lo.isNonneg = false := Bool.eq_false_iff.mpr hneg
    exact hbad (by simp [hf])
  have hsm_nn : (eval 0 (Carrier.varBox pWork 0 SInterval.nonnegRay)).smooth = true := by
    by_contra hneg
    have hf : (eval 0 (Carrier.varBox pWork 0 SInterval.nonnegRay)).smooth = false :=
      Bool.eq_false_iff.mpr hneg
    exact hbad (by simp [pWork, hf])
  have hαBd : αI.isBounded = true := by
    by_contra hneg
    have hf : αI.isBounded = false := Bool.eq_false_iff.mpr hneg
    exact hbad (by simp [αI, pWork, hf])
  have hC_nn : 0 ≤ C := nonneg_of_isNonneg hc_nn_b hC
  have hf_cont : ContinuousOn f (Set.Ioi 0) := fun x hx => by
    have hmem : SInterval.mem pWork x SInterval.nonnegRay := by
      constructor <;> simp [SInterval.nonnegRay, BinaryGrid.value_zero]
      exact_mod_cast (Set.mem_Ioi.mp hx).le
    have hc := ((heval 0 SInterval.nonnegRay x hmem).2 hsm_nn).1
    exact (ContinuousAt.comp (f := fun t : ℝ => ((t, ()) : DomPoint [0])) hc
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hint : IntegrableOn
      (fun x : ℝ => x ^ ((cert.alpha : ℝ) - 1) * Real.exp (-x) * f x) (Set.Ioi 0) :=
    integrableOn_gamma_of_continuousOn hα_pos hC_nn hf_cont hbound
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
      rw [hα_hi] at hchk
      dsimp only at hchk
      have hα : SInterval.mem pWork (cert.alpha : ℝ) αI := SInterval.mem_ofRat pWork cert.alpha
      have hK : (cert.alpha : ℝ) + (m : ℝ) - 1 ≤
          ((⌈BinaryGrid.toRat pWork aHi⌉.toNat + m : ℕ) : ℝ) := by
        have h1 : (cert.alpha : ℝ) ≤ BinaryGrid.value pWork aHi := by
          have h := hα.2
          rw [hα_hi, EBound.toEReal_finite, EReal.coe_le_coe_iff] at h
          exact h
        have h2 : BinaryGrid.value pWork aHi = (BinaryGrid.toRat pWork aHi : ℝ) :=
          (BinaryGrid.cast_toRat pWork aHi).symm
        have h3 : (BinaryGrid.toRat pWork aHi : ℝ) ≤ (⌈BinaryGrid.toRat pWork aHi⌉ : ℝ) := by
          exact_mod_cast Int.le_ceil (BinaryGrid.toRat pWork aHi)
        have h4 : (⌈BinaryGrid.toRat pWork aHi⌉ : ℝ) ≤ (⌈BinaryGrid.toRat pWork aHi⌉.toNat : ℝ) := by
          exact_mod_cast Int.self_le_toNat ⌈BinaryGrid.toRat pWork aHi⌉
        push_cast
        linarith
      have hmem := mem_gammaExpectationWith (p := cert.p) (n0 := cert.terms) (order := cert.terms)
        (depth := cert.depth) (rCut := cert.radius) (epsGrid := BinaryGrid.scale (cert.p + 29))
        (αI := αI) (cI := cI) (m := m) (K := ⌈BinaryGrid.toRat pWork aHi⌉.toNat + m)
        (f := f)
        (jG0 := Carrier.mul pWork [cert.terms]
          (Carrier.exp pWork (SInterval.defaultTerms pWork) [cert.terms]
            (Carrier.neg [cert.terms] (Carrier.varBox pWork cert.terms SInterval.zero)))
          (eval cert.terms (Carrier.varBox pWork cert.terms SInterval.zero)))
        (jGCell := Carrier.mul pWork [cert.terms + 1]
          (Carrier.exp pWork (SInterval.defaultTerms pWork) [cert.terms + 1]
            (Carrier.neg [cert.terms + 1]
              (Carrier.varBox pWork (cert.terms + 1) ⟨.finite 0, .finite (BinaryGrid.scale (cert.p + 29))⟩)))
          (eval (cert.terms + 1)
            (Carrier.varBox pWork (cert.terms + 1) ⟨.finite 0, .finite (BinaryGrid.scale (cert.p + 29))⟩)))
        (fMid := fun a b => eval cert.terms
          (Carrier.varBox pWork cert.terms (SInterval.mulPow2 (-1) (SInterval.point (a + b)))))
        (fCell := fun a b => eval (cert.terms + 1)
          (Carrier.varBox pWork (cert.terms + 1) ⟨.finite a, .finite b⟩))
        hα hC hK hf_cont hbound
        (by
          have hzero : SInterval.mem pWork 0 SInterval.zero := by simp [SInterval.mem_zero_iff]
          exact Carrier.soundAt_mul
            (Carrier.soundAt_exp (terms := SInterval.defaultTerms pWork)
              (Carrier.soundAt_neg (Carrier.soundAt_varBox cert.terms hzero)))
            (heval cert.terms SInterval.zero 0 hzero))
        (by
          intro x hx
          have hmemx : SInterval.mem pWork x ⟨.finite 0, .finite (BinaryGrid.scale (cert.p + 29))⟩ := by
            refine ⟨by simpa [EBound.toEReal_finite, BinaryGrid.value_zero] using hx.1,
              by simpa [EBound.toEReal_finite] using hx.2⟩
          exact Carrier.soundAt_mul
            (Carrier.soundAt_exp (terms := SInterval.defaultTerms pWork)
              (Carrier.soundAt_neg (Carrier.soundAt_varBox (cert.terms + 1) hmemx)))
            (heval (cert.terms + 1) ⟨.finite 0, .finite (BinaryGrid.scale (cert.p + 29))⟩ x hmemx))
        (fun c _ => heval cert.terms (SInterval.mulPow2 (-1) (SInterval.point (c.1 + c.2)))
          ((BinaryGrid.value pWork c.1 + BinaryGrid.value pWork c.2) / 2)
          (mem_midpointInterval pWork c.1 c.2))
        (fun c _ t ht => heval (cert.terms + 1) ⟨.finite c.1, .finite c.2⟩ t (mem_cellSInterval ht))
      exact ⟨hint, mem_Icc_of_checkRealBound hchk hmem⟩

/-! ### 6. Concrete Kernel-Verified Tier 6 Mathlib `ℝ` Theorems (`decide +kernel`) -/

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

/-! ### 7. Axiom Hygiene Verification (`Lean.collectAxioms`) -/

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
    ``Smooth.Cert.gamma_three_halves_cert
  ]

#check_prob_cert_axioms

end AxiomCheck

end Smooth.Cert
