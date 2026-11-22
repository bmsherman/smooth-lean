module

public import Smooth.Lang.Denote
public import Smooth.Lang.Elab
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Smooth Surface Language Standard Library (`Smooth.Lang.Stdlib`)

Defines higher-level calculus, compact topology (`KShape`), compact optimization & metric
distance (`Maximizer`), and probability distribution (`Integral`) combinators directly in the
`smooth[ ... ]` surface DSL without manual de Bruijn weakenings:

- Definite integration: `integral`
- Compact sets (`KShape`): `kUnitInterval`, `kInterval`, `kProduct`, `kUnion`, `kMap`,
  `kForall`, `kExists`
- Compact optimization & Hausdorff distance (`Maximizer`): `mUnitInterval`, `mInterval`,
  `mProduct`, `mUnion`, `mMap`, `SmoothMetric`, `mDistBy`, `mHausdorffDistBy`, `mDist`,
  `mHausdorffDist`
- Probability distributions (`Integral`): `uniform`, `normal`, `exponential`, `laplace`,
  `chiSquared`, `gammaDist`, `poissonDist`, `mean`, `variance`
- Elaborated examples: `derivIntegralRelu`, `sinExpThirdDeriv`, `unitCircleDist`,
  `normalMeanExample`
-/

namespace Smooth.Lang

/-! ### Definite Integration -/

/-- Definite integral `∫ x in a..b, f x` reduced to `integral01` by affine reparameterization. -/
def integral : Term [] smooth_ty[ R → R → Integral R ] := smooth[
  fun a b f => (b - a) * integral01 (fun t => f (a + (b - a) * t))
]

/-! ### Compact Sets (`KShape`) -/

/-- The compact unit interval `[0, 1]`. -/
def kUnitInterval : Term [] smooth_ty[ KShape R ] := smooth[
  fun p => forall01 p
]

/-- The compact interval `[a, b]` parameterized by affine scaling of `[0, 1]`. -/
def kInterval : Term [] smooth_ty[ R → R → KShape R ] := smooth[
  fun a b p => forall01 (fun t => p (a + (b - a) * t))
]

/-- Cartesian product `K₁ × K₂` of two compact sets. -/
def kProduct {α β : STy} : Term [] smooth_ty[ KShape α → KShape β → KShape (α × β) ] := smooth[
  fun k1 k2 p => k1 (fun x => k2 (fun y => p (x, y)))
]

/-- Union `K₁ ∪ K₂` of two compact sets. -/
def kUnion {α : STy} : Term [] smooth_ty[ KShape α → KShape α → KShape α ] := smooth[
  fun k1 k2 p => k1 p && k2 p
]

/-- Continuous image `f(K)` of a compact set `K`. -/
def kMap {α β : STy} : Term [] smooth_ty[ (α → β) → KShape α → KShape β ] := smooth[
  fun f k p => k (fun x => p (f x))
]

/-- Universal quantification `∀ x ∈ K, p x` over a compact set `K`. -/
def kForall {α : STy} : Term [] smooth_ty[ KShape α → (α → SBool) → SBool ] := smooth[
  fun k p => k p
]

/-- Existential quantification `∃ x ∈ K, p x` over a compact set `K` by De Morgan duality. -/
def kExists {α : STy} : Term [] smooth_ty[ KShape α → (α → SBool) → SBool ] := smooth[
  fun k p => !(k (fun x => !(p x)))
]

/-! ### Compact Optimization & Distances (`Maximizer`) -/

/-- Supremum functional over `[0, 1]`. -/
def mUnitInterval : Term [] smooth_ty[ Maximizer R ] := smooth[
  fun f => max01 f
]

/-- Supremum functional over `[a, b]`. -/
def mInterval : Term [] smooth_ty[ R → R → Maximizer R ] := smooth[
  fun a b f => max01 (fun t => f (a + (b - a) * t))
]

/-- Cartesian product `M₁ × M₂` of two compact optimization domains. -/
def mProduct {α β : STy} :
    Term [] smooth_ty[ Maximizer α → Maximizer β → Maximizer (α × β) ] := smooth[
  fun m1 m2 f => m1 (fun x => m2 (fun y => f (x, y)))
]

/-- Union `M₁ ∪ M₂` of two compact optimization domains. -/
def mUnion {α : STy} : Term [] smooth_ty[ Maximizer α → Maximizer α → Maximizer α ] := smooth[
  fun m1 m2 f => max (m1 f) (m2 f)
]

/-- Pushforward optimization domain `g(M)` along a continuous map `g : α → β`. -/
def mMap {α β : STy} : Term [] smooth_ty[ (α → β) → Maximizer α → Maximizer β ] := smooth[
  fun g m f => m (fun x => f (g x))
]

/-- Point-to-set distance `inf_{x ∈ M} d x y` given an explicit metric `d : α → α → R`. -/
def mDistBy {α : STy} :
    Term [] smooth_ty[ (α → α → R) → Maximizer α → α → R ] := smooth[
  fun d m y => -(m (fun x => -(d x y)))
]

/-- Hausdorff distance between two compact domains `M₁` and `M₂` under metric `d`. -/
def mHausdorffDistBy {α : STy} :
    Term [] smooth_ty[ (α → α → R) → Maximizer α → Maximizer α → R ] := smooth[
  fun d m1 m2 =>
    max (m1 (fun x => -(m2 (fun y => -(d x y)))))
        (m2 (fun y => -(m1 (fun x => -(d x y)))))
]

/-- Canonical Euclidean metric on `Smooth` real-product types. -/
class SmoothMetric (α : STy) where
  sqDist : Term [] smooth_ty[ α → α → R ]
  dist   : Term [] smooth_ty[ α → α → R ]

instance : SmoothMetric .unit where
  sqDist := smooth[ fun _ _ => 0 ]
  dist   := smooth[ fun _ _ => 0 ]

instance : SmoothMetric .real where
  sqDist := smooth[ fun x y => (x - y) ^ 2 ]
  dist   := smooth[ fun x y => abs (x - y) ]

instance {α β : STy} [SmoothMetric α] [SmoothMetric β] : SmoothMetric (.prod α β) where
  sqDist := smooth[
    fun p q => $(SmoothMetric.sqDist (α := α)) p.1 q.1 +
               $(SmoothMetric.sqDist (α := β)) p.2 q.2
  ]
  dist := smooth[
    fun p q => sqrt ($(SmoothMetric.sqDist (α := α)) p.1 q.1 +
                     $(SmoothMetric.sqDist (α := β)) p.2 q.2)
  ]

/-- Point-to-set Euclidean distance `inf_{x ∈ M} dist x y` to a compact domain `M`. -/
def mDist {α : STy} [SmoothMetric α] :
    Term [] smooth_ty[ Maximizer α → α → R ] := smooth[
  mDistBy $(SmoothMetric.dist (α := α))
]

/-- Euclidean Hausdorff distance between two compact domains `M₁` and `M₂`. -/
def mHausdorffDist {α : STy} [SmoothMetric α] :
    Term [] smooth_ty[ Maximizer α → Maximizer α → R ] := smooth[
  mHausdorffDistBy $(SmoothMetric.dist (α := α))
]

/-! ### Probability Distributions (`Integral`) & Moments -/

/-- Continuous uniform distribution on `[a, b]`. -/
def uniform : Term [] smooth_ty[ R → R → Integral R ] := smooth[
  fun a b f => integral01 (fun t => f (a + (b - a) * t))
]

/-- Normal distribution `Normal(μ, σ)` with mean `μ` and standard deviation `σ`. -/
def normal : Term [] smooth_ty[ R → R → Integral R ] := smooth[
  fun mu sigma f => gaussianIntegral (fun z => f (mu + sigma * z))
]

/-- Exponential distribution `Exp(λ)` with rate `λ > 0`. -/
def exponential : Term [] smooth_ty[ R → Integral R ] := smooth[
  fun lam f => gammaExpectation 1 (fun x => f (x / lam))
]

/-- Laplace distribution `Laplace(μ, b)` with location `μ` and scale `b > 0`. -/
def laplace : Term [] smooth_ty[ R → R → Integral R ] := smooth[
  fun mu b f => gammaExpectation 1 (fun t => 0.5 * (f (mu + b * t) + f (mu - b * t)))
]

/-- Chi-squared distribution `χ²(k)` with `k > 0` degrees of freedom (`Gamma(k/2, 1/2)`). -/
def chiSquared : Term [] smooth_ty[ R → Integral R ] := smooth[
  fun k f => gammaExpectation (k / 2) (fun x => f (2 * x))
]

/-- Gamma distribution `Gamma(α, β)` with shape `α > 0` and rate `β > 0`. -/
def gammaDist : Term [] smooth_ty[ R → R → Integral R ] := smooth[
  fun alpha beta f => gammaExpectation alpha (fun x => f (x / beta))
]

/-- Poisson distribution `Poisson(λ)` with rate `λ > 0`. -/
def poissonDist : Term [] smooth_ty[ R → Integral R ] := smooth[
  fun lam f => poissonExpectation lam f
]

/-- Expectation / mean `𝔼[X]` of a real-valued distribution `d : Integral R`. -/
def mean : Term [] smooth_ty[ Integral R → R ] := smooth[
  fun d => d (fun x => x)
]

/-- Variance `Var(X) = 𝔼[(X - 𝔼[X])²]` of a real-valued distribution `d : Integral R`. -/
def variance : Term [] smooth_ty[ Integral R → R ] := smooth[
  fun d =>
    let mu := d (fun x => x);
    d (fun x => (x - mu) ^ 2)
]

/-! ### Elaborated Examples -/

/-- Derivative of `x ↦ ∫_0^1 relu (x - t) dt` evaluated at `0.5`. -/
def derivIntegralRelu : Term [] smooth_ty[ R ] := smooth[
  deriv (fun x => integral01 (fun t => relu (x - t))) 0.5
]

/-- Third derivative of `x ↦ sin (exp x)` evaluated at `0`. -/
def sinExpThirdDeriv : Term [] smooth_ty[ R ] := smooth[
  nthDeriv 3 (fun x => sin (exp x)) 0
]

/-- Compact parameterization of the unit circle `S¹ ⊆ ℝ²` via `mMap`. -/
def unitCircle : Term [] smooth_ty[ Maximizer (R × R) ] := smooth[
  mMap (fun t => (cos (2 * pi * t), sin (2 * pi * t))) mUnitInterval
]

/-- Euclidean distance function from a point `p ∈ ℝ²` to the unit circle `S¹`. -/
def unitCircleDist : Term [] smooth_ty[ R × R → R ] := smooth[
  fun p => mDist unitCircle p
]

/-- Mean of `Normal(2.5, 1.5)` expressed via `mean` and `normal`. -/
def normalMeanExample : Term [] smooth_ty[ R ] := smooth[
  mean (normal 2.5 1.5)
]

/-! ### Elaborator & Denotation Sanity Theorems -/

theorem denote_integral (a b : ℝ) (f : ℝ → ℝ) :
    (integral.denote .nil a b f) = (b - a) * ∫ t in (0 : ℝ)..1, f (a + (b - a) * t) :=
  rfl

theorem denote_kForall_unitInterval (p : ℝ → ℝ) :
    (kForall.denote .nil (kUnitInterval.denote .nil) p) = sInf (p '' Set.Icc (0 : ℝ) 1) :=
  rfl

theorem denote_normal_eq (mu sigma : ℝ) (f : ℝ → ℝ) :
    (normal.denote .nil mu sigma f) =
      ∫ z, f (mu + sigma * z) ∂(ProbabilityTheory.gaussianReal 0 1) :=
  rfl

theorem denote_mean_eq (d : (ℝ → ℝ) → ℝ) :
    (mean.denote .nil d) = d (fun x => x) :=
  rfl

theorem denote_derivIntegralRelu_eq :
    derivIntegralRelu.denote .nil =
      _root_.deriv (fun x => ∫ t in (0 : ℝ)..1, max 0 (x - t)) (1 / 2 : ℝ) := by
  simp only [derivIntegralRelu, Term.denote, UnaryOp.denote, BinaryOp.denote, DenoteEnv.lookup]
  norm_num

theorem denote_sinExpThirdDeriv_eq :
    sinExpThirdDeriv.denote .nil =
      _root_.iteratedDeriv 3 (fun x => Real.sin (Real.exp x)) 0 := by
  simp only [sinExpThirdDeriv, Term.denote, UnaryOp.denote, DenoteEnv.lookup]
  norm_num

theorem denote_normalMeanExample_eq :
    normalMeanExample.denote .nil =
      ∫ z, ((5 / 2 : ℝ) + (3 / 2 : ℝ) * z) ∂(ProbabilityTheory.gaussianReal 0 1) := by
  simp only [normalMeanExample, normal, mean, Term.denote, BinaryOp.denote, DenoteEnv.lookup]
  norm_num

theorem denote_variance_eq (d : (ℝ → ℝ) → ℝ) :
    (variance.denote .nil d) = d (fun x => (x - d (fun y => y)) ^ 2) := by
  simp only [variance, Term.denote, BinaryOp.denote, DenoteEnv.lookup]

theorem denote_kExists_unitInterval (p : ℝ → ℝ) :
    (kExists.denote .nil (kUnitInterval.denote .nil) p) = -sInf ((fun x => -p x) '' Set.Icc (0 : ℝ) 1) :=
  rfl

-- Additional syntax/elaborator coverage checks across all language constructs
example : Term [] smooth_ty[ R ] := smooth[ erf 1e-3 + gamma 2.5 - logGamma 3.0 ]
example : Term [] smooth_ty[ R ] := smooth[ firstRoot (fun x => x ^ 2 - 0.25) + cutRoot (fun x => x - 0.5) ]
example : Term [] smooth_ty[ Z ] := smooth[ natRec 5 1 (fun k acc => (k + 1) * acc) ]
example : Term [] smooth_ty[ Z → R ] := smooth[ fun n => if n <= 0 then 0.0 else intToReal n ]
example : Term [] smooth_ty[ SBool ] := smooth[ kExists (kUnion (kInterval 0 1) (kInterval 1 2)) (fun x => x > 1.5 || x < 0.2) ]
example : Term [] smooth_ty[ R ] := smooth[ mHausdorffDist (mInterval 0 1) (mInterval 0.5 2.0) ]
example : Term [] smooth_ty[ R ] := smooth[ variance (poissonDist 3.0) + mean (exponential 2.0) + mean (chiSquared 4.0) + mean (laplace 1.0 0.5) + mean (gammaDist 2.0 3.0) + mean (uniform 0 1) ]

end Smooth.Lang
