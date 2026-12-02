module

public import Smooth.Probability.Erf
public import Smooth.Probability.Gamma
public import Smooth.Probability.Gaussian
public import Smooth.Probability.Poisson
public import Smooth.Probability.GammaExpectation

@[expose] public section

/-!
# Verified Special Functions and Unbounded Probability Expectations (`Smooth.Primitives.Probability`)

Umbrella re-export of:
- `Smooth.Probability.Erf` (`expNegResidual`, `erf`),
- `Smooth.Probability.Gamma` (`gammaFn`, `logGamma`),
- `Smooth.Probability.Gaussian` (`gaussianIntegral`),
- `Smooth.Probability.Poisson` (`poissonExpectation`),
- `Smooth.Probability.GammaExpectation` (`gammaExpectation`).
-/
