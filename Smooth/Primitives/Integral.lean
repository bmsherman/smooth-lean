module

public import Smooth.Primitives.Grid
public import Smooth.Primitives.Integral.Scalar
public import Smooth.Primitives.Integral.Parametric

@[expose] public section

/-!
# Verified Quadrature on `[0, 1]` (`Smooth.Primitives.Integral`)

Umbrella re-export of:
- `Smooth.Primitives.Grid` (binary-grid partitions & adaptive subdivision),
- `Smooth.Primitives.Integral.Scalar` (Riemann & higher-order Taylor quadrature on `[0, 1]`),
- `Smooth.Primitives.Integral.Parametric` (differentiation under the integral sign on `Carrier s`).
-/
