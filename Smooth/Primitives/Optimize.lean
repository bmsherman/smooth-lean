module

public import Smooth.Primitives.Optimize.Quantify
public import Smooth.Primitives.Optimize.BranchAndBound
public import Smooth.Primitives.Optimize.Envelope
public import Smooth.Primitives.Dedekind

@[expose] public section

/-!
# Compact Quantification, Global Optimization, and Dedekind Cuts (`Smooth.Primitives.Optimize`)

Umbrella re-export of:
- `Smooth.Primitives.Optimize.Quantify` (`forall01`, `exists01`, cover verification, `bnbSup01`),
- `Smooth.Primitives.Optimize.BranchAndBound` (`max01`, `min01`, `argmax01`, `argmin01`),
- `Smooth.Primitives.Optimize.Envelope` (envelope theorem & `max01Carrier`/`min01Carrier`),
- `Smooth.Primitives.Dedekind` (`dedekindCut`, `dedekindCut01`).
-/
