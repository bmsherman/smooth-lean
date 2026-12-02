module

public import Smooth.Lang.Eval
public import Smooth.Lang.Elab
public import Smooth.Cert.Basic
public import Smooth.Cert.Generate
public import Smooth.Tactic.Reify
public import Smooth.Tactic.Reflect
public import Smooth.Lang.Typed
public meta import Smooth.Tactic.SmoothDecide.TermNorm
public meta import Smooth.Tactic.SmoothDecide.Regularity
public meta import Smooth.Tactic.SmoothDecide.Solvers

/-!
# Automated Reflection Tactics for `Smooth` (`Smooth.Tactic.SmoothDecide`)

Umbrella re-export of:
- `Smooth.Tactic.SmoothDecide.TermNorm` (rational extraction, quoting, β-ζ-ι normalization),
- `Smooth.Tactic.SmoothDecide.Regularity` (`proveTermRegular` & reflective regularity),
- `Smooth.Tactic.SmoothDecide.Solvers` (escalating search, diagnostics, `smooth_decide`,
  `smooth_bound`, `#smooth_eval`).
-/
