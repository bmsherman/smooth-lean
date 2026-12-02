module

public import Smooth.Lang.CarrierExt
public import Smooth.Lang.EvalCore
public import Smooth.Lang.EvalProb
public import Smooth.Lang.EvalSound

@[expose] public section

/-!
# Computable Presheaf Evaluator for `Smooth.Lang` (`Smooth.Lang.Eval`)

Umbrella re-export of:
- `Smooth.Lang.CarrierExt` (`EvalConfig`, domain projections, `Carrier` lifting),
- `Smooth.Lang.EvalCore` (`Val`, `EvalEnv`, `eval`, `ValSound`, `IsPureTerm`, `TermRegular`),
- `Smooth.Lang.EvalProb` (per-primitive soundness lemmas for calculus & probability),
- `Smooth.Lang.EvalSound` (`eval_sound`, `eval_sound_pure`, closed-term reflection API).
-/
