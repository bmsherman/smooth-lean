module

public meta import Lean

/-!
# Compile-Time Axiom Hygiene Check (`Smooth.Tactic.AxiomCheck`)

Shared `#assert_standard_axioms` command verifying that every listed theorem depends only on
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — never `sorryAx`,
`Lean.ofReduceBool`, or custom axioms.
-/

namespace Smooth.Tactic

public meta section

open Lean Elab Command

/-- Fail elaboration if any theorem in `thmNames` depends on a non-standard axiom. -/
def assertStandardAxioms (thmNames : List Name) : CommandElabM Unit := do
  for nm in thmNames do
    let axs ← liftCoreM (Lean.collectAxioms nm)
    for ax in axs do
      if ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
        throwError "theorem '{nm}' depends on non-standard axiom '{ax}'"

/-- Check that every named theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. -/
elab "#assert_standard_axioms " ids:ident+ : command => do
  let names ← ids.toList.mapM fun id =>
    liftCoreM (Lean.realizeGlobalConstNoOverloadCore id.getId)
  assertStandardAxioms names

end

end Smooth.Tactic
