module

public import Smooth.Tactic.Ode
public meta import Smooth.Tactic.Ode

@[expose] public section

/-!
# Safety of an Uncertain Spring (`Smooth.Examples.SpringSafety`)

A damped spring `x'' = -k x - x'/5` with uncertain start and stiffness: `x(0) ∈ [0.9, 1.1]`,
`x'(0) ∈ [-0.1, 0.1]`, and `k ∈ [0.9, 1.1]`. For every such choice the solution exists on
`[0, 2]`, stays within `|x| ≤ 6/5`, and has `x(2) ∈ [-1/2, 0]`. Sampling gives
`x(2) ∈ [-0.44, -0.07]`. A single run over the whole start box is too loose for this bound, so
`smooth_ode` splits the box and proves each piece.

This module is not imported by `Smooth`. It takes about 75 seconds. Check it with
`lake build Smooth.Examples.SpringSafety`.
-/

namespace Smooth.Examples.SpringSafety

-- Splitting runs several kernel checks inside one tactic call. The proof needs between 500000 and
-- 1000000 heartbeats; a finite limit turns a runaway search into an error instead of a hang.
set_option maxHeartbeats 2000000 in
/-- The spring stays safe for every start and stiffness in range. -/
theorem spring_safe : ∀ a b k : ℝ, 9 / 10 ≤ a → a ≤ 11 / 10 → -1 / 10 ≤ b → b ≤ 1 / 10 →
    9 / 10 ≤ k → k ≤ 11 / 10 →
    ∃ y : ℝ → Fin 3 → ℝ, y 0 = ![a, b, k] ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt y
        ![y t 1, -(y t 2 * y t 0) - y t 1 / 5, 0] (Set.Icc 0 2) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, -6 / 5 ≤ y t 0 ∧ y t 0 ≤ 6 / 5) ∧
      (-1 / 2 ≤ y 2 0 ∧ y 2 0 ≤ 0) := by
  smooth_ode

end Smooth.Examples.SpringSafety
