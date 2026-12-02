module

public import Smooth.Tactic.Box
public meta import Smooth.Tactic.Box
public import Smooth.Tactic.Ode
public meta import Smooth.Tactic.Ode

@[expose] public section

/-!
# `smooth_box` and `smooth_ode` Smoke Tests (`Smooth.Tests.BoxOde`)

Extracted smoke tests from `Smooth.Tactic.Box` and `Smooth.Tactic.Ode`.
-/

section BoxExamples

example (x y : ℝ) (hx : x ∈ Set.Icc (-1) 1) (hy : |y| ≤ 1) : x * y < 2 + x ^ 2 := by
  smooth_box

example : ∀ x y z : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → |z| ≤ 1 →
    x * y + y * z < x ^ 2 + y ^ 2 + z ^ 2 + 1 / 2 := by
  smooth_box

example (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : 1 / 2 ≤ b) (hb' : b ≤ 3 / 2) :
    a * b - a ^ 2 / 4 ≤ 4 := by
  smooth_box

example (x y : ℝ) (hx : |x| ≤ 1) (hy : y ∈ Set.Icc 0 1) :
    Real.sin x * y < 1 + Real.exp (x - 2) := by
  smooth_box

example (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2) : x / (1 + x ^ 2) < 3 / 5 := by
  smooth_box

example (t : ℝ) (ht : |t| ≤ 1) : Real.cos t + t ^ 2 / 4 > 1 / 2 := by
  smooth_box

example (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : Real.log (1 + x) < x + 1 / 100 := by
  smooth_box

-- Negation, a zeroth power, and division by a constant stay in the polynomial engine.
example (x : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) : -(x ^ 3) / 3 + x ^ 0 > 1 / 2 := by
  smooth_box

example (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : -(x * y) ≤ 1 + (x - y) ^ 2 := by
  smooth_box

end BoxExamples

section OdeExamples

example : ∃ y : ℝ → Fin 2 → ℝ, y 0 = ![1, 0] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y ![y t 1, -y t 0] (Set.Icc 0 1) t) ∧
    (54 / 100 ≤ y 1 0 ∧ y 1 0 ≤ 541 / 1000) ∧ y 1 1 ≤ -84 / 100 := by
  smooth_ode

/-- Van der Pol, a nonlinear field. -/
example : ∃ y : ℝ → Fin 2 → ℝ, y 0 = ![2, 0] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivWithinAt y
      ![y t 1, (1 - y t 0 ^ 2) * y t 1 - y t 0] (Set.Icc 0 (1 / 2)) t) ∧
    (1 ≤ y (1 / 2) 0 ∧ y (1 / 2) 0 ≤ 2) := by
  smooth_ode

/-- Plain boxes up to 32 steps fail here, so this uses the zonotope integrator. -/
example : ∃ y : ℝ → Fin 2 → ℝ, y 0 = ![1, 0] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 16, HasDerivWithinAt y ![y t 1, -y t 0] (Set.Icc 0 16) t) ∧
    (-9578 / 10000 ≤ y 16 0 ∧ y 16 0 ≤ -9575 / 10000) ∧
    (2878 / 10000 ≤ y 16 1 ∧ y 16 1 ≤ 2880 / 10000) := by
  smooth_ode

/-- Safety under uncertainty: every start position, velocity, and stiffness in the stated ranges
gives a solution with `|x| ≤ 6/5` up to `t = 2`. The stiffness is a state with zero derivative. -/
example : ∀ a b k : ℝ, 9 / 10 ≤ a → a ≤ 11 / 10 → -1 / 10 ≤ b → b ≤ 1 / 10 →
    9 / 10 ≤ k → k ≤ 11 / 10 →
    ∃ y : ℝ → Fin 3 → ℝ, y 0 = ![a, b, k] ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt y
        ![y t 1, -(y t 2 * y t 0) - y t 1 / 5, 0] (Set.Icc 0 2) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, -6 / 5 ≤ y t 0 ∧ y t 0 ≤ 6 / 5) ∧
      (-3 / 5 ≤ y 2 0 ∧ y 2 0 ≤ 1 / 10) := by
  smooth_ode

/-- A damped pendulum written with `Real.sin`. The tactic adds `sin θ` and `cos θ` as states. -/
example : ∃ y : ℝ → Fin 2 → ℝ, y 0 = ![0, 1] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y
      ![y t 1, -Real.sin (y t 0) - y t 1 / 2] (Set.Icc 0 1) t) ∧
    (666 / 1000 ≤ y 1 0 ∧ y 1 0 ≤ 667 / 1000) ∧ (290 / 1000 ≤ y 1 1 ∧ y 1 1 ≤ 291 / 1000) := by
  smooth_ode

/-- `x' = exp (-x)`, whose solution has `x 1 = log 2 ≈ 0.6931`. -/
example : ∃ y : ℝ → Fin 1 → ℝ, y 0 = ![0] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y ![Real.exp (-y t 0)] (Set.Icc 0 1) t) ∧
    (693 / 1000 ≤ y 1 0 ∧ y 1 0 ≤ 694 / 1000) := by
  smooth_ode

/-- `x' = 1 / (1 + x)`, whose solution has `x 1 = √3 - 1 ≈ 0.7321`. -/
example : ∃ y : ℝ → Fin 1 → ℝ, y 0 = ![0] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y ![1 / (1 + y t 0)] (Set.Icc 0 1) t) ∧
    (732 / 1000 ≤ y 1 0 ∧ y 1 0 ≤ 733 / 1000) := by
  smooth_ode

/-- `x' = exp (sin x)`, nesting `sin` inside `exp`. -/
example : ∃ y : ℝ → Fin 1 → ℝ, y 0 = ![0] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivWithinAt y ![Real.exp (Real.sin (y t 0))]
      (Set.Icc 0 (1 / 2)) t) ∧
    (682 / 1000 ≤ y (1 / 2) 0 ∧ y (1 / 2) 0 ≤ 683 / 1000) := by
  smooth_ode

/-- `x' = 1 / (1 + exp x)`, nesting `exp` inside a reciprocal. -/
example : ∃ y : ℝ → Fin 1 → ℝ, y 0 = ![0] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y ![1 / (1 + Real.exp (y t 0))] (Set.Icc 0 1) t) ∧
    (442 / 1000 ≤ y 1 0 ∧ y 1 0 ≤ 443 / 1000) := by
  smooth_ode

/-- `x' = -t x`, whose solution is `exp (-t² / 2)`. -/
example : ∃ y : ℝ → Fin 1 → ℝ, y 0 = ![1] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y ![-(t * y t 0)] (Set.Icc 0 1) t) ∧
    (6065 / 10000 ≤ y 1 0 ∧ y 1 0 ≤ 6066 / 10000) := by
  smooth_ode

/-- A forced oscillator, `x'' = -x + sin t`. -/
example : ∃ y : ℝ → Fin 2 → ℝ, y 0 = ![1, 0] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y ![y t 1, -y t 0 + Real.sin t] (Set.Icc 0 1) t) ∧
    (690 / 1000 ≤ y 1 0 ∧ y 1 0 ≤ 691 / 1000) ∧ (-421 / 1000 ≤ y 1 1 ∧ y 1 1 ≤ -420 / 1000) := by
  smooth_ode

/-- `x' = -log x` from `2`, which decays toward `1`; `x 1 ≈ 1.4685`. -/
example : ∃ y : ℝ → Fin 1 → ℝ, y 0 = ![2] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y ![-Real.log (y t 0)] (Set.Icc 0 1) t) ∧
    (1468 / 1000 ≤ y 1 0 ∧ y 1 0 ≤ 1469 / 1000) := by
  smooth_ode

end OdeExamples
