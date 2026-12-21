# Smooth Lean

Smooth Lean is a Lean 4 library for proving numerical bounds on Mathlib real expressions. It combines outward-rounded interval arithmetic with nested Taylor jets to enclose values and higher derivatives. The library includes verified algorithms for quadrature, compact optimization, root finding, and selected probability expectations.

## Build

Install Lean through Elan, then run these commands from the project directory. [The toolchain file](lean-toolchain) pins Lean 4.36.0, and [the Lake manifest](lake-manifest.json) pins FloatLib, Mathlib, and the other dependencies.

```sh
lake exe cache get
lake build
```

`lake exe cache get` downloads precompiled Mathlib artifacts. The default build checks the library (`Smooth`), the extracted smoke-test suite (`SmoothTests`), and the showcase proofs (`SmoothExamples`). `import Smooth` loads the library without the tests or showcase. Kernel-heavy examples are in `SmoothSlow`; check them all with `lake build SmoothSlow`, or one at a time by module name as below. To check a scratch file in the project's Lean environment, run `lake env lean Scratch.lean`.

## Prove a numerical bound

```lean
import Smooth

example : Real.sqrt 2 ∈ Set.Icc (1414213 / 1000000 : ℝ) (1414214 / 1000000) := by
  smooth_bound

example : ∀ x ∈ Set.Icc (0 : ℝ) 1, x < Real.exp x := by
  smooth_decide

example : iteratedDeriv 3 (fun x => Real.sin (Real.exp x)) 0 ∈
    Set.Icc (-2525 / 1000 : ℝ) (-2524 / 1000) := by
  smooth_decide

example : ∃! r ∈ Set.Icc (0 : ℝ) 1, Real.cos r = r := by
  smooth_decide
```

- `smooth_bound` handles supported closed real expressions with rational lower bounds, upper bounds, and two-sided bounds.
- `smooth_decide` also handles supported inequalities, logical combinations, quantifiers over compact intervals, unique roots on closed rational intervals, and derivatives of parameterized integrals. The tactic reifies the Mathlib goal, searches for a passing configuration, and constructs a proof from a kernel-checked computation and any required regularity proofs.
- `smooth_decide!` opts into native computation for the final certificate check. Proofs produced in this mode carry a native-computation axiom. Use `#print axioms theoremName` to inspect the dependencies of a named proof.

## Explore an enclosure

`smooth[ ... ]` elaborates to a typed `Smooth.Lang.Term`. The DSL has its own syntax for arithmetic, functions, pairs, derivatives, and numerical primitives. Use `#smooth_eval` on a closed real term or smooth Boolean to inspect the evaluator's interval. For a smooth Boolean, the command reports the sign of the computed score when the interval excludes zero.

```lean
import Smooth

#smooth_eval smooth[ sqrt 2 ]
#smooth_eval smooth[ forall01 (fun x => x < exp x) ]
#smooth_eval (prec := 32) (quadOrder := 6) smooth[ integral01 (fun x => exp (-(x ^ 2))) ]
```

`#smooth_eval` labels its output `regularity unchecked`. The evaluator's enclosure theorem requires the relevant regularity conditions. For example, the guarantee for `cutRoot` requires a continuous, monotone function on `[0, 1]` that is differentiable on `(0, 1)` and takes a nonpositive value. For a nonmonotone function satisfying the other conditions, use `firstRoot` to enclose the first point where the function is nonpositive. Use a proof tactic when you need Lean to certify the result.

For `integral01`, `quadOrder` controls the Taylor quadrature order. An order of zero selects Riemann quadrature.

## Typed regularity

[`Smooth.Lang.Typed`](Smooth/Lang/Typed.lean) is a typing judgment on `Term`. A term that satisfies `Reg` gets evaluator soundness from `eval_sound_typed` with no separate regularity proof. The sorts track smooth, nonnegative, and positive expressions, so `log`, `recip`, `sqrt`, and division are accepted when their arguments are provably safe. Integrals may nest and capture outer variables. `smooth_decide` tries this check before its general regularity prover. `TermRegular` remains the fallback for terms outside the fragment, including root finding.

## When a tactic fails

- A failed bound reports which endpoint is blocking. A goal that appears false reports that, and a bounded `∀` goal can report a counterexample candidate. These notes are diagnostics, not proofs of the negation.
- `smooth_bound?` proves a bound goal and reports the tightest kernel-checked decimal bound. `#smooth_bound e` reports the same for a closed real expression.
- An unsupported expression or proposition means the reifier could not translate its Lean form. Try rewriting it into the form of a nearby showcase example or applying a specialized certificate theorem directly.
- A failed regularity proof means the tactic could not establish a side condition such as continuity of an integrand or monotonicity of a root function. The goal can still be approachable with a manual proof of the side condition and an evaluator or certificate soundness theorem.
- An enclosure that overlaps the target boundary may be too wide. Try increasing `prec` for rounding error, `quadDepth` for quadrature subdivision, or `optSteps` and `rootSteps` for the corresponding searches. For example, try `smooth_decide (prec := 32) (quadDepth := 5)`. Explicit options run a single configuration with defaults for omitted fields, and that configuration's `optSteps` and `rootSteps` also bound certificate search. With no options, the proof tactics try a sequence of configurations and use larger built-in certificate budgets, so a tight optimization goal may need an explicit value such as `(optSteps := 512)`.

## Experimental modules

- [`Smooth.Probability.OpenSets`](Smooth/Probability/OpenSets.lean) defines valuations on open sets and one-sided, kernel-checked bounds on the probability of a smooth Boolean event. It never decides the event's boundary.
- [`Smooth.Lang.Optimize`](Smooth/Lang/Optimize.lean) is a semantics-preserving term optimizer. Use `checkBestBound`, which accepts either the original or the optimized term, because a rewrite can widen an enclosure. Its kernel-heavy flagship is outside the default build; check it with `lake build Smooth.Examples.OptimizerFlagship`.
- [`Smooth.Dynamics.Lyapunov`](Smooth/Dynamics/Lyapunov.lean) proves the generic facts that a Lyapunov function traps and contracts ODE solutions.
- [`Smooth.Multi.Box`](Smooth/Multi/Box.lean) is an adaptive `n`-dimensional box engine for polynomial expressions. It provides certified `∀` checks (`posBox`) using first-order slope bounds on each cell.
- [`Smooth.Multi.SecondOrder`](Smooth/Multi/SecondOrder.lean) provides certified box integrals (`integrate`), accurate to second order because a cell's linear term integrates to zero. `integral_xyz_tight` encloses `∫xyz` over the unit cube in `[0.11, 0.14]`.
- [`Smooth.Dynamics.LyapunovN`](Smooth/Dynamics/LyapunovN.lean) checks polynomial Lyapunov certificates in `n` dimensions with no hand factorization. `lorenz_certified` traps and contracts a 3D Lorenz system, and `reversedVanDerPol_certified` certifies an attraction region of the reversed Van der Pol oscillator. Each cell's matrix test tries diagonal dominance, then an exact rational `LDLᵀ` factorization of a conservatively shifted midpoint matrix. The test is sufficient but not necessary.
- [`Smooth.Dynamics.Flow`](Smooth/Dynamics/Flow.lean) is a validated Taylor integrator for autonomous polynomial ODEs. A passing check proves that a solution exists, stays in a stated box, and ends in a stated box, and `IsSolOn.unique` proves uniqueness. Long runs are split into checkpointed segments with `Reach.trans`. [`LorenzFlow`](Smooth/Examples/LorenzFlow.lean) encloses the classical chaotic Lorenz trajectory at `t = 1/2` to within `0.005` per coordinate. It takes about 75 seconds, so it is outside the default build. Box enclosures grow quickly on chaotic flows.
- [`Smooth.Dynamics.Lohner`](Smooth/Dynamics/Lohner.lean) tracks a moving parallelepiped instead of a box, which greatly reduces wrapping on long runs. Untrusted code picks a nearly orthogonal frame and its inverse, and the kernel checks the exact identity `B * C = 1`. [`LorenzLohner`](Smooth/Examples/LorenzLohner.lean) encloses the Lorenz trajectory at `t = 1` to width below `0.0008` per coordinate, where a plain box run with the same step size and order has radius up to `0.08`. It takes about three minutes, so it is outside the default build.
- [`Smooth.Dynamics.Zonotope`](Smooth/Dynamics/Zonotope.lean) (built on [`Dyadic`](Smooth/Dynamics/Dyadic.lean), [`TaylorAD`](Smooth/Dynamics/TaylorAD.lean), and [`ZonotopeReduce`](Smooth/Dynamics/ZonotopeReduce.lean)) is a fixed-point dyadic reverse-order AD Taylor zonotope integrator with zero-inversion generator reduction. [`LorenzZonotope`](Smooth/Examples/LorenzZonotope.lean) encloses the Lorenz trajectory at `t = 1` in seconds and runs in the default `SmoothExamples` build.
- [`Smooth.Dynamics.Attract`](Smooth/Dynamics/Attract.lean) combines a finite validated run with a Lyapunov certificate to prove global existence and infinite-time decay. [`VanDerPolAttract`](Smooth/Examples/VanDerPolAttract.lean) proves that the reversed Van der Pol solution from `(3/2, 0)` converges to the origin at an explicit exponential rate. It takes about a minute, so it is outside the default build.
- [`Smooth.Dynamics.Lift`](Smooth/Dynamics/Lift.lean) handles ODEs with `sin`, `cos`, `exp`, `log`, and division by adding those terms as polynomial state variables. Each function is a `Rule`: the derivatives of its added variables and a proof that the identity they stand for persists. `lift_sound` proves that the added variables equal the functions they stand for, for any system that passes a kernel-checked structural test, and supporting a new function takes only a new `Rule`. [`ElementaryOde`](Smooth/Examples/ElementaryOde.lean) has hand-lifted examples such as `damped_pendulum`.
- [`Smooth.Multi.ElemIntegral`](Smooth/Multi/ElemIntegral.lean) encloses box integrals of expressions with division, `sin`, `cos`, `exp`, and `log`, and proves the integrand integrable. Enclosures are first order, so they are looser than the polynomial ones. `integral_gaussian` puts `∫₀¹ exp(-t²)` in `[0.74, 0.75]`. [`Smooth.Multi.ElemSecond`](Smooth/Multi/ElemSecond.lean) makes them second order, using symbolic partial derivatives, a cell-wide check that denominators stay away from zero, and the mean value theorem. `integral_gaussian_tight` puts the same integral in `[0.7467, 0.7469]`, about 70 times tighter at the same depth.
- [`Smooth.Tactic.Box`](Smooth/Tactic/Box.lean) adds `smooth_box`, which proves strict inequalities from rational variable bounds in the context. It handles polynomials, division, `sin`, `cos`, `exp`, and `log`, using [`Smooth.Multi.Elementary`](Smooth/Multi/Elementary.lean) for non-polynomial goals.
- [`Smooth.Tactic.Ode`](Smooth/Tactic/Ode.lean) adds `smooth_ode`, which proves that a polynomial initial value problem has a solution with stated endpoint bounds using validated zonotope runs (`Smooth.Dynamics.Zonotope`). The start may be a box bounded by hypotheses, and the goal may bound the whole trajectory, so it can prove safety for every start in a range. Uncertain parameters can be added as states with zero derivative. When one run is too loose, it splits the start box and proves each piece; [`SpringSafety`](Smooth/Examples/SpringSafety.lean) proves safety over an uncertain parameter range in seconds as part of `SmoothExamples`. The field may also use `Real.sin`, `Real.cos`, `Real.exp`, `Real.log`, and division, nested to any depth, such as `Real.exp (Real.sin x)`; the tactic lifts each term to a polynomial state automatically, inner terms first. The field may also mention the time `t`, as in a forced oscillator `x'' = -x + sin t`; the tactic adds the time as a hidden state. When it fails, it reports its closest run: where a run stopped, or each endpoint enclosure next to its target. Because the enclosures are rigorous, an enclosure that lies outside a stated bound shows the goal is false, and the tactic says so and stops without splitting.

## Source guide

| What you are looking for | Start here |
| --- | --- |
| Complete proof examples and their axiom checks | [Showcase](Smooth/Examples/Showcase.lean), [tests](Smooth/Tests) |
| DSL syntax, normalization, and reusable programs | [Elaborator](Smooth/Lang/Elab.lean), [normalizer](Smooth/Lang/Norm.lean), [standard library](Smooth/Lang/Stdlib.lean) |
| Mathlib semantics, configuration, and evaluator soundness | [Denotation](Smooth/Lang/Denote.lean), [evaluator](Smooth/Lang/Eval.lean) (`CarrierExt`, `EvalCore`, `EvalProb`, `EvalSound`) |
| Interval arithmetic and nested Taylor jets | [Intervals](Smooth/Interval/Basic.lean), [jets](Smooth/Core/Jet.lean) |
| Quadrature, optimization, roots, and probability | [Integral](Smooth/Primitives/Integral.lean), [Optimize](Smooth/Primitives/Optimize.lean), [Root](Smooth/Primitives/Root.lean), [Probability](Smooth/Probability) |
| Certificate checkers & generators | [Certificates](Smooth/Cert) |
| Multivariate boxes & validated ODE dynamics | [Multi](Smooth/Multi), [Dynamics](Smooth/Dynamics) |
| Supported goal shapes and proof tactics | [Reifier](Smooth/Tactic/Reify.lean), [tactics](Smooth/Tactic/SmoothDecide.lean), [Box](Smooth/Tactic/Box.lean), [Ode](Smooth/Tactic/Ode.lean) |
