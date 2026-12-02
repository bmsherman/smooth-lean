module

public import Smooth.Interval.Basic
public import Smooth.Interval.Elementary
public import Smooth.Core.Jet
public import Smooth.Core.JetElementary
public import Smooth.Primitives.Integral
public import Smooth.Primitives.Optimize
public import Smooth.Primitives.Root
public import Smooth.Primitives.Probability
public import Smooth.Lang.Syntax
public import Smooth.Lang.Denote
public import Smooth.Lang.Elab
public import Smooth.Lang.Stdlib
public import Smooth.Cert.Basic
public import Smooth.Cert.Generate
public import Smooth.Cert.Probability
public import Smooth.Lang.Eval
public import Smooth.Tactic.Reify
public import Smooth.Tactic.Reflect
public import Smooth.Lang.Typed
public import Smooth.Probability.OpenSets
public import Smooth.Multi.Box
public import Smooth.Multi.SecondOrder
public import Smooth.Multi.Elementary
public import Smooth.Multi.ElemIntegral
public import Smooth.Multi.ElemSecond
public import Smooth.Dynamics.Lyapunov
public import Smooth.Dynamics.LyapunovN
public import Smooth.Dynamics.Flow
public import Smooth.Dynamics.Attract
public import Smooth.Dynamics.Lohner
public import Smooth.Dynamics.Zonotope
public import Smooth.Dynamics.Lift
public import Smooth.Dynamics.LiftOde
public import Smooth.Lang.Optimize
public import Smooth.Tactic.SmoothDecide
public import Smooth.Tactic.Box
public import Smooth.Tactic.Ode
public import Smooth.Dynamics.Elementary

@[expose] public section

/-!
# Smooth-Lean Root Module

Exports the verified real analysis, higher-order automatic differentiation, embedded surface
language (`smooth[ ... ]`), reflective kernel certificates, and the `smooth_decide`,
`smooth_bound`, `smooth_box`, and `smooth_ode` tactics. Example proofs live in the
`SmoothExamples` and `SmoothSlow` libraries, which this module does not import.
-/
