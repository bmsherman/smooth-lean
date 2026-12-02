module

public import Smooth.Lang.CarrierExt
public import Smooth.Primitives.Integral
public import Smooth.Primitives.Optimize
public import Smooth.Primitives.Root
public import Smooth.Primitives.Probability
public import Smooth.Lang.Syntax
public import Smooth.Lang.Denote
public import Smooth.Cert.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-!
# Computable Evaluator, Logical Relation, and Regularity (`Smooth.Lang.EvalCore`)

Presheaf value interpretation (`Val`), `EvalEnv`, computable evaluator (`eval`),
fundamental logical relation (`ValSound`, `EnvSound`), and regularity predicates
(`IsPureTerm`, `TermRegular`).
-/

namespace Smooth.Lang

open Smooth
open FloatLib.Numerics.Interval
open MeasureTheory
open scoped ContDiff

/-! ### 3. Presheaf Value Interpretation and Environments -/

/-- Presheaf semantic values over differentiation shapes `s : Shape`. -/
abbrev Val (cfg : EvalConfig) (s : Shape) : STy → Type
  | .unit => Unit
  | .real => Carrier s
  | .sbool => Carrier s
  | .int => Int
  | .bool => Bool
  | .prod α β => Val cfg s α × Val cfg s β
  | .fn α β => ∀ (ext : Shape), Val cfg (ext ++ s) α → Val cfg (ext ++ s) β

/-- Transport a `Val` along an equality of differentiation shapes. -/
def Val.castShape {cfg : EvalConfig} {s₁ s₂ : Shape} (h : s₁ = s₂) {τ : STy} (v : Val cfg s₁ τ) :
    Val cfg s₂ τ :=
  h ▸ v

/-- Lift a `Val cfg s τ` along a shape prefix `ext` into `Val cfg (ext ++ s) τ`. -/
def Val.liftPrefix {cfg : EvalConfig} (ext s : Shape) :
    {τ : STy} → Val cfg s τ → Val cfg (ext ++ s) τ
  | .unit, () => ()
  | .real, c => Carrier.liftPrefix ext s c
  | .sbool, c => Carrier.liftPrefix ext s c
  | .int, n => n
  | .bool, b => b
  | .prod _ _, (a, b) => (liftPrefix ext s a, liftPrefix ext s b)
  | .fn _ _, vf => fun ext' arg =>
      let arg' := Val.castShape (List.append_assoc ext' ext s).symm arg
      Val.castShape (List.append_assoc ext' ext s) (vf (ext' ++ ext) arg')

/-- Computable evaluation environment assigning `Val cfg s τ` to each variable in `Γ`. -/
inductive EvalEnv (cfg : EvalConfig) (s : Shape) : List STy → Type where
  | nil  : EvalEnv cfg s []
  | cons : {τ : STy} → {Γ : List STy} → Val cfg s τ → EvalEnv cfg s Γ → EvalEnv cfg s (τ :: Γ)

namespace EvalEnv

/-- Look up a de Bruijn variable `Member τ Γ` in `EvalEnv cfg s Γ`. -/
def lookup {cfg : EvalConfig} {s : Shape} :
    {τ : STy} → {Γ : List STy} → Member τ Γ → EvalEnv cfg s Γ → Val cfg s τ
  | _, _, .here, .cons v _ => v
  | _, _, .there m, .cons _ env => lookup m env

/-- Lift every value in an environment along a differentiation-shape prefix `ext`. -/
def liftPrefix {cfg : EvalConfig} (ext s : Shape) :
    {Γ : List STy} → EvalEnv cfg s Γ → EvalEnv cfg (ext ++ s) Γ
  | _, .nil => .nil
  | _, .cons v env => .cons (Val.liftPrefix ext s v) (liftPrefix ext s env)

/-- Restrict an environment along a context weakening `Wk Γ Δ`. -/
def wk {cfg : EvalConfig} {s : Shape} :
    {Γ Δ : List STy} → Wk Γ Δ → EvalEnv cfg s Δ → EvalEnv cfg s Γ
  | _, _, .id, env => env
  | _, _, .step w, .cons _ env => wk w env
  | _, _, .lift w, .cons v env => .cons v (wk w env)

@[simp]
theorem lookup_liftPrefix {cfg : EvalConfig} (ext s : Shape) :
    {τ : STy} → {Γ : List STy} → (m : Member τ Γ) → (env : EvalEnv cfg s Γ) →
    (env.liftPrefix ext s).lookup m = Val.liftPrefix ext s (env.lookup m)
  | _, _, .here, .cons _ _ => rfl
  | _, _, .there m, .cons _ env => lookup_liftPrefix ext s m env

@[simp]
theorem lookup_wk {cfg : EvalConfig} {s : Shape} {τ : STy} :
    {Γ Δ : List STy} → (w : Wk Γ Δ) → (m : Member τ Γ) → (env : EvalEnv cfg s Δ) →
    lookup (Member.wk w m) env = lookup m (wk w env)
  | _, _, .id, _, _ => rfl
  | _, _, .step w, m, .cons _ env => by simp [Member.wk, lookup, wk, lookup_wk w m env]
  | _, _, .lift _, .here, .cons _ _ => rfl
  | _, _, .lift w, .there m, .cons _ env => by simp [Member.wk, lookup, wk, lookup_wk w m env]

end EvalEnv

/-! ### 4. Primitive Bridges & Complete Computable Evaluator (`eval`) -/

/-- Adapt a presheaf function `Carrier (ext ++ s) → Carrier (ext ++ s)` to a 1D jet
    evaluator at working precision `cfg.prec + 32` for `Smooth.Probability` operators. -/
def eval1DAtWork (s : Shape)
    (vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s))
    (d : Nat) (x : Carrier [d]) : Carrier [d] :=
  let xLo := Carrier.liftTail d s (Carrier.coarsen 32 [d] x)
  let res := vf [d] xLo
  Carrier.shiftLeft 32 [d] (Carrier.collapseTail d s res)

/-- Attempt to certify polynomial growth `|f(x)| ≤ C * (1 + x)^d` on `[0, +∞)` at degree `d`
    via the `Carrier [d]` derivative tower on `SInterval.nonnegRay`. -/
def tryPolyGrowthDeg (pWork d : Nat)
    (eval1D : (k : Nat) → Carrier [k] → Carrier [k]) : Option (SInterval × Nat) :=
  let jNonneg := eval1D d (Carrier.varBox pWork d SInterval.nonnegRay)
  if !jNonneg.smooth then none
  else
    let dN := Carrier.extractDeriv pWork d jNonneg
    let absDN := SInterval.abs dN
    if !absDN.isBounded then none
    else
      match d with
      | 0 =>
          let cI := SInterval.join absDN SInterval.nonnegRay
          if cI.isBounded then some (cI, 0) else none
      | _ + 1 =>
          let j0 := eval1D d (Carrier.varBox pWork d SInterval.zero)
          if !j0.smooth then none
          else
            let sum0 := (List.range d).foldl (fun acc k =>
              if hk : k < d then
                SInterval.add acc (SInterval.abs (j0.get ⟨k, by omega⟩))
              else acc) SInterval.zero
            let tail := SInterval.div pWork absDN (SInterval.ofInt pWork (d.factorial : Int))
            let rawC := SInterval.add sum0 tail
            let cI := SInterval.join rawC SInterval.nonnegRay
            if cI.isBounded then some (cI, d) else none

def inferPolyGrowthAux (pWork : Nat)
    (eval1D : (k : Nat) → Carrier [k] → Carrier [k]) :
    Nat → Nat → Option (SInterval × Nat)
  | _, 0 => none
  | d, fuel + 1 =>
      match tryPolyGrowthDeg pWork d eval1D with
      | some res => some res
      | none => inferPolyGrowthAux pWork eval1D (d + 1) fuel

/-- Search degrees `0 .. maxDeg` for a certified polynomial growth bound `(cI, m)` on `[0, +∞)`. -/
def inferPolyGrowth (pWork maxDeg : Nat)
    (eval1D : (k : Nat) → Carrier [k] → Carrier [k]) : Option (SInterval × Nat) :=
  inferPolyGrowthAux pWork eval1D 0 (maxDeg + 1)

/-- Evaluate `gaussianIntegral f` using `Carrier [cfg.gaussOrder]` at `varBox ... realLine`
    and `Smooth.Probability.gaussianIntegralWith`, lifting via `nonsmoothValue` when `s ≠ []`. -/
def evalGaussianIntegral (cfg : EvalConfig) (s : Shape)
    (vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)) : Carrier s :=
  let p := cfg.prec
  let pWork := p + 32
  let eval1D := eval1DAtWork s vf
  let n := cfg.gaussOrder
  let jGlobal := eval1D n (Carrier.varBox pWork n SInterval.realLine)
  let res :=
    if !jGlobal.smooth then SInterval.realLine
    else
      let j0 := eval1D n (Carrier.varBox pWork n SInterval.zero)
      let dN := Carrier.extractDeriv pWork n jGlobal
      let order := if p ≤ 24 then 8 else 12
      let fMid := fun a b =>
        eval1D order (Carrier.varBox pWork order (SInterval.mulPow2 (-1) (SInterval.point (a + b))))
      let fCell := fun a b =>
        eval1D (order + 1) (Carrier.varBox pWork (order + 1) ⟨.finite a, .finite b⟩)
      Smooth.Probability.gaussianIntegralWith p n order cfg.gaussDepth cfg.gaussRadius
        j0 dN fMid fCell
  Carrier.nonsmooth s res

/-- Evaluate `gammaExpectation α f` using inferred polynomial growth and
    `Smooth.Probability.gammaExpectationWith`, lifting via `nonsmoothValue` when `s ≠ []`. -/
def evalGammaExpectation (cfg : EvalConfig) (s : Shape) (vα : Carrier s)
    (vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)) : Carrier s :=
  let p := cfg.prec
  let pWork := p + 32
  let eval1D := eval1DAtWork s vf
  let αI := (Carrier.valInterval s vα).shiftLeft 32
  let res :=
    if !αI.isPos || !αI.isBounded then SInterval.realLine
    else
      let jNonneg := eval1D 0 (Carrier.varBox pWork 0 SInterval.nonnegRay)
      if !jNonneg.smooth then SInterval.realLine
      else
        match inferPolyGrowth pWork cfg.gaussOrder eval1D with
        | none => SInterval.realLine
        | some (cI, m) =>
            match αI.hi with
            | .finite aHi =>
                let K := ⌈BinaryGrid.toRat pWork aHi⌉.toNat + m
                let n0 := if p ≤ 24 then 12 else 20
                let order := if p ≤ 24 then 10 else 14
                let depth := cfg.gammaDepth
                let rCut := max cfg.gammaRadius (2 * K + 16)
                let epsGrid := BinaryGrid.scale (p + 29)
                let gEval := fun d (tJet : Carrier [d]) =>
                  Carrier.mul pWork [d]
                    (Carrier.exp pWork (SInterval.defaultTerms pWork) [d] (Carrier.neg [d] tJet))
                    (eval1D d tJet)
                let jG0 := gEval n0 (Carrier.varBox pWork n0 SInterval.zero)
                let jGCell := gEval (n0 + 1)
                  (Carrier.varBox pWork (n0 + 1) ⟨.finite 0, .finite epsGrid⟩)
                let fMid := fun a b =>
                  eval1D order (Carrier.varBox pWork order (SInterval.mulPow2 (-1) (SInterval.point (a + b))))
                let fCell := fun a b =>
                  eval1D (order + 1) (Carrier.varBox pWork (order + 1) ⟨.finite a, .finite b⟩)
                Smooth.Probability.gammaExpectationWith p n0 order depth rCut epsGrid
                  αI cI m K jG0 jGCell fMid fCell
            | _ => SInterval.realLine
  Carrier.nonsmooth s res

/-- Evaluate `poissonExpectation rate f` using inferred polynomial growth and
    `Smooth.Probability.poissonExpectationWith`, lifting via `nonsmoothValue` when `s ≠ []`. -/
def evalPoissonExpectation (cfg : EvalConfig) (s : Shape) (vlam : Carrier s)
    (vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)) : Carrier s :=
  let p := cfg.prec
  let pWork := p + 32
  let eval1D := eval1DAtWork s vf
  let lamI := (Carrier.valInterval s vlam).shiftLeft 32
  let res :=
    match lamI.hi with
    | .finite u =>
        if !lamI.lo.isNonneg || lamI.isEmpty then SInterval.realLine
        else
          match inferPolyGrowth pWork cfg.gaussOrder eval1D with
          | none => SInterval.realLine
          | some (cI, m) =>
              let lamUp := ⌈BinaryGrid.toRat pWork u⌉.toNat
              let nCut := max cfg.poissonTerms (4 * lamUp + 2 * m + 16)
              let fI : Nat → SInterval := fun k =>
                (Carrier.valInterval s (vf [] (Carrier.ofSInterval s (SInterval.ofInt p k)))).shiftLeft 32
              Smooth.Probability.poissonExpectationWith p nCut lamI cI m fI
    | _ => SInterval.realLine
  Carrier.nonsmooth s res

/-- Raw unary real operation evaluator on `Carrier s`. -/
def evalUnaryOpRaw (cfg : EvalConfig) (s : Shape) : UnaryOp → Carrier s → Carrier s
  | .neg, a => Carrier.neg s a
  | .recip, a => Carrier.recip cfg.prec s a
  | .exp, a => Carrier.exp cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .log, a => Carrier.log cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .sqrt, a => Carrier.sqrt cfg.prec s a
  | .sin, a => Carrier.sin cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .cos, a => Carrier.cos cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .tan, a => Carrier.tan cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .atan, a => Carrier.atan cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .asin, a => Carrier.liftUnaryInterval (SInterval.asin cfg.prec (SInterval.defaultTerms cfg.prec)) s a
  | .acos, a => Carrier.liftUnaryInterval (SInterval.acos cfg.prec (SInterval.defaultTerms cfg.prec)) s a
  | .sinh, a => Carrier.sinh cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .cosh, a => Carrier.cosh cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .tanh, a => Carrier.tanh cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .asinh, a => Carrier.liftUnaryInterval (SInterval.asinh cfg.prec (SInterval.defaultTerms cfg.prec)) s a
  | .acosh, a => Carrier.liftUnaryInterval (SInterval.acosh cfg.prec (SInterval.defaultTerms cfg.prec)) s a
  | .atanh, a => Carrier.liftUnaryInterval (SInterval.atanh cfg.prec (SInterval.defaultTerms cfg.prec)) s a
  | .abs, a => Carrier.abs s a
  | .relu, a => Carrier.max s (Carrier.zero s) a
  | .erf, a => Smooth.Probability.erf cfg.prec (SInterval.defaultTerms cfg.prec) s a
  | .gamma, a => Carrier.liftUnaryInterval (Smooth.Probability.gammaFn cfg.prec) s a
  | .logGamma, a => Carrier.liftUnaryInterval (Smooth.Probability.logGamma cfg.prec) s a

/-- Evaluate a unary real operation on `Carrier s`, safely marking non-fully-smooth parametric
    inputs (`s = d :: ds`) as non-smooth value enclosures without wasting jet work. -/
def evalUnaryOp (cfg : EvalConfig) : (s : Shape) → UnaryOp → Carrier s → Carrier s
  | [], op, a => evalUnaryOpRaw cfg [] op a
  | d :: ds, op, a =>
      if Carrier.isFullySmooth (d :: ds) a then evalUnaryOpRaw cfg (d :: ds) op a
      else Carrier.nonsmooth (d :: ds)
        (evalUnaryOpRaw cfg [] op (Carrier.valInterval (d :: ds) a))

/-- Raw binary real operation evaluator on `Carrier s`. -/
def evalBinaryOpRaw (cfg : EvalConfig) (s : Shape) : BinaryOp → Carrier s → Carrier s → Carrier s
  | .add, a, b => Carrier.add s a b
  | .sub, a, b => Carrier.sub s a b
  | .mul, a, b => Carrier.mul cfg.prec s a b
  | .div, a, b => Carrier.div cfg.prec s a b
  | .max, a, b => Carrier.max s a b
  | .min, a, b => Carrier.min s a b
  | .positivePow, a, b => Carrier.positivePow cfg.prec s a b

/-- Evaluate a binary real operation on `Carrier s`, propagating full parametric smoothness cleanly. -/
def evalBinaryOp (cfg : EvalConfig) : (s : Shape) → BinaryOp → Carrier s → Carrier s → Carrier s
  | [], op, a, b => evalBinaryOpRaw cfg [] op a b
  | d :: ds, .max, a, b => Carrier.max (d :: ds) a b
  | d :: ds, .min, a, b => Carrier.min (d :: ds) a b
  | d :: ds, op, a, b =>
      if Carrier.isFullySmooth (d :: ds) a && Carrier.isFullySmooth (d :: ds) b then
        evalBinaryOpRaw cfg (d :: ds) op a b
      else Carrier.nonsmooth (d :: ds)
        (evalBinaryOpRaw cfg [] op (Carrier.valInterval (d :: ds) a) (Carrier.valInterval (d :: ds) b))

/-- Evaluate natural power `a ^ n` on `Carrier s`. -/
def evalPowNat (p : Nat) : (s : Shape) → Carrier s → Nat → Carrier s
  | [], a, n => Carrier.pow p [] a n
  | d :: ds, a, 0 => Carrier.pow p (d :: ds) a 0
  | d :: ds, a, n + 1 =>
      if Carrier.isFullySmooth (d :: ds) a then Carrier.pow p (d :: ds) a (n + 1)
      else Carrier.nonsmooth (d :: ds)
        (SInterval.pow p (Carrier.valInterval (d :: ds) a) (n + 1))

/-- Evaluate `n`-th derivative `dⁿf/dxⁿ(vx)` on `Carrier s`. -/
def evalDeriv (cfg : EvalConfig) : (s : Shape) → (n : Nat) →
    ((ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)) → Carrier s → Carrier s
  | [], n, vf, vx => Carrier.extractDeriv cfg.prec n (vf [n] (Carrier.varAt' cfg.prec n [] vx))
  | d :: ds, n, vf, vx =>
      let j := vf [n] (Carrier.varAt' cfg.prec n (d :: ds) vx)
      let res := Carrier.extractDeriv cfg.prec n j
      if Carrier.isFullySmooth (n :: d :: ds) j then res
      else Carrier.nonsmooth (d :: ds) (Carrier.valInterval (d :: ds) res)

/-- Raw definite integral on `[0, 1]` dispatching between Riemann (`quadOrder = 0`) and
    higher-order Taylor quadrature (`quadOrder > 0`). -/
def evalIntegral01Raw (cfg : EvalConfig) (s : Shape)
    (vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)) : Carrier s :=
  match cfg.quadOrder with
  | 0 =>
      let fC := fun I => vf [] (Carrier.ofSInterval s I)
      Smooth.Integral.integral01Carrier cfg.prec cfg.quadDepth s fC
  | _ =>
      let fMid a b := vf [cfg.quadOrder]
        (Carrier.varBox cfg.prec cfg.quadOrder (Smooth.Integral.midInterval a b))
      let fCell a b := vf [cfg.quadOrder + 1]
        (Carrier.varBox cfg.prec (cfg.quadOrder + 1) ⟨.finite a, .finite b⟩)
      Smooth.Integral.integral01TaylorCarrier cfg.prec cfg.quadOrder cfg.quadDepth s fMid fCell

theorem evalIntegral01Raw_zero {cfg : EvalConfig} {s : Shape}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    (h : cfg.quadOrder = 0) :
    evalIntegral01Raw cfg s vf =
      Smooth.Integral.integral01Carrier cfg.prec cfg.quadDepth s
        (fun I => vf [] (Carrier.ofSInterval s I)) := by
  rcases cfg with ⟨prec, quadDepth, quadOrder, optSteps, rootSteps, gaussOrder, gaussRadius,
    gaussDepth, poissonTerms, gammaRadius, gammaDepth⟩
  simp only at h
  subst h
  rfl

theorem evalIntegral01Raw_succ {cfg : EvalConfig} {s : Shape}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)} {m : Nat}
    (h : cfg.quadOrder = m + 1) :
    evalIntegral01Raw cfg s vf =
      Smooth.Integral.integral01TaylorCarrier cfg.prec (m + 1) cfg.quadDepth s
        (fun a b => vf [m + 1]
          (Carrier.varBox cfg.prec (m + 1) (Smooth.Integral.midInterval a b)))
        (fun a b => vf [m + 1 + 1]
          (Carrier.varBox cfg.prec (m + 1 + 1) ⟨.finite a, .finite b⟩)) := by
  rcases cfg with ⟨prec, quadDepth, quadOrder, optSteps, rootSteps, gaussOrder, gaussRadius,
    gaussDepth, poissonTerms, gammaRadius, gammaDepth⟩
  simp only at h
  subst h
  rfl

/-- Complete computable presheaf evaluator for all 43 `Smooth.Lang.Term` constructors. -/
def eval (cfg : EvalConfig) (s : Shape) :
    {Γ : List STy} → {τ : STy} → Term Γ τ → EvalEnv cfg s Γ → Val cfg s τ
  | _, _, .var m, env => env.lookup m
  | _, _, .lam body, env => fun ext arg =>
      eval cfg (ext ++ s) body (.cons arg (env.liftPrefix ext s))
  | _, _, .app f a, env => (eval cfg s f env) [] (eval cfg s a env)
  | _, _, .letE e body, env => eval cfg s body (.cons (eval cfg s e env) env)
  | _, _, .unitLit, _ => ()
  | _, _, .pair a b, env => (eval cfg s a env, eval cfg s b env)
  | _, _, .fst p, env => (eval cfg s p env).1
  | _, _, .snd p, env => (eval cfg s p env).2
  | _, _, .ratLit q, _ => Carrier.ofRat cfg.prec s q
  | _, _, .pi, _ => Carrier.pi cfg.prec (SInterval.defaultTerms cfg.prec) s
  | _, _, .intLit n, _ => n
  | _, _, .intToReal e, env => Carrier.ofSInterval s (SInterval.ofInt cfg.prec (eval cfg s e env))
  | _, _, .intAdd a b, env => eval cfg s a env + eval cfg s b env
  | _, _, .intSub a b, env => eval cfg s a env - eval cfg s b env
  | _, _, .intMul a b, env => eval cfg s a env * eval cfg s b env
  | _, _, .intLe a b, env => decide (eval cfg s a env ≤ eval cfg s b env)
  | _, _, .intEq a b, env => decide (eval cfg s a env = eval cfg s b env)
  | _, _, .boolLit b, _ => b
  | _, _, .ifBool c t e, env => if eval cfg s c env then eval cfg s t env else eval cfg s e env
  | _, _, .natRec n z step, env =>
      let vz := eval cfg s z env
      let vstep := eval cfg s step env
      Nat.rec vz (fun k acc => (vstep [] (k : Int)) [] acc) n
  | _, _, .unaryOp op e, env => evalUnaryOp cfg s op (eval cfg s e env)
  | _, _, .binaryOp op a b, env => evalBinaryOp cfg s op (eval cfg s a env) (eval cfg s b env)
  | _, _, .powNat n e, env => evalPowNat cfg.prec s (eval cfg s e env) n
  | _, _, .sboolLit b, _ =>
      if b then Carrier.one cfg.prec s else Carrier.neg s (Carrier.one cfg.prec s)
  | _, _, .ltReal a b, env => Carrier.sub s (eval cfg s b env) (eval cfg s a env)
  | _, _, .gtReal a b, env => Carrier.sub s (eval cfg s a env) (eval cfg s b env)
  | _, _, .sNot x, env => Carrier.neg s (eval cfg s x env)
  | _, _, .sAnd a b, env => Carrier.min s (eval cfg s a env) (eval cfg s b env)
  | _, _, .sOr a b, env => Carrier.max s (eval cfg s a env) (eval cfg s b env)
  | _, _, .deriv f x, env => evalDeriv cfg s 1 (eval cfg s f env) (eval cfg s x env)
  | _, _, .nthDeriv n f x, env => evalDeriv cfg s n (eval cfg s f env) (eval cfg s x env)
  | _, _, .integral01 f, env =>
      let vf := eval cfg s f env
      let res := evalIntegral01Raw cfg s vf
      if Carrier.isFullySmooth s res then res
      else Carrier.nonsmooth s (Carrier.valInterval s res)
  | _, _, .max01 f, env =>
      let vf := eval cfg s f env
      let fI := fun I => Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))
      let f1 := fun I => Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I))
      Carrier.nonsmooth s (Smooth.Optimize.max01 cfg.prec cfg.optSteps fI f1)
  | _, _, .min01 f, env =>
      let vf := eval cfg s f env
      let fI := fun I => Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))
      let f1 := fun I => Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I))
      Carrier.nonsmooth s (Smooth.Optimize.min01 cfg.prec cfg.optSteps fI f1)
  | _, _, .argmax01 f, env =>
      let vf := eval cfg s f env
      let fI := fun I => Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))
      let f1 := fun I => Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I))
      Carrier.nonsmooth s (Smooth.Optimize.argmax01 cfg.prec cfg.optSteps fI f1)
  | _, _, .argmin01 f, env =>
      let vf := eval cfg s f env
      let fI := fun I => Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))
      let f1 := fun I => Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I))
      Carrier.nonsmooth s (Smooth.Optimize.argmin01 cfg.prec cfg.optSteps fI f1)
  | _, _, .forall01 p, env =>
      let vp := eval cfg s p env
      let pI := fun I => Carrier.valInterval s (vp [] (Carrier.ofSInterval s I))
      Carrier.nonsmooth s (Smooth.Optimize.forall01 cfg.prec cfg.optSteps pI)
  | _, _, .exists01 p, env =>
      let vp := eval cfg s p env
      let pI := fun I => Carrier.valInterval s (vp [] (Carrier.ofSInterval s I))
      Carrier.nonsmooth s (Smooth.Optimize.exists01 cfg.prec cfg.optSteps pI)
  | _, _, .cutRoot f, env =>
      let vf := eval cfg s f env
      let fI := fun I => Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))
      let dfI := fun I =>
        Carrier.extractDeriv cfg.prec 1
          (Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I)))
      let f0 := fI (SInterval.point 0)
      let res :=
        if Smooth.Root.isNonposInterval f0 then SInterval.zero
        else Smooth.Root.cutRoot cfg.prec cfg.rootSteps fI dfI
      Carrier.nonsmooth s res
  | _, _, .firstRoot f, env =>
      let vf := eval cfg s f env
      let fI := fun I => Carrier.valInterval s (vf [] (Carrier.ofSInterval s I))
      let dfI := fun I =>
        Carrier.extractDeriv cfg.prec 1
          (Carrier.collapseTail 1 s (vf [1] (Carrier.varBox cfg.prec 1 I)))
      let r := Smooth.Root.firstRoot cfg.prec (min cfg.rootSteps 12) cfg.rootSteps fI dfI
      let res := if r.status == .positive then SInterval.zero else r.bracket
      Carrier.nonsmooth s res
  | _, _, .gaussianIntegral f, env => evalGaussianIntegral cfg s (eval cfg s f env)
  | _, _, .gammaExpectation α f, env =>
      evalGammaExpectation cfg s (eval cfg s α env) (eval cfg s f env)
  | _, _, .poissonExpectation rate f, env =>
      evalPoissonExpectation cfg s (eval cfg s rate env) (eval cfg s f env)

/-! ### 5. Fundamental Logical Relation (`ValSound`, `EnvSound`) -/

/-- Local `C^∞` smoothness guard attached to `d :: ds` real/sbool presheaf values. -/
def ValSmooth : (s : Shape) → Carrier s → DomPoint s → (DomPoint s → ℝ) → Prop
  | [], _, _, _ => True
  | d :: ds, c, x₀, f =>
      Carrier.isFullySmooth (d :: ds) c = true → LocalContDiff (d :: ds) x₀ f

/-- Kripke logical relation linking computable `Val cfg s τ` with `DomPoint s → τ.denote`. -/
def ValSound (cfg : EvalConfig) (p : Nat) :
    (s : Shape) → (τ : STy) → DomPoint s → Val cfg s τ → (DomPoint s → τ.denote) → Prop
  | _, .unit, _, _, _ => True
  | [], .real, x₀, c, f => SoundAt p [] c x₀ f
  | d :: ds, .real, x₀, c, f => SoundAt p (d :: ds) c x₀ f ∧ ValSmooth (d :: ds) c x₀ f
  | [], .sbool, x₀, c, f => SoundAt p [] c x₀ f
  | d :: ds, .sbool, x₀, c, f => SoundAt p (d :: ds) c x₀ f ∧ ValSmooth (d :: ds) c x₀ f
  | _, .int, x₀, n, f => f =ᶠ[nhds x₀] (fun _ => n)
  | _, .bool, x₀, b, f => f =ᶠ[nhds x₀] (fun _ => b)
  | s, .prod α β, x₀, v, f =>
      ValSound cfg p s α x₀ v.1 (fun y => (f y).1) ∧
      ValSound cfg p s β x₀ v.2 (fun y => (f y).2)
  | s, .fn α β, x₀, vf, f =>
      ∀ (ext : Shape) (y₀ : DomPoint (ext ++ s))
        (a : Val cfg (ext ++ s) α) (g : DomPoint (ext ++ s) → α.denote),
        DomPoint.dropPrefix ext s y₀ = x₀ →
        ValSound cfg p (ext ++ s) α y₀ a g →
        ValSound cfg p (ext ++ s) β y₀ (vf ext a)
          (fun y => (f (DomPoint.dropPrefix ext s y)) (g y))

theorem ValSound.soundAt_real {cfg : EvalConfig} {p : Nat} :
    {s : Shape} → {x₀ : DomPoint s} → {c : Carrier s} → {f : DomPoint s → ℝ} →
    ValSound cfg p s .real x₀ c f → SoundAt p s c x₀ f
  | [], _, _, _, h => h
  | _ :: _, _, _, _, h => h.1

theorem ValSound.soundAt_sbool {cfg : EvalConfig} {p : Nat} :
    {s : Shape} → {x₀ : DomPoint s} → {c : Carrier s} → {f : DomPoint s → ℝ} →
    ValSound cfg p s .sbool x₀ c f → SoundAt p s c x₀ f
  | [], _, _, _, h => h
  | _ :: _, _, _, _, h => h.1

theorem ValSound.contDiffOn_of_real {cfg : EvalConfig} {p : Nat} :
    {s : Shape} → {x₀ : DomPoint s} → {c : Carrier s} → {f : DomPoint s → ℝ} →
    ValSound cfg p s .real x₀ c f → Carrier.isFullySmooth s c = true → LocalContDiff s x₀ f
  | [], _, _, f, _, _ => localContDiff_of_nil f
  | _ :: _, _, _, _, h, hsm => h.2 hsm

theorem ValSound.contDiffOn_of_sbool {cfg : EvalConfig} {p : Nat} :
    {s : Shape} → {x₀ : DomPoint s} → {c : Carrier s} → {f : DomPoint s → ℝ} →
    ValSound cfg p s .sbool x₀ c f → Carrier.isFullySmooth s c = true → LocalContDiff s x₀ f
  | [], _, _, f, _, _ => localContDiff_of_nil f
  | _ :: _, _, _, _, h, hsm => h.2 hsm

theorem valSound_of_real {cfg : EvalConfig} {p : Nat} :
    {s : Shape} → {x₀ : DomPoint s} → {c : Carrier s} → {f : DomPoint s → ℝ} →
    SoundAt p s c x₀ f → ValSmooth s c x₀ f → ValSound cfg p s .real x₀ c f
  | [], _, _, _, h1, _ => h1
  | _ :: _, _, _, _, h1, h2 => ⟨h1, h2⟩

theorem valSound_of_sbool {cfg : EvalConfig} {p : Nat} :
    {s : Shape} → {x₀ : DomPoint s} → {c : Carrier s} → {f : DomPoint s → ℝ} →
    SoundAt p s c x₀ f → ValSmooth s c x₀ f → ValSound cfg p s .sbool x₀ c f
  | [], _, _, _, h1, _ => h1
  | _ :: _, _, _, _, h1, h2 => ⟨h1, h2⟩

theorem valSmooth_nonsmoothValue {s : Shape} {I : SInterval}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} :
    ValSmooth s (Carrier.nonsmooth s I) x₀ f := by
  cases s with
  | nil => trivial
  | cons d ds =>
      intro hsm
      rw [Carrier.isFullySmooth_nonsmooth] at hsm
      exact Bool.noConfusion hsm

theorem valSound_nonsmooth_real {cfg : EvalConfig} {p : Nat} {s : Shape} {I : SInterval}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} (h : SInterval.mem p (f x₀) I) :
    ValSound cfg p s .real x₀ (Carrier.nonsmooth s I) f :=
  valSound_of_real (Carrier.soundAt_nonsmooth h) valSmooth_nonsmoothValue

theorem valSound_nonsmooth_sbool {cfg : EvalConfig} {p : Nat} {s : Shape} {I : SInterval}
    {x₀ : DomPoint s} {f : DomPoint s → ℝ} (h : SInterval.mem p (f x₀) I) :
    ValSound cfg p s .sbool x₀ (Carrier.nonsmooth s I) f :=
  valSound_of_sbool (Carrier.soundAt_nonsmooth h) valSmooth_nonsmoothValue

theorem valSound_ofSInterval {cfg : EvalConfig} {p : Nat} {s : Shape} {I : SInterval} {c : ℝ}
    (hc : SInterval.mem p c I) (x₀ : DomPoint s) :
    ValSound cfg p s .real x₀ (Carrier.ofSInterval s I) (fun _ => c) := by
  refine valSound_of_real (Carrier.soundAt_ofSInterval hc x₀) ?_
  cases s with
  | nil => trivial
  | cons _ _ => intro _; exact localContDiff_const c

private theorem valSound_of_real_ext (cfg : EvalConfig) (p : Nat) :
    ∀ (s' : Shape) {x₀ : DomPoint s'} {c : Carrier s'} {f : DomPoint s' → ℝ},
    SoundAt p s' c x₀ f →
    (Carrier.isFullySmooth s' c = true → LocalContDiff s' x₀ f) →
    ValSound cfg p s' .real x₀ c f
  | [], _, _, _, h1, _ => h1
  | _ :: _, _, _, _, h1, h2 => ⟨h1, h2⟩

private theorem valSound_of_sbool_ext (cfg : EvalConfig) (p : Nat) :
    ∀ (s' : Shape) {x₀ : DomPoint s'} {c : Carrier s'} {f : DomPoint s' → ℝ},
    SoundAt p s' c x₀ f →
    (Carrier.isFullySmooth s' c = true → LocalContDiff s' x₀ f) →
    ValSound cfg p s' .sbool x₀ c f
  | [], _, _, _, h1, _ => h1
  | _ :: _, _, _, _, h1, h2 => ⟨h1, h2⟩

theorem valSound_varBox {cfg : EvalConfig} {p : Nat} (d : Nat) {ds : Shape} {I : SInterval}
    {t₀ : ℝ} {y₀ : DomPoint ds} (ht : SInterval.mem p t₀ I) :
    ValSound cfg p (d :: ds) .real (t₀, y₀) (Carrier.varBox p d I) (fun (t, _) => t) := by
  refine ⟨Carrier.soundAt_varBox d ht, fun _ => ?_⟩
  exact localContDiff_of_open isOpen_univ trivial
    (contDiff_fst.contDiffOn.congr (by rintro ⟨_, _⟩ _; rfl))

/-- Environment soundness: every de Bruijn variable satisfies `ValSound`. -/
def EnvSound (cfg : EvalConfig) (p : Nat) (s : Shape) (x₀ : DomPoint s)
    {Γ : List STy} (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ) : Prop :=
  ∀ {σ : STy} (m : Member σ Γ),
    ValSound cfg p s σ x₀ (env.lookup m) (fun y => (envDen y).lookup m)

theorem EnvSound.nil {cfg : EvalConfig} {p : Nat} {s : Shape} {x₀ : DomPoint s}
    (envDen : DomPoint s → DenoteEnv []) : EnvSound cfg p s x₀ .nil envDen :=
  fun m => nomatch m

theorem EnvSound.cons {cfg : EvalConfig} {p : Nat} {s : Shape} {x₀ : DomPoint s}
    {τ : STy} {Γ : List STy}
    {v : Val cfg s τ} {env : EvalEnv cfg s Γ}
    {vDen : DomPoint s → τ.denote} {envDen : DomPoint s → DenoteEnv Γ}
    (hv : ValSound cfg p s τ x₀ v vDen)
    (henv : EnvSound cfg p s x₀ env envDen) :
    EnvSound cfg p s x₀ (.cons v env) (fun y => .cons (vDen y) (envDen y)) := by
  intro σ m
  cases m with
  | here => exact hv
  | there m' => exact henv m'

theorem valSound_congr {cfg : EvalConfig} {p : Nat} {s : Shape} {τ : STy}
    {x₀ : DomPoint s} {v : Val cfg s τ} {f g : DomPoint s → τ.denote}
    (hfg : f =ᶠ[nhds x₀] g) (hf : ValSound cfg p s τ x₀ v f) :
    ValSound cfg p s τ x₀ v g := by
  induction τ generalizing s with
  | unit => trivial
  | real =>
      cases s with
      | nil => exact soundAt_congr hfg hf
      | cons _ _ =>
          exact ⟨soundAt_congr hfg hf.1, fun hsm => localContDiff_congr hfg.symm (hf.2 hsm)⟩
  | sbool =>
      cases s with
      | nil => exact soundAt_congr hfg hf
      | cons _ _ =>
          exact ⟨soundAt_congr hfg hf.1, fun hsm => localContDiff_congr hfg.symm (hf.2 hsm)⟩
  | int => exact hfg.symm.trans hf
  | bool => exact hfg.symm.trans hf
  | prod α β iha ihb =>
      refine ⟨iha (hfg.mono fun _ h => congrArg Prod.fst h) hf.1,
              ihb (hfg.mono fun _ h => congrArg Prod.snd h) hf.2⟩
  | fn α β _ ihb =>
      intro ext y₀ a arg hdrop ha
      have hf' := hf ext y₀ a arg hdrop ha
      have hdrop_cont : ContinuousAt (DomPoint.dropPrefix ext s) y₀ :=
        (continuous_dropPrefix ext s).continuousAt
      have hev_drop : (fun y => f (DomPoint.dropPrefix ext s y)) =ᶠ[nhds y₀]
          (fun y => g (DomPoint.dropPrefix ext s y)) := by
        have hp : f =ᶠ[nhds (DomPoint.dropPrefix ext s y₀)] g := by
          rw [hdrop]
          exact hfg
        exact hdrop_cont.eventually hp
      exact ihb (hev_drop.mono fun y h => congrFun h (arg y)) hf'

private theorem valSound_castShape {cfg : EvalConfig} {p : Nat} {s₁ s₂ : Shape} (h : s₁ = s₂)
    {τ : STy} {x₀ : DomPoint s₂} {v : Val cfg s₁ τ} {f : DomPoint s₂ → τ.denote}
    (hv : ValSound cfg p s₁ τ (h.symm ▸ x₀) v (fun y => f (h ▸ y))) :
    ValSound cfg p s₂ τ x₀ (Val.castShape h v) f := by
  cases h
  exact hv

theorem valSound_liftPrefix {cfg : EvalConfig} {p : Nat} (ext s : Shape) {τ : STy}
    {x₀ : DomPoint (ext ++ s)} {v : Val cfg s τ} {f : DomPoint s → τ.denote}
    (hv : ValSound cfg p s τ (DomPoint.dropPrefix ext s x₀) v f) :
    ValSound cfg p (ext ++ s) τ x₀ (Val.liftPrefix ext s v)
      (fun y => f (DomPoint.dropPrefix ext s y)) := by
  induction τ with
  | unit => trivial
  | real =>
      refine valSound_of_real_ext cfg p (ext ++ s) (soundAt_liftPrefix ext s hv.soundAt_real) ?_
      intro hsm
      exact localContDiff_dropPrefix ext s
        (hv.contDiffOn_of_real (isFullySmooth_liftPrefix ext s v hsm))
  | sbool =>
      refine valSound_of_sbool_ext cfg p (ext ++ s) (soundAt_liftPrefix ext s hv.soundAt_sbool) ?_
      intro hsm
      exact localContDiff_dropPrefix ext s
        (hv.contDiffOn_of_sbool (isFullySmooth_liftPrefix ext s v hsm))
  | int =>
      have hcont : ContinuousAt (DomPoint.dropPrefix ext s) x₀ :=
        (continuous_dropPrefix ext s).continuousAt
      exact hcont.eventually hv
  | bool =>
      have hcont : ContinuousAt (DomPoint.dropPrefix ext s) x₀ :=
        (continuous_dropPrefix ext s).continuousAt
      exact hcont.eventually hv
  | prod α β iha ihb =>
      rcases v with ⟨va, vb⟩
      exact ⟨iha hv.1, ihb hv.2⟩
  | fn α β _ _ =>
      intro ext' y₀ arg g hdrop harg
      have hassoc : (ext' ++ ext) ++ s = ext' ++ (ext ++ s) := List.append_assoc ext' ext s
      have hdrop_assoc :
          DomPoint.dropPrefix (ext' ++ ext) s (hassoc.symm ▸ y₀) =
            DomPoint.dropPrefix ext s x₀ := by
        rw [dropPrefix_append_assoc ext' ext s y₀, hdrop]
      have harg' : ValSound cfg p ((ext' ++ ext) ++ s) α (hassoc.symm ▸ y₀)
          (Val.castShape hassoc.symm arg) (fun y => g (hassoc ▸ y)) := by
        refine valSound_castShape hassoc.symm ?_
        have heq_y0 : hassoc.symm.symm ▸ (hassoc.symm ▸ y₀) = y₀ :=
          domPoint_cast_cancel_l hassoc y₀
        have heq_fn : (fun y => g (hassoc ▸ (hassoc.symm ▸ y))) = g := by
          funext y
          rw [domPoint_cast_cancel_l hassoc y]
        simpa [heq_y0, heq_fn] using harg
      have hres := hv (ext' ++ ext) (hassoc.symm ▸ y₀)
        (Val.castShape hassoc.symm arg) (fun y => g (hassoc ▸ y)) hdrop_assoc harg'
      refine valSound_castShape hassoc ?_
      have heq_fn :
          (fun y : DomPoint ((ext' ++ ext) ++ s) =>
            (f (DomPoint.dropPrefix ext s (DomPoint.dropPrefix ext' (ext ++ s) (hassoc ▸ y))))
              (g (hassoc ▸ y))) =
            (fun y => (f (DomPoint.dropPrefix (ext' ++ ext) s y)) (g (hassoc ▸ y))) := by
        funext y
        have hdp := dropPrefix_append_assoc ext' ext s (hassoc ▸ y)
        have heq_y : (hassoc.symm ▸ (hassoc ▸ y)) = y :=
          domPoint_cast_cancel_r hassoc y
        rw [heq_y] at hdp
        rw [hdp]
      simpa [heq_fn] using hres

theorem envSound_liftPrefix {cfg : EvalConfig} {p : Nat} (ext s : Shape)
    {Γ : List STy} {x₀ : DomPoint (ext ++ s)} {y₀ : DomPoint s}
    (hdrop : DomPoint.dropPrefix ext s x₀ = y₀)
    {env : EvalEnv cfg s Γ} {envDen : DomPoint s → DenoteEnv Γ}
    (henv : EnvSound cfg p s y₀ env envDen) :
    EnvSound cfg p (ext ++ s) x₀ (env.liftPrefix ext s)
      (fun y => envDen (DomPoint.dropPrefix ext s y)) := by
  intro σ m
  rw [EvalEnv.lookup_liftPrefix]
  subst hdrop
  exact valSound_liftPrefix ext s (henv m)

theorem envSound_wk {cfg : EvalConfig} {p : Nat} {s : Shape} {x₀ : DomPoint s}
    {Γ Δ : List STy} (w : Wk Γ Δ) {env : EvalEnv cfg s Δ} {envDen : DomPoint s → DenoteEnv Δ}
    (henv : EnvSound cfg p s x₀ env envDen) :
    EnvSound cfg p s x₀ (env.wk w) (fun y => (envDen y).wk w) := by
  intro σ m
  rw [← EvalEnv.lookup_wk w m env]
  have hden : (fun y => ((envDen y).wk w).lookup m) =
      (fun y => (envDen y).lookup (Member.wk w m)) := by
    funext y
    exact (DenoteEnv.lookup_wk w m (envDen y)).symm
  rw [hden]
  exact henv (Member.wk w m)

/-! ### 6. Pure Fragment and Regularity Predicate (`IsPureTerm`, `TermRegular`) -/

/-- Decidable check identifying terms free of compact/root global primitives.
    All pure/elementary/higher-order-derivative/unbounded-expectation terms satisfy
    `TermRegular = True` unconditionally. -/
def IsPureTerm : {Γ : List STy} → {τ : STy} → Term Γ τ → Bool
  | _, _, .var _ => true
  | _, _, .lam body => IsPureTerm body
  | _, _, .app f a => IsPureTerm f && IsPureTerm a
  | _, _, .letE e body => IsPureTerm e && IsPureTerm body
  | _, _, .unitLit => true
  | _, _, .pair a b => IsPureTerm a && IsPureTerm b
  | _, _, .fst p => IsPureTerm p
  | _, _, .snd p => IsPureTerm p
  | _, _, .ratLit _ => true
  | _, _, .pi => true
  | _, _, .intLit _ => true
  | _, _, .intToReal e => IsPureTerm e
  | _, _, .intAdd a b => IsPureTerm a && IsPureTerm b
  | _, _, .intSub a b => IsPureTerm a && IsPureTerm b
  | _, _, .intMul a b => IsPureTerm a && IsPureTerm b
  | _, _, .intLe a b => IsPureTerm a && IsPureTerm b
  | _, _, .intEq a b => IsPureTerm a && IsPureTerm b
  | _, _, .boolLit _ => true
  | _, _, .ifBool c t e => IsPureTerm c && IsPureTerm t && IsPureTerm e
  | _, _, .natRec _ z step => IsPureTerm z && IsPureTerm step
  | _, _, .unaryOp _ e => IsPureTerm e
  | _, _, .binaryOp _ a b => IsPureTerm a && IsPureTerm b
  | _, _, .powNat _ e => IsPureTerm e
  | _, _, .sboolLit _ => true
  | _, _, .ltReal a b => IsPureTerm a && IsPureTerm b
  | _, _, .gtReal a b => IsPureTerm a && IsPureTerm b
  | _, _, .sNot x => IsPureTerm x
  | _, _, .sAnd a b => IsPureTerm a && IsPureTerm b
  | _, _, .sOr a b => IsPureTerm a && IsPureTerm b
  | _, _, .deriv f x => IsPureTerm f && IsPureTerm x
  | _, _, .nthDeriv _ f x => IsPureTerm f && IsPureTerm x
  | _, _, .gaussianIntegral f => IsPureTerm f
  | _, _, .gammaExpectation α f => IsPureTerm α && IsPureTerm f
  | _, _, .poissonExpectation rate f => IsPureTerm rate && IsPureTerm f
  | _, _, _ => false

/-- Parametric smoothness condition required when `evalIntegral01Raw` runs smoothly:
    at `s = []` only `ContinuousOn` on `A`; at `s = d :: ds` local `ContDiffOn ℝ ∞` on
    an open product `U_x ×ˢ U` covering `A × {y₀}`. -/
abbrev IntegralSmoothCond : (s : Shape) → (ℝ × DomPoint s → ℝ) → Set ℝ → DomPoint s → Prop
  | [], f, A, () => ContinuousOn (fun x => f (x, ())) A
  | d :: ds, f, A, y₀ =>
      ∃ U_x : Set ℝ, ∃ U : Set (DomPoint (d :: ds)),
        IsOpen U_x ∧ A ⊆ U_x ∧ U ∈ nhds y₀ ∧ ContDiffOn ℝ ∞ f (U_x ×ˢ U)

theorem paramSmoothOn_of_integralSmoothCond {s : Shape} {f : ℝ × DomPoint s → ℝ}
    {A : Set ℝ} {y₀ : DomPoint s} (h : IntegralSmoothCond s f A y₀) :
    Smooth.Integral.ParamSmoothOn s f A y₀ := by
  cases s with
  | nil => cases y₀; exact h
  | cons _ _ =>
      rcases h with ⟨_, _, _, hAx, hU, hcd⟩
      exact Smooth.Integral.paramSmoothOn_of_contDiffOn hU (hcd.mono (Set.prod_mono_left hAx))

theorem paramTaylorSmoothOn_of_integralSmoothCond (n : Nat) {s : Shape}
    {f : ℝ × DomPoint s → ℝ} {A : Set ℝ} {y₀ : DomPoint s} (h : IntegralSmoothCond s f A y₀) :
    Smooth.Integral.ParamTaylorSmoothOn n s f A y₀ := by
  cases s with
  | nil => cases y₀; exact h
  | cons _ _ =>
      rcases h with ⟨U_x, _, hUx, hAx, hU, hcd⟩
      exact Smooth.Integral.paramTaylorSmoothOn_of_contDiffOn hUx hAx hU hcd

theorem localContDiff_integral01_of_integralSmoothCond {d : Nat} {ds : Shape}
    {f : ℝ × DomPoint (d :: ds) → ℝ} {y₀ : DomPoint (d :: ds)}
    (h : IntegralSmoothCond (d :: ds) f (Set.Icc (0 : ℝ) 1) y₀) :
    LocalContDiff (d :: ds) y₀ (fun y => ∫ x in (0 : ℝ)..1, f (x, y)) := by
  rcases h with ⟨_, U, _, h01, hU, hcd⟩
  obtain ⟨V, hVsub, hVopen, hyV⟩ := mem_nhds_iff.mp hU
  have hcd_swap : ContDiffOn ℝ ∞
      (Function.uncurry fun (y : DomPoint (d :: ds)) (x : ℝ) => f (x, y))
      (V ×ˢ Set.uIcc (0 : ℝ) 1) := by
    refine hcd.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn ?_
    rintro ⟨y, x⟩ ⟨hy, hx⟩
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact ⟨h01 hx, hVsub hy⟩
  have hint := ContDiffOn.parametric_intervalIntegral (μ := volume) (n := (⊤ : ℕ∞)) hVopen hcd_swap
  exact localContDiff_of_open hVopen hyV hint

/-- Domain restriction on a function's real argument. `none` means every sound argument. -/
def DomGuard : Option (Set ℝ) → (α : STy) → α.denote → Prop
  | some A, .real, v => v ∈ A
  | _, _, _ => True

/-- Soundness of a function on arguments whose value lies in `A`. Non-function types and
    non-real arguments keep the ordinary relation. -/
def RestrictedSound (cfg : EvalConfig) (p : Nat) (A : Set ℝ) :
    (s : Shape) → (τ : STy) → DomPoint s → Val cfg s τ → (DomPoint s → τ.denote) → Prop
  | s, .fn .real β, x₀, vf, f =>
      ∀ (ext : Shape) (y₀ : DomPoint (ext ++ s))
        (a : Val cfg (ext ++ s) .real) (g : DomPoint (ext ++ s) → ℝ),
        DomPoint.dropPrefix ext s y₀ = x₀ →
        ValSound cfg p (ext ++ s) .real y₀ a g →
        g y₀ ∈ A →
        ValSound cfg p (ext ++ s) β y₀ (vf ext a)
          (fun y => (f (DomPoint.dropPrefix ext s y)) (g y))
  | s, τ, x₀, v, f => ValSound cfg p s τ x₀ v f

/-- `ValSound`, optionally restricted to a domain for a function's real argument. -/
def ValSoundOn (cfg : EvalConfig) (p : Nat) :
    Option (Set ℝ) → (s : Shape) → (τ : STy) → DomPoint s → Val cfg s τ →
      (DomPoint s → τ.denote) → Prop
  | none, s, τ, x₀, v, f => ValSound cfg p s τ x₀ v f
  | some A, s, τ, x₀, v, f => RestrictedSound cfg p A s τ x₀ v f

theorem ValSoundOn.toValSound {cfg : EvalConfig} {p : Nat} {s : Shape} {τ : STy}
    {x₀ : DomPoint s} {v : Val cfg s τ} {f : DomPoint s → τ.denote}
    (h : ValSoundOn cfg p none s τ x₀ v f) : ValSound cfg p s τ x₀ v f := h

theorem ValSoundOn.of_valSound {cfg : EvalConfig} {p : Nat} {dom : Option (Set ℝ)} {s : Shape}
    {τ : STy} {x₀ : DomPoint s} {v : Val cfg s τ} {f : DomPoint s → τ.denote}
    (h : ValSound cfg p s τ x₀ v f) : ValSoundOn cfg p dom s τ x₀ v f := by
  cases dom with
  | none => exact h
  | some A =>
      cases τ with
      | fn α β =>
          cases α with
          | real =>
              intro ext y₀ a g hdrop ha _
              exact h ext y₀ a g hdrop ha
          | _ => exact h
      | _ => exact h

/-- Structural regularity side-condition predicate indexed by evaluation environment. -/
def TermRegularOn (cfg : EvalConfig) (s : Shape) (x₀ : DomPoint s) (dom : Option (Set ℝ)) :
    {Γ : List STy} → {τ : STy} → Term Γ τ → EvalEnv cfg s Γ → (DomPoint s → DenoteEnv Γ) → Prop
  | _, _, .var _, _, _ => True
  | _, _, .lam body, env, envDen =>
      ∀ (ext : Shape) (y₀ : DomPoint (ext ++ s))
        (varg : Val cfg (ext ++ s) _) (argDen : DomPoint (ext ++ s) → _),
        DomPoint.dropPrefix ext s y₀ = x₀ →
        ValSound cfg cfg.prec (ext ++ s) _ y₀ varg argDen →
        DomGuard dom _ (argDen y₀) →
        TermRegularOn cfg (ext ++ s) y₀ none body (.cons varg (env.liftPrefix ext s))
          (fun y => .cons (argDen y) (envDen (DomPoint.dropPrefix ext s y)))
  | _, _, .app f a, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧ TermRegularOn cfg s x₀ none a env envDen
  | _, _, .letE e body, env, envDen =>
      TermRegularOn cfg s x₀ none e env envDen ∧
      TermRegularOn cfg s x₀ none body (.cons (eval cfg s e env) env)
        (fun y => .cons (e.denote (envDen y)) (envDen y))
  | _, _, .unitLit, _, _ => True
  | _, _, .pair a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .fst p, env, envDen => TermRegularOn cfg s x₀ none p env envDen
  | _, _, .snd p, env, envDen => TermRegularOn cfg s x₀ none p env envDen
  | _, _, .ratLit _, _, _ => True
  | _, _, .pi, _, _ => True
  | _, _, .intLit _, _, _ => True
  | _, _, .intToReal e, env, envDen => TermRegularOn cfg s x₀ none e env envDen
  | _, _, .intAdd a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .intSub a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .intMul a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .intLe a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .intEq a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .boolLit _, _, _ => True
  | _, _, .ifBool c t e, env, envDen =>
      TermRegularOn cfg s x₀ none c env envDen ∧
      if eval cfg s c env then TermRegularOn cfg s x₀ none t env envDen
      else TermRegularOn cfg s x₀ none e env envDen
  | _, _, .natRec _ z step, env, envDen =>
      TermRegularOn cfg s x₀ none z env envDen ∧ TermRegularOn cfg s x₀ none step env envDen
  | _, _, .unaryOp _ e, env, envDen => TermRegularOn cfg s x₀ none e env envDen
  | _, _, .binaryOp _ a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .powNat _ e, env, envDen => TermRegularOn cfg s x₀ none e env envDen
  | _, _, .sboolLit _, _, _ => True
  | _, _, .ltReal a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .gtReal a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .sNot x, env, envDen => TermRegularOn cfg s x₀ none x env envDen
  | _, _, .sAnd a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .sOr a b, env, envDen =>
      TermRegularOn cfg s x₀ none a env envDen ∧ TermRegularOn cfg s x₀ none b env envDen
  | _, _, .deriv f x, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧ TermRegularOn cfg s x₀ none x env envDen
  | _, _, .nthDeriv _ f x, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧ TermRegularOn cfg s x₀ none x env envDen
  | _, _, .integral01 f, env, envDen =>
      TermRegularOn cfg s x₀ (some (Set.Icc (0 : ℝ) 1)) f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1) ∧
      (Carrier.isFullySmooth s (evalIntegral01Raw cfg s (eval cfg s f env)) = true →
        IntegralSmoothCond s
          (fun q : ℝ × DomPoint s => (f.denote (envDen q.2)) q.1) (Set.Icc (0 : ℝ) 1) x₀)
  | _, _, .max01 f, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)
  | _, _, .min01 f, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)
  | _, _, .argmax01 f, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)
  | _, _, .argmin01 f, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)
  | _, _, .forall01 p, env, envDen =>
      TermRegularOn cfg s x₀ none p env envDen ∧
      ContinuousOn (fun t => (p.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)
  | _, _, .exists01 p, env, envDen =>
      TermRegularOn cfg s x₀ none p env envDen ∧
      ContinuousOn (fun t => (p.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)
  | _, _, .cutRoot f, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1) ∧
      DifferentiableOn ℝ (fun t => (f.denote (envDen x₀)) t) (Set.Ioo (0 : ℝ) 1) ∧
      (MonotoneOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1) ∨
       AntitoneOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1)) ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, (f.denote (envDen x₀)) t ≤ 0
  | _, _, .firstRoot f, env, envDen =>
      TermRegularOn cfg s x₀ none f env envDen ∧
      ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1) ∧
      DifferentiableOn ℝ (fun t => (f.denote (envDen x₀)) t) (Set.Ioo (0 : ℝ) 1) ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, (f.denote (envDen x₀)) t ≤ 0
  | _, _, .gaussianIntegral f, env, envDen => TermRegularOn cfg s x₀ none f env envDen
  | _, _, .gammaExpectation α f, env, envDen =>
      TermRegularOn cfg s x₀ none α env envDen ∧ TermRegularOn cfg s x₀ none f env envDen
  | _, _, .poissonExpectation rate f, env, envDen =>
      TermRegularOn cfg s x₀ none rate env envDen ∧ TermRegularOn cfg s x₀ none f env envDen

/-- Regularity for every sound argument. -/
abbrev TermRegularWith (cfg : EvalConfig) (s : Shape) (x₀ : DomPoint s) {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ) : Prop :=
  TermRegularOn cfg s x₀ none t env envDen

/-- Regularity for every argument implies regularity on any restricted domain. -/
theorem TermRegularOn.of_with {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {dom : Option (Set ℝ)} {Γ : List STy} {τ : STy} {t : Term Γ τ}
    {env : EvalEnv cfg s Γ} {envDen : DomPoint s → DenoteEnv Γ}
    (h : TermRegularWith cfg s x₀ t env envDen) : TermRegularOn cfg s x₀ dom t env envDen := by
  cases t with
  | lam body =>
      intro ext y₀ varg argDen hdrop hv _
      exact h ext y₀ varg argDen hdrop hv trivial
  | _ => exact h

theorem termRegularWith_of_isPureTerm {cfg : EvalConfig} {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (hpure : IsPureTerm t = true) :
    ∀ (s : Shape) (x₀ : DomPoint s) (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ),
      TermRegularWith cfg s x₀ t env envDen := by
  induction t with
  | var _ => intros; trivial
  | lam body ih =>
      intro s x₀ env envDen ext y₀ varg argDen _ _ _
      exact ih hpure (ext ++ s) y₀ _ _
  | app f a ihf iha =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨ihf hpure.1 s x₀ env envDen, iha hpure.2 s x₀ env envDen⟩
  | letE e body ihe ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨ihe hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ _ _⟩
  | unitLit => intros; trivial
  | pair a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | fst p ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | snd p ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | ratLit _ => intros; trivial
  | pi => intros; trivial
  | intLit _ => intros; trivial
  | intToReal e ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | intAdd a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | intSub a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | intMul a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | intLe a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | intEq a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | boolLit _ => intros; trivial
  | ifBool c t e ihc iht ihe =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      refine ⟨ihc hpure.1.1 s x₀ env envDen, ?_⟩
      by_cases hcond : eval cfg s c env = true
      · simp only [hcond, ↓reduceIte]
        exact iht hpure.1.2 s x₀ env envDen
      · have hcond' : eval cfg s c env = false := Bool.eq_false_iff.mpr hcond
        simp only [hcond', Bool.false_eq_true, ↓reduceIte]
        exact ihe hpure.2 s x₀ env envDen
  | natRec _ z step ihz ihs =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨ihz hpure.1 s x₀ env envDen, ihs hpure.2 s x₀ env envDen⟩
  | unaryOp _ e ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | binaryOp _ a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | powNat _ e ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | sboolLit _ => intros; trivial
  | ltReal a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | gtReal a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | sNot x ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | sAnd a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | sOr a b iha ihb =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihb hpure.2 s x₀ env envDen⟩
  | deriv f x ihf ihx =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨ihf hpure.1 s x₀ env envDen, ihx hpure.2 s x₀ env envDen⟩
  | nthDeriv _ f x ihf ihx =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨ihf hpure.1 s x₀ env envDen, ihx hpure.2 s x₀ env envDen⟩
  | integral01 _ => simp [IsPureTerm] at hpure
  | max01 _ => simp [IsPureTerm] at hpure
  | min01 _ => simp [IsPureTerm] at hpure
  | argmax01 _ => simp [IsPureTerm] at hpure
  | argmin01 _ => simp [IsPureTerm] at hpure
  | forall01 _ => simp [IsPureTerm] at hpure
  | exists01 _ => simp [IsPureTerm] at hpure
  | cutRoot _ => simp [IsPureTerm] at hpure
  | firstRoot _ => simp [IsPureTerm] at hpure
  | gaussianIntegral f ih => intro s x₀ env envDen; exact ih hpure s x₀ env envDen
  | gammaExpectation α f iha ihf =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨iha hpure.1 s x₀ env envDen, ihf hpure.2 s x₀ env envDen⟩
  | poissonExpectation rate f ihr ihf =>
      intro s x₀ env envDen
      simp only [IsPureTerm, Bool.and_eq_true] at hpure
      exact ⟨ihr hpure.1 s x₀ env envDen, ihf hpure.2 s x₀ env envDen⟩

/-- Clean term-level regularity predicate: identically `True` (`trivial`) for all pure terms
    (`IsPureTerm t = true`), and records minimal Mathlib conditions on global primitives. -/
def TermRegular (cfg : EvalConfig) (s : Shape) {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (envDen : DomPoint s → DenoteEnv Γ) : Prop :=
  if IsPureTerm t then True
  else ∀ (x₀ : DomPoint s) (env : EvalEnv cfg s Γ),
    EnvSound cfg cfg.prec s x₀ env envDen →
    TermRegularWith cfg s x₀ t env envDen

theorem termRegular_of_isPureTerm {cfg : EvalConfig} {s : Shape} {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (hpure : IsPureTerm t = true) (envDen : DomPoint s → DenoteEnv Γ) :
    TermRegular cfg s t envDen := by
  simp [TermRegular, hpure]

theorem termRegularWith_of_termRegular {cfg : EvalConfig} {s : Shape} {Γ : List STy} {τ : STy}
    {t : Term Γ τ} {x₀ : DomPoint s} {env : EvalEnv cfg s Γ} {envDen : DomPoint s → DenoteEnv Γ}
    (henv : EnvSound cfg cfg.prec s x₀ env envDen)
    (hreg : TermRegular cfg s t envDen) :
    TermRegularWith cfg s x₀ t env envDen := by
  unfold TermRegular at hreg
  by_cases hp : IsPureTerm t = true
  · exact termRegularWith_of_isPureTerm t hp s x₀ env envDen
  · have hpf : IsPureTerm t = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hreg
    exact hreg x₀ env henv


end Smooth.Lang
