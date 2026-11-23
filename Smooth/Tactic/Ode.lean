module

public import Smooth.Tactic.Box
public meta import Smooth.Tactic.Box
public meta import Smooth.Dynamics.Flow
public meta import Lean

@[expose] public section

/-!
# Surface Tactic for Validated ODEs (`Smooth.Tactic.Ode`)

`smooth_ode` proves that a polynomial initial value problem has a solution with a stated endpoint
enclosure:

```
example : ∃ y : ℝ → Fin 2 → ℝ, y 0 = ![1, 0] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y ![y t 1, -y t 0] (Set.Icc 0 1) t) ∧
    (0.54 ≤ y 1 0 ∧ y 1 0 ≤ 0.541) := by
  smooth_ode
```

Compiled code searches for a step count and Taylor order, then the kernel checks the chosen run.
-/

namespace Smooth.Dynamics.Flow

open Smooth.Multi

/-- A point start state. -/
def startSt {n : ℕ} (x₀ : Fin n → ℚ) : St := List.ofFn fun i => (x₀ i, 0)

theorem ode_explicit {n : ℕ} {f : Fin n → MExpr n} {h B : ℚ} {p prec fuel N : ℕ}
    {x₀ tlo thi : Fin n → ℚ}
    (hc : odeCheck f h p prec fuel N (startSt x₀) (fun _ => -B) (fun _ => B) tlo thi = true) :
    ∃ y : ℝ → Fin n → ℝ, y 0 = (fun i => (x₀ i : ℝ)) ∧
      IsSolOn (field f) y 0 (((N + 1 : ℕ) : ℝ) * h) ∧
      Within tlo thi (y (((N + 1 : ℕ) : ℝ) * h)) := by
  have hx : InBox (cOf (n := n) (startSt x₀)) (rOf (startSt x₀)) fun i => (x₀ i : ℝ) := by
    intro i
    simp [cOf, rOf, startSt]
  obtain ⟨y, hy0, hy, _, hE⟩ := ode_certified hc hx
  exact ⟨y, hy0, hy, hE⟩

end Smooth.Dynamics.Flow

namespace Smooth.Tactic.OdeTactic

public meta section

open Lean Meta Elab Tactic
open Smooth.Tactic.BoxTactic

/-- Entries of a vector literal. -/
partial def vecEntries (e : Expr) : MetaM (Array Expr) := do
  let e := (← instantiateMVars e).consumeMData
  match e.getAppFnArgs with
  | (``Matrix.vecCons, #[_, _, a, rest]) => return #[a] ++ (← vecEntries rest)
  | (``Matrix.vecEmpty, _) => return #[]
  | _ => throwError "smooth_ode: expected a vector literal, got{indentExpr e}"

/-- The value of a `Fin` numeral. -/
def finLit? (e : Expr) : MetaM (Option Nat) := do
  match e.consumeMData.getAppFnArgs with
  | (``OfNat.ofNat, #[_, k, _]) =>
      match ← whnf k with
      | .lit (.natVal v) => return some v
      | _ => return none
  | (``Zero.zero, _) => return some 0
  | (``One.one, _) => return some 1
  | _ => return none

/-- Reads `y a i` as a coordinate. -/
def coordOf? (y a e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  unless e.getAppFn == y && e.getAppNumArgs == 2 do return none
  let args := e.getAppArgs
  unless ← isDefEq args[0]! a do return none
  finLit? args[1]!

/-- Conjuncts of a proposition. -/
partial def conjuncts (e : Expr) : Array Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``And, #[a, b]) => conjuncts a ++ conjuncts b
  | _ => #[e]

/-- Evaluates a closed Boolean check with compiled code. -/
def evalBool (e : Expr) : MetaM Bool := unsafe evalExpr Bool (mkConst ``Bool) e

/-- The parsed initial value problem. -/
structure Problem where
  dim : Nat
  start : Array Rat
  field : Array Term
  T : Rat
  timeExpr : Expr
  lo : Array (Option Rat)
  hi : Array (Option Rat)

/-- Parses the goal. -/
def parseGoal (goal : Expr) : MetaM Problem := do
  let goal := (← instantiateMVars goal).consumeMData
  let (``Exists, #[_, body]) := goal.getAppFnArgs
    | throwError "smooth_ode: the goal must start with `∃ y`"
  lambdaBoundedTelescope body 1 fun ys inner => do
    let y := ys[0]!
    let (``And, #[initial, rest]) := inner.consumeMData.getAppFnArgs
      | throwError "smooth_ode: expected `y 0 = ![...] ∧ ...`"
    let (``And, #[ode, ends]) := rest.consumeMData.getAppFnArgs
      | throwError "smooth_ode: expected an ODE and endpoint bounds"
    let (``Eq, #[_, _, startV]) := initial.consumeMData.getAppFnArgs
      | throwError "smooth_ode: expected an initial condition"
    let startEs ← vecEntries startV
    let mut start := #[]
    for s in startEs do
      let some q ← constQ? s | throwError "smooth_ode: the start must be rational{indentExpr s}"
      start := start.push q
    let dim := start.size
    forallBoundedTelescope ode (some 2) fun bs odeBody => do
      unless bs.size == 2 do throwError "smooth_ode: expected `∀ t ∈ Set.Icc 0 T, ...`"
      let t := bs[0]!
      let args := odeBody.consumeMData.getAppArgs
      unless odeBody.consumeMData.isAppOf ``HasDerivWithinAt && args.size ≥ 4 do
        throwError "smooth_ode: expected `HasDerivWithinAt y ![...] (Set.Icc 0 T) t`"
      let fieldV := args[args.size - 3]!
      let dom := args[args.size - 2]!
      let (``Set.Icc, #[_, _, t0, timeExpr]) := dom.consumeMData.getAppFnArgs
        | throwError "smooth_ode: the time domain must be `Set.Icc 0 T`"
      unless (← constQ? t0) == some 0 do throwError "smooth_ode: the time domain must start at 0"
      let some T ← constQ? timeExpr | throwError "smooth_ode: the final time must be rational"
      unless 0 < T do throwError "smooth_ode: the final time must be positive"
      let fieldEs ← vecEntries fieldV
      unless fieldEs.size == dim do throwError "smooth_ode: start and field sizes differ"
      let mut field : Array Term := #[]
      for c in fieldEs do
        let (stx, _) ← (reifyWith (fun e => coordOf? y t e) c).run #[]
        field := field.push stx
      let mut lo : Array (Option Rat) := .replicate dim none
      let mut hi : Array (Option Rat) := .replicate dim none
      for c in conjuncts ends do
        let (``LE.le, #[_, _, a, b]) := c.consumeMData.getAppFnArgs
          | throwError "smooth_ode: endpoint bounds must use `≤`{indentExpr c}"
        if let some i ← coordOf? y timeExpr b then
          let some q ← constQ? a | throwError "smooth_ode: bound must be rational{indentExpr a}"
          lo := lo.set! i (some (match lo[i]! with | some p => max p q | none => q))
        else if let some i ← coordOf? y timeExpr a then
          let some q ← constQ? b | throwError "smooth_ode: bound must be rational{indentExpr b}"
          hi := hi.set! i (some (match hi[i]! with | some p => min p q | none => q))
        else
          throwError "smooth_ode: unsupported endpoint bound{indentExpr c}"
      return { dim, start, field, T, timeExpr, lo, hi }

/-- A tube large enough never to be the binding constraint on a stated problem. -/
def tubeBound (P : Problem) : Rat :=
  let bounds := P.start ++ P.lo.filterMap id ++ P.hi.filterMap id
  2 ^ 20 * (1 + bounds.foldl (fun acc q => max acc |q|) 0)

/-- Proves the goal. -/
def runOde : TacticM Unit := withMainContext do
  let P ← parseGoal (← getMainTarget)
  let B := tubeBound P
  let nLit := Syntax.mkNumLit (toString P.dim)
  let F ← vecSyntax P.field
  let startV ← vecSyntax (← P.start.mapM fun q => ratSyntax q)
  let bSyn ← ratSyntax B
  let loV ← vecSyntax (← P.lo.mapM fun q => ratSyntax (q.getD (-B)))
  let hiV ← vecSyntax (← P.hi.mapM fun q => ratSyntax (q.getD B))
  let T ← Term.exprToSyntax P.timeExpr
  for steps in [8, 16, 32, 64, 128] do
    for order in [4, 6, 8] do
      let h : Rat := P.T / steps
      let hSyn ← ratSyntax h
      let pLit := Syntax.mkNumLit (toString order)
      let nStep := Syntax.mkNumLit (toString (steps - 1))
      let check ← `(Smooth.Dynamics.Flow.odeCheck
        ($F : Fin $nLit → Smooth.Multi.MExpr $nLit) $hSyn $pLit 40 24 $nStep
        (Smooth.Dynamics.Flow.startSt $startV) (fun _ => -$bSyn) (fun _ => $bSyn) $loV $hiV)
      let checkE ← Term.withSynthesize <| Term.elabTermEnsuringType check (mkConst ``Bool)
      let checkE ← instantiateMVars checkE
      unless ← evalBool checkE do continue
      let attempt ← `(tactic| (
        have hsmoothcheck : $check = true := by decide +kernel
        obtain ⟨y, hy0, hy, hE⟩ := Smooth.Dynamics.Flow.ode_explicit hsmoothcheck
        have htime : ((($nStep + 1 : ℕ) : ℝ) * (($hSyn : ℚ) : ℝ)) = $T := by norm_num
        rw [htime] at hy hE
        refine ⟨y, ?_, fun t ht => ?_, ?_⟩
        · rw [hy0]
          ext i
          fin_cases i <;> norm_num
        · have hf := hy t ht
          convert hf using 1
          ext i
          fin_cases i <;>
            simp only [Smooth.Dynamics.Flow.field, Smooth.Multi.MExpr.denote, Fin.isValue,
              Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
            push_cast <;> ring
        · simp only [Smooth.Dynamics.Flow.Within, Fin.forall_fin_succ] at hE
          norm_num at hE
          casesm* _ ∧ _
          and_intros <;> linarith))
      Term.withoutErrToSorry <| withoutRecover <| evalTactic attempt
      return
  throwError "smooth_ode: no run up to 128 steps and Taylor order 8 proves these bounds"

end

/-- Proves `∃ y, y 0 = ![...] ∧ (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y ![...] (Set.Icc 0 T) t) ∧
bounds` for a polynomial field, a rational start, and rational endpoint bounds. -/
elab "smooth_ode" : tactic => runOde

end Smooth.Tactic.OdeTactic

section Examples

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

end Examples
