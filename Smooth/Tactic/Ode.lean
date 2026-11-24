module

public import Smooth.Tactic.Box
public meta import Smooth.Tactic.Box
public meta import Smooth.Dynamics.Flow
public import Smooth.Dynamics.Lohner
public meta import Smooth.Dynamics.Lohner
public import Smooth.Dynamics.LiftOde
public meta import Smooth.Dynamics.LiftOde
public meta import Lean

@[expose] public section

/-!
# Surface Tactic for Validated ODEs (`Smooth.Tactic.Ode`)

`smooth_ode` proves that a polynomial initial value problem has a solution with a stated endpoint
enclosure. The start may be a box: goals of the form `∀ a, lo ≤ a → a ≤ hi → ∃ y, y 0 = ![a, …] ∧ …`
are accepted, and so is a conjunct `∀ t ∈ Set.Icc 0 T, lo ≤ y t i ∧ y t i ≤ hi` bounding the whole
trajectory. An uncertain parameter can be added as a state with zero derivative. When one run over
the start box is too loose, the tactic splits the box and proves each piece.

The field may use `Real.sin`, `Real.cos`, `Real.exp`, `Real.log`, and division, nested to any depth.
Each such term becomes an added polynomial state, inner terms first, and `Lift.lift_sound` transfers
the result back. The field may also mention the time `t`, which becomes an added state that starts
at `0` with derivative `1`, so forced systems such as `x'' = -x + sin t` are accepted.

On failure, the tactic reports its closest run: the time where a run stopped, or each endpoint
enclosure next to its target. An enclosure that lies outside a stated bound proves the goal false,
and the tactic says so at once. Set the environment variable `SMOOTH_ODE_LOG` to a file path to log
the search.

```
example : ∃ y : ℝ → Fin 2 → ℝ, y 0 = ![1, 0] ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y ![y t 1, -y t 0] (Set.Icc 0 1) t) ∧
    (0.54 ≤ y 1 0 ∧ y 1 0 ≤ 0.541) := by
  smooth_ode
```

Compiled code searches for a step count and Taylor order, then the kernel checks the chosen run.
Short runs use plain boxes. Longer runs use Lohner's moving frame, split into checkpoints that
compiled code computes and the kernel checks in one chain.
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

namespace Smooth.Dynamics.Lohner

open Smooth.Multi Smooth.Dynamics.Flow

theorem lode_box {n : ℕ} {f : Fin n → MExpr n} {h : ℚ} {p prec fuel N K : ℕ}
    {c r lo hi tlo thi : Fin n → ℚ} {T : LSt} {rest : List LSt} (x₀ : Fin n → ℝ) (hh : 0 ≤ h)
    (hK : rest.length + 1 = K) (hx : ∀ i, |x₀ i - (c i : ℝ)| ≤ (r i : ℝ))
    (hc : lodeCheck f h p prec fuel lo hi N (boxL c r) T rest tlo thi = true) :
    ∃ y : ℝ → Fin n → ℝ, y 0 = x₀ ∧
      IsSolOn (field f) y 0 ((K : ℝ) * (((N + 1 : ℕ) : ℝ) * h)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ((K : ℝ) * (((N + 1 : ℕ) : ℝ) * h)), Within lo hi (y t)) ∧
      Within tlo thi (y ((K : ℝ) * (((N + 1 : ℕ) : ℝ) * h))) := by
  subst hK
  exact_mod_cast lode_certified hh hc (mem_boxL hx)

end Smooth.Dynamics.Lohner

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

/-- A term of the field that becomes an added state variable. `kind` is 0 for a `sin`/`cos`
pair, 1 for `exp`, 2 for a reciprocal, and 3 for a `log` with the reciprocal of its argument.
`k2` is the second slot of a two-slot kind. -/
structure AtomInfo where
  kind : Nat
  arg : Expr
  /-- The argument as written, for messages. -/
  argStr : String
  g : Term
  k : Nat
  k2 : Nat
  deriving Inhabited

/-- Rewrites `a / b` with non-constant `b` as `a * b⁻¹`. -/
def splitDiv (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    match e.getAppFnArgs with
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
        if (← constQ? b).isSome then return .continue
        return .done (← mkAppM ``HMul.hMul #[a, ← mkAppM ``Inv.inv #[b]])
    | _ => return .continue)

/-- Reifies a coordinate of `y` at time `t`, or registers `sin`, `cos`, `exp`, `log`, or a
reciprocal as an added variable numbered from `dim`. An argument's own added variables are registered first, so a
nested term such as `sin (exp x)` gets a lower slot for `exp x`. The time `t` itself also gets a
slot, for a state that starts at `0` with derivative `1`. -/
partial def registerAtom (y t : Expr) (dim : Nat) (atomsRef : IO.Ref (Array AtomInfo))
    (slotsRef : IO.Ref Nat) (timeRef : IO.Ref (Option Nat)) (e : Expr) :
    StateT (Array Expr) MetaM (Option Nat) := do
  if let some i ← coordOf? y t e then return some i
  if e.consumeMData == t then
    if let some k ← timeRef.get then return some k
    let k := dim + (← slotsRef.get)
    slotsRef.modify (· + 1)
    timeRef.set (some k)
    return some k
  let (kind, arg, isCos) ← match e.consumeMData.getAppFnArgs with
    | (``Real.sin, #[a]) => pure (0, a, false)
    | (``Real.cos, #[a]) => pure (0, a, true)
    | (``Real.exp, #[a]) => pure (1, a, false)
    | (``Inv.inv, #[_, _, a]) => pure (2, a, false)
    | (``Real.log, #[a]) => pure (3, a, false)
    | _ => return none
  if let some at_ := (← atomsRef.get).find? (fun a => a.kind == kind && a.arg == arg) then
    return some (if isCos then at_.k2 else at_.k)
  let (g, _) ← (reifyWith (registerAtom y t dim atomsRef slotsRef timeRef) arg).run #[]
  let k := dim + (← slotsRef.get)
  let k2 := if kind == 0 || kind == 3 then k + 1 else k
  slotsRef.modify (· + (if kind == 0 || kind == 3 then 2 else 1))
  let argStr := toString (← PrettyPrinter.ppExpr arg)
  atomsRef.modify (·.push { kind, arg, argStr, g, k, k2 })
  return some (if isCos then k2 else k)

/-- The parsed initial value problem. -/
structure Problem where
  dim : Nat
  /-- Lower bounds on the start; equal to `startHi` for a rational start. -/
  startLo : Array Rat
  startHi : Array Rat
  startExpr : Expr
  /-- The start coordinates as written in the goal. -/
  startEs : Array Expr
  field : Array Term
  T : Rat
  timeExpr : Expr
  lo : Array (Option Rat)
  hi : Array (Option Rat)
  /-- Bounds required on the whole trajectory, if the goal states any. -/
  tlo : Array (Option Rat)
  thi : Array (Option Rat)
  hasSafety : Bool
  /-- Added state variables, numbered from `dim`. -/
  atoms : Array AtomInfo
  slots : Nat
  /-- The added state that equals the time, if the field mentions `t`. -/
  timeSlot : Option Nat

/-- Adds the bound in `c` on a coordinate of `y` at `a` to `lo` and `hi`. Returns `false` if `c` is
not such a bound. -/
def addBound (y a c : Expr) (lo hi : Array (Option Rat)) :
    MetaM (Option (Array (Option Rat) × Array (Option Rat))) := do
  let (``LE.le, #[_, _, l, r]) := c.consumeMData.getAppFnArgs | return none
  if let some i ← coordOf? y a r then
    let some q ← constQ? l | throwError "smooth_ode: bound must be rational{indentExpr l}"
    return some (lo.set! i (some (match lo[i]! with | some p => max p q | none => q)), hi)
  else if let some i ← coordOf? y a l then
    let some q ← constQ? r | throwError "smooth_ode: bound must be rational{indentExpr r}"
    return some (lo, hi.set! i (some (match hi[i]! with | some p => min p q | none => q)))
  return none

/-- Parses the goal. Start coordinates are rationals or variables bounded by hypotheses. -/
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
    let mut startLo := #[]
    let mut startHi := #[]
    for s in startEs do
      if let some q ← constQ? s then
        startLo := startLo.push q
        startHi := startHi.push q
      else
        let (some l, some h) ← findBounds s
          | throwError "smooth_ode: no rational bounds on the start coordinate{indentExpr s}"
        startLo := startLo.push l
        startHi := startHi.push h
    let dim := startEs.size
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
      let atomsRef ← IO.mkRef (#[] : Array AtomInfo)
      let slotsRef ← IO.mkRef (0 : Nat)
      let timeRef ← IO.mkRef (none : Option Nat)
      let register := registerAtom y t dim atomsRef slotsRef timeRef
      let mut field : Array Term := #[]
      for c in fieldEs do
        let (stx, _) ← (reifyWith register (← splitDiv c)).run #[]
        field := field.push stx
      let atoms ← atomsRef.get
      let slots ← slotsRef.get
      let timeSlot ← timeRef.get
      let mut lo : Array (Option Rat) := .replicate dim none
      let mut hi : Array (Option Rat) := .replicate dim none
      let mut tlo : Array (Option Rat) := .replicate dim none
      let mut thi : Array (Option Rat) := .replicate dim none
      let mut hasSafety := false
      for c in conjuncts ends do
        if let some (l, h) ← addBound y timeExpr c lo hi then
          lo := l
          hi := h
        else if c.consumeMData.isForall then
          let (tl, th) ← forallBoundedTelescope c (some 2) fun ss sBody => do
            unless ss.size == 2 do
              throwError "smooth_ode: expected `∀ t ∈ Set.Icc 0 T, bounds`{indentExpr c}"
            let mut tl := tlo
            let mut th := thi
            for d in conjuncts sBody do
              let some (l, h) ← addBound y ss[0]! d tl th
                | throwError "smooth_ode: unsupported trajectory bound{indentExpr d}"
              tl := l
              th := h
            return (tl, th)
          tlo := tl
          thi := th
          hasSafety := true
        else
          throwError "smooth_ode: unsupported endpoint bound{indentExpr c}"
      let P : Problem :=
        { dim, startLo, startHi, startExpr := startV, startEs, field, T, timeExpr, lo, hi, tlo, thi,
          hasSafety, atoms, slots, timeSlot }
      return P

/-- A tube large enough never to be the binding constraint on a stated problem. -/
def tubeBound (P : Problem) : Rat :=
  let bounds := P.startLo ++ P.startHi ++ P.lo.filterMap id ++ P.hi.filterMap id ++
    P.tlo.filterMap id ++ P.thi.filterMap id ++ #[P.T]
  2 ^ 20 * (1 + bounds.foldl (fun acc q => max acc |q|) 0)

/-- The shared end of a proof: fix the time, then match the start, field, and bounds. -/
def finishTac : MetaM (TSyntax `tactic) :=
  `(tactic| (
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

/-- The end of a Lohner proof: the start, field, endpoint bounds, and trajectory bounds. -/
def finishLohner : MetaM (TSyntax `tactic) :=
  `(tactic| (
      rw [htime] at hy hW hE
      refine ⟨y, hy0, fun t ht => ?_, ?_⟩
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
        and_intros <;> first
          | linarith
          | (intro t ht
             have hs := hW t ht
             simp only [Smooth.Dynamics.Flow.Within, Fin.forall_fin_succ] at hs
             norm_num at hs
             casesm* _ ∧ _
             and_intros <;> linarith)))

/-- Appends a line to the file named by the environment variable `SMOOTH_ODE_LOG`, if set. Use it
to follow a long search, since Lean holds back messages until the tactic finishes. -/
def dbgLog (m : String) : IO Unit := do
  let some path ← IO.getEnv "SMOOTH_ODE_LOG" | return
  IO.FS.withFile path .append fun h => h.putStrLn m

/-- Runs a proof attempt, restoring the state if it fails. Returns why it failed, and logs it to
`SMOOTH_ODE_LOG`. -/
def tryAttempt (attempt : TSyntax `tactic) : TacticM (Option String) := do
  let saved ← saveState
  let errors : TacticM Nat := do
    return (← Core.getMessageLog).toList.countP (·.severity == .error)
  let before ← errors
  try
    Term.withoutErrToSorry <| withoutRecover <| evalTactic attempt
    -- An error inside a nested `by` can be logged rather than thrown.
    if (← errors) > before then
      let msgs := (← Core.getMessageLog).toList.filter (·.severity == .error)
      let last ← (msgs.drop before).mapM fun m => m.data.toString
      throwError "smooth_ode: a nested proof step failed: {last}"
    return none
  catch e =>
    let msg ← e.toMessageData.toString
    saved.restore
    dbgLog s!"attempt failed: {msg}"
    return some msg

/-- Syntax for a Lohner state. -/
def lstSyntax (S : Smooth.Dynamics.Lohner.LSt) : MetaM Term := do
  let m ← S.m.toArray.mapM ratSyntax
  let rows ← S.A.toArray.mapM fun r => do
    let xs ← r.toArray.mapM ratSyntax
    `([$xs,*])
  let u ← S.u.toArray.mapM ratSyntax
  `(({ m := [$m,*], A := [$rows,*], u := [$u,*] } : Smooth.Dynamics.Lohner.LSt))

/-- Rational bounds from compiled interval evaluation. -/
def evalBounds (stx : Term) : TacticM (Option (Rat × Rat)) := do
  let ty := mkApp (mkConst ``Option [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Rat) (mkConst ``Rat))
  try
    let e ← Term.withSynthesize <| Term.elabTermEnsuringType stx ty
    let e ← instantiateMVars e
    unsafe evalExpr (Option (Rat × Rat)) ty e
  catch _ => return none

/-- Syntax for a polynomial expression. -/
def mexprSyntax {n : Nat} : Smooth.Multi.MExpr n → MetaM Term
  | .const q => do `(Smooth.Multi.MExpr.const $(← ratSyntax q))
  | .var i => `(Smooth.Multi.MExpr.var $(Syntax.mkNumLit (toString i.val)))
  | .add a b => do `(Smooth.Multi.MExpr.add $(← mexprSyntax a) $(← mexprSyntax b))
  | .sub a b => do `(Smooth.Multi.MExpr.sub $(← mexprSyntax a) $(← mexprSyntax b))
  | .mul a b => do `(Smooth.Multi.MExpr.mul $(← mexprSyntax a) $(← mexprSyntax b))

/-- An atom's rows from compiled evaluation. -/
def evalRows (N : Nat) (stx : Term) : TacticM (Option (List (Smooth.Multi.MExpr N))) := do
  let ty := mkApp (mkConst ``List [0]) (mkApp (mkConst ``Smooth.Multi.MExpr) (mkNatLit N))
  try
    let e ← Term.withSynthesize <| Term.elabTermEnsuringType stx ty
    let e ← instantiateMVars e
    unsafe evalExpr (List (Smooth.Multi.MExpr N)) ty e
  catch _ => return none

/-! ### Failure reports -/

/-- `q` with `d` decimals, rounded down, or up if `up` is set. -/
def fmtFixed (q : Rat) (d : Nat) (up : Bool := false) : String := Id.run do
  let scaled := q * (10 : Rat) ^ d
  let z : Int := if up then scaled.ceil else scaled.floor
  let digits := (toString z.natAbs).toList
  let digits := List.replicate (d + 1 - digits.length) '0' ++ digits
  let ip := digits.take (digits.length - d)
  let fp := ((digits.drop (digits.length - d)).reverse.dropWhile (· == '0')).reverse
  return (if z < 0 then "-" else "") ++ String.ofList ip ++
    (if fp.isEmpty then "" else "." ++ String.ofList fp)

/-- Decimals needed to show `a` with four significant digits. -/
def sigDecimals (a : Rat) : Nat :=
  let a := if a < 0 then -a else a
  if a == 0 then 0 else ((List.range 16).find? fun d => a * (10 : Rat) ^ d ≥ 1000).getD 15

/-- A decimal with four significant digits, rounded down, or up if `up` is set. -/
def fmtQ (q : Rat) (up : Bool := false) : String := fmtFixed q (sigDecimals q) up

/-- A rational exactly: as a decimal if it terminates, otherwise as a fraction. -/
def fmtExact (q : Rat) : String :=
  match (List.range 21).find? fun d => (q * (10 : Rat) ^ d).den == 1 with
  | some d => fmtFixed q d
  | none => s!"{q.num}/{q.den}"

/-- An enclosure `[a, b]`, rounded outward, with enough decimals to show its width. -/
def fmtI (a b : Rat) : String :=
  let w := b - a
  let dw := if w ≤ 0 then 0 else ((List.range 16).find? fun d => w * (10 : Rat) ^ d ≥ 10).getD 15
  let d := max dw (max (sigDecimals a) (sigDecimals b))
  s!"[{fmtFixed a d}, {fmtFixed b d true}]"

/-- A stated interval, with missing sides open. -/
def fmtTarget (l u : Option Rat) : String :=
  let ls := match l with | some q => fmtExact q | none => "-∞"
  let us := match u with | some q => fmtExact q | none => "∞"
  s!"[{ls}, {us}]"

/-- What one failed attempt found. Higher `score` is closer to a proof: a run that reached the end
beats one that stopped, a smaller miss beats a larger one, and a later stop beats an earlier one. -/
structure Diag where
  score : Rat
  /-- The rigorous enclosure contradicts the goal. -/
  isFalse : Bool := false
  /-- The search stopped at the heartbeat limit. -/
  timedOut : Bool := false
  lines : Array String
  deriving Inhabited

/-- The better of two diagnoses. -/
def Diag.best (a b : Diag) : Diag :=
  if b.isFalse || (!a.isFalse && b.score > a.score) then b else a

/-- The coordinate enclosures of the first `n0` coordinates of a Lohner state. -/
def lhull (N n0 : Nat) (S : Smooth.Dynamics.Lohner.LSt) : Array (Rat × Rat) :=
  let r := Smooth.Dynamics.Lohner.hullR (n := N) (Smooth.Dynamics.Lohner.mat S.A)
    (Smooth.Dynamics.Lohner.vec S.u)
  (List.range n0).toArray.map fun i =>
    if h : i < N then
      let c := Smooth.Dynamics.Lohner.vec (n := N) S.m ⟨i, h⟩
      (c - r ⟨i, h⟩, c + r ⟨i, h⟩)
    else (0, 0)

/-- Runs up to `cnt` Lohner steps in compiled code, returning how many succeeded and the last state. -/
def evalProgress (N : Nat) (F : Term) (h : Rat) (order prec : Nat) (lo hi : Term) (cnt : Nat)
    (S : Term) : TacticM (Option (Nat × Smooth.Dynamics.Lohner.LSt)) := do
  let NLit := Syntax.mkNumLit (toString N)
  let stx ← `(Smooth.Dynamics.Lohner.lprogress ($F : Fin $NLit → Smooth.Multi.MExpr $NLit)
    $(← ratSyntax h) $(Syntax.mkNumLit (toString order)) $(Syntax.mkNumLit (toString prec)) 24
    $lo $hi $(Syntax.mkNumLit (toString cnt)) 0 $S)
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Smooth.Dynamics.Lohner.LSt)
  try
    let e ← Term.withSynthesize <| Term.elabTermEnsuringType stx ty
    let e ← instantiateMVars e
    unsafe evalExpr (Nat × Smooth.Dynamics.Lohner.LSt) ty e
  catch _ => return none

/-- Runs up to `cnt` steps in the tube `[lo, hi]` in compiled code, returning the first state whose
enclosure lies outside `[tlo, thi]`. -/
def evalExit (N : Nat) (F : Term) (h : Rat) (order prec : Nat) (lo hi tlo thi : Term) (cnt : Nat)
    (S : Term) : TacticM (Option (Nat × Smooth.Dynamics.Lohner.LSt)) := do
  let NLit := Syntax.mkNumLit (toString N)
  let stx ← `(Smooth.Dynamics.Lohner.lfindExit ($F : Fin $NLit → Smooth.Multi.MExpr $NLit)
    $(← ratSyntax h) $(Syntax.mkNumLit (toString order)) $(Syntax.mkNumLit (toString prec)) 24
    $lo $hi $tlo $thi $(Syntax.mkNumLit (toString cnt)) 0 $S)
  let pr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Smooth.Dynamics.Lohner.LSt)
  let ty := mkApp (mkConst ``Option [0]) pr
  try
    let e ← Term.withSynthesize <| Term.elabTermEnsuringType stx ty
    let e ← instantiateMVars e
    unsafe evalExpr (Option (Nat × Smooth.Dynamics.Lohner.LSt)) ty e
  catch _ => return none

/-- Evaluates a traced checkpoint plan with compiled code. -/
def evalTrace (stx : Term) :
    TacticM (Option (List Smooth.Dynamics.Lohner.LSt × Nat × Smooth.Dynamics.Lohner.LSt)) := do
  let lst := mkConst ``Smooth.Dynamics.Lohner.LSt
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) lst)
    (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) lst)
  try
    let e ← Term.withSynthesize <| Term.elabTermEnsuringType stx ty
    let e ← instantiateMVars e
    unsafe evalExpr (List Smooth.Dynamics.Lohner.LSt × Nat × Smooth.Dynamics.Lohner.LSt) ty e
  catch _ => return none

/-- Explains why the Lohner run with `steps` steps does not prove the goal. `F` is the field on `N`
coordinates, of which the first `P.dim` are the goal's. The run made `k` steps and ended at `S`.
`proofErr` is set when the numerical check
passed but building the proof failed. -/
def diagnoseLohner (P : Problem) (N : Nat) (F tloV thiV : Term) (steps order prec : Nat)
    (k : Nat) (S : Smooth.Dynamics.Lohner.LSt) (proofErr : Option String := none) :
    TacticM Diag := do
  let n0 := P.dim
  let B := tubeBound P
  let h : Rat := P.T / steps
  let head := s!"Closest run: Lohner, {steps} steps of order {order}."
  if k < steps then
    let tk := h * k
    let mut lines := #[head, s!"It stopped at t = {fmtQ tk} of {fmtQ P.T}, where:"]
    for (a, b) in lhull N n0 S, i in [0:n0] do
      lines := lines.push s!"  y {fmtQ tk} {i} ∈ {fmtI a b}"
    let mut isFalse := false
    let mut blocked := false
    if P.hasSafety then
      -- Retry the failing step without the trajectory bounds, to see whether they blocked it.
      let bigV ← vecSyntax (← (List.range N).toArray.mapM fun _ => ratSyntax B)
      let negV ← vecSyntax (← (List.range N).toArray.mapM fun _ => ratSyntax (-B))
      if let some (1, S') ← evalProgress N F h order prec negV bigV 1 (← lstSyntax S) then
        let t1 := h * (k + 1)
        for (a, b) in lhull N n0 S', i in [0:n0] do
          let l := P.tlo[i]!
          let u := P.thi[i]!
          let outside := (match l with | some l => b < l | none => false) ||
            (match u with | some u => u < a | none => false)
          let crosses := (match l with | some l => a < l | none => false) ||
            (match u with | some u => u < b | none => false)
          if outside then
            isFalse := true
            lines := lines.push s!"At t = {fmtQ t1}, y t {i} ∈ {fmtI a b}, which lies outside \
              its trajectory bound {fmtTarget l u}. The enclosure is rigorous, so the goal is false."
          else if crosses then
            blocked := true
            lines := lines.push s!"By t = {fmtQ t1}, y t {i} ∈ {fmtI a b}, which crosses its \
              trajectory bound {fmtTarget l u}. The bound may be false, or too tight to verify."
        unless isFalse || blocked do
          blocked := true
          lines := lines.push "The enclosure over the next step reaches past a trajectory bound. \
            The bound may be false, or too tight to verify."
        unless isFalse do
          -- Keep going without the trajectory bounds, looking for a rigorous counterexample.
          if let some (k', S'') ← evalExit N F h order prec negV bigV tloV thiV (steps - k)
              (← lstSyntax S) then
            let t' := h * (k + k')
            for (a, b) in lhull N n0 S'', i in [0:n0] do
              let l := P.tlo[i]!
              let u := P.thi[i]!
              if (match l with | some l => b < l | none => false) ||
                  (match u with | some u => u < a | none => false) then
                isFalse := true
                lines := #[head, s!"At t = {fmtQ t'}, y t {i} ∈ {fmtI a b}, which lies \
                  outside its trajectory bound {fmtTarget l u}. The enclosure is rigorous, so \
                  the goal is false."]
    unless isFalse || blocked do
      lines := lines.push "The enclosure grew too wide for a validated step. The solution may \
        blow up, or the start box may be too wide."
    return { score := tk / P.T, isFalse, lines }
  let mut lines := #[head]
  let mut isFalse := false
  let mut excess : Rat := 0
  for (a, b) in lhull N n0 S, i in [0:n0] do
    let l := P.lo[i]!
    let u := P.hi[i]!
    if l.isNone && u.isNone then continue
    let outside := (match l with | some l => b < l | none => false) ||
      (match u with | some u => u < a | none => false)
    let missLo := match l with | some l => max 0 (l - a) | none => 0
    let missHi := match u with | some u => max 0 (b - u) | none => 0
    if outside then
      isFalse := true
      lines := lines.push s!"y {fmtQ P.T} {i} ∈ {fmtI a b}, which lies outside the target \
        {fmtTarget l u}. The enclosure is rigorous, so the goal is false."
    else if missLo + missHi > 0 then
      excess := excess + missLo + missHi
      let wide : Bool := match l, u with | some l, some u => decide (b - a > u - l) | _, _ => false
      lines := lines.push (s!"y {fmtQ P.T} {i} ∈ {fmtI a b}, which is not inside the target \
        {fmtTarget l u}." ++ (if wide then " The enclosure is wider than the target, so the \
        bound may be too tight to verify." else " The true value may lie outside the target."))
  if let some msg := proofErr then
    lines := lines.push s!"Its enclosure fits the goal, but building the proof failed: {msg}"
  else if excess == 0 && !isFalse then
    lines := lines.push "Its enclosure fits the goal, but the run was not checked."
  return { score := 1 + 1 / (1 + excess), isFalse, lines }

/-- A failure that is the tactic's own fault rather than the goal's. -/
def internalDiag (what : String) : Diag :=
  { score := -1, lines := #[s!"Internal error: {what}. Please report this goal."] }

/-- Tries checkpointed Lohner runs of the lifted system, for a field with `sin`, `cos`, `exp`, or
division. Atoms are processed inside out: an atom's rows are computed from the field built so far,
which already has the rows of every added variable its argument uses. -/
def runLift (P : Problem) (bestRef : IO.Ref (Option Diag)) : TacticM (Option Diag) :=
    withMainContext do
  let say (m : String) : TacticM Unit := dbgLog m
  say "lifting"
  let n0 := P.dim
  let N := n0 + P.slots
  let NLit := Syntax.mkNumLit (toString N)
  let B := tubeBound P
  let zeroM ← `(Smooth.Multi.MExpr.const 0)
  -- atoms
  let mut atomStx : Array Term := #[]
  for a in P.atoms do
    let rule ← match a.kind with
      | 0 => `(Smooth.Dynamics.Lift.Rule.sincos)
      | 1 => `(Smooth.Dynamics.Lift.Rule.exp)
      | 2 => `(Smooth.Dynamics.Lift.Rule.inv)
      | _ => `(Smooth.Dynamics.Lift.Rule.log)
    let kL := Syntax.mkNumLit (toString a.k)
    let k2L := Syntax.mkNumLit (toString a.k2)
    let ks ← if a.k2 == a.k then `(![$kL]) else `(![$kL, $k2L])
    atomStx := atomStx.push (← `(({ rule := $rule, g := $(a.g), ks := $ks } :
      Smooth.Dynamics.Lift.Atom $NLit)))
  let atomsL ← `([$atomStx,*])
  -- the lifted field
  let oneM ← `(Smooth.Multi.MExpr.const 1)
  let mut rowsF : Array Term := P.field
  for a in P.atoms, aS in atomStx do
    if P.timeSlot == some rowsF.size then rowsF := rowsF.push oneM
    unless a.k == rowsF.size do return some (internalDiag "added states are out of order")
    let Gj ← vecSyntax (rowsF ++ .replicate (N - rowsF.size) zeroM)
    let some rs ← evalRows N
        (← `(Smooth.Dynamics.Lift.rowList ($Gj : Fin $NLit → Smooth.Multi.MExpr $NLit) $aS))
      | return some (internalDiag "an added state's equation could not be computed")
    for r in rs do rowsF := rowsF.push (← mexprSyntax r)
  if P.timeSlot == some rowsF.size then rowsF := rowsF.push oneM
  unless rowsF.size == N do return some (internalDiag "the lifted field has the wrong size")
  let F ← vecSyntax rowsF
  let F ← `(($F : Fin $NLit → Smooth.Multi.MExpr $NLit))
  -- start of the original coordinates, padded with zeros
  let zeroR ← `((0 : ℝ))
  let x0o ← vecSyntax ((← P.startEs.mapM fun e => Term.exprToSyntax e) ++ .replicate P.slots zeroR)
  let x0o ← `(($x0o : Fin $NLit → ℝ))
  let c0 := (List.range n0).toArray.map (fun i => (P.startLo[i]! + P.startHi[i]!) / 2) ++
    .replicate P.slots 0
  let r0 := (List.range n0).toArray.map (fun i => (P.startHi[i]! - P.startLo[i]!) / 2) ++
    .replicate P.slots 0
  let c0V ← vecSyntax (← c0.mapM fun q => (ratSyntax q : MetaM Term))
  let r0V ← vecSyntax (← r0.mapM fun q => (ratSyntax q : MetaM Term))
  -- start values and bounds for the added coordinates
  let mut vals : Array Term := .replicate P.slots zeroR
  let mut cA : Array Rat := .replicate P.slots 0
  let mut rA : Array Rat := .replicate P.slots 0
  let mut boundTacs : Array (TSyntax `tactic) := #[]
  let mut boundNames : Array Ident := #[]
  let mut nb := 0
  -- each coordinate as an elementary expression in the original coordinates
  let mut sigma : Array Term ← (List.range n0).toArray.mapM fun i =>
    `(Smooth.Multi.FExpr.var $(Syntax.mkNumLit (toString i)))
  let zeroF ← `(Smooth.Multi.FExpr.const 0)
  for a in P.atoms do
    -- the time starts at zero
    if P.timeSlot == some sigma.size then sigma := sigma.push zeroF
    let sV ← vecSyntax (sigma ++ .replicate (N - sigma.size) zeroF)
    let gF ← `(Smooth.Dynamics.Lift.substF ($sV : Fin $NLit → Smooth.Multi.FExpr $NLit)
      ($(a.g) : Smooth.Multi.MExpr $NLit))
    let parts : Array (Nat × Term) ← match a.kind with
      | 0 => pure #[(a.k, ← `(Smooth.Multi.FExpr.sin $gF)), (a.k2, ← `(Smooth.Multi.FExpr.cos $gF))]
      | 1 => pure #[(a.k, ← `(Smooth.Multi.FExpr.exp $gF))]
      | 2 => pure #[(N, gF), (a.k, ← `(Smooth.Multi.FExpr.div (.const 1) $gF))]
      | _ => pure #[(N, gF), (a.k, ← `(Smooth.Multi.FExpr.log $gF)),
          (a.k2, ← `(Smooth.Multi.FExpr.div (.const 1) $gF))]
    for (slot, eF) in parts do
      let v ← `(Smooth.Multi.FExpr.denote ($eF : Smooth.Multi.FExpr $NLit) $x0o)
      if slot != N then sigma := sigma.push eF
      say s!"bounding slot {slot}"
      let some (l, u) ← evalBounds (← `(Smooth.Multi.finBounds 40
          (Smooth.Multi.FExpr.eval 40 14 (Smooth.Multi.cellI 40 $c0V $r0V)
            ($eF : Smooth.Multi.FExpr $NLit))))
        | return some { score := -1, lines := #[s!"Could not bound {a.argStr} over the start \
            box."] }
      if slot == N then
        -- the argument of a reciprocal must stay away from zero
        unless 0 < l || u < 0 do
          return some { score := -1, lines := #[s!"The denominator {a.argStr} may be zero at \
            t = 0: over the start box it lies in {fmtI l u}."] }
      else
        vals := vals.set! (slot - n0) v
        cA := cA.set! (slot - n0) ((l + u) / 2)
        rA := rA.set! (slot - n0) ((u - l) / 2)
      let name := mkIdent (Name.mkSimple s!"hsmoothb{nb}")
      nb := nb + 1
      boundNames := boundNames.push name
      let lS ← ratSyntax l
      let uS ← ratSyntax u
      boundTacs := boundTacs.push (← `(tactic|
        have $name := Smooth.Dynamics.Lift.fbound (e := ($eF : Smooth.Multi.FExpr $NLit)) (p := 40)
          (terms := 14) (c := $c0V) (r := $r0V) (l := $lS) (u := $uS) (by decide +kernel)
          (x := $x0o)
          (by intro i; fin_cases i <;> (rw [abs_le]; constructor <;> (try norm_num) <;> linarith))))
  let x0 ← vecSyntax ((← P.startEs.mapM fun e => Term.exprToSyntax e) ++ vals)
  let x0 ← `(($x0 : Fin $NLit → ℝ))
  let center := (List.range n0).toArray.map (fun i => (P.startLo[i]! + P.startHi[i]!) / 2) ++ cA
  let radius := (List.range n0).toArray.map (fun i => (P.startHi[i]! - P.startLo[i]!) / 2) ++ rA
  let cV ← vecSyntax (← center.mapM fun q => (ratSyntax q : MetaM Term))
  let rV ← vecSyntax (← radius.mapM fun q => (ratSyntax q : MetaM Term))
  let pad (xs : Array (Option Rat)) (d : Rat) : MetaM Term := do
    vecSyntax (← (xs.map (·.getD d) ++ .replicate P.slots d).mapM fun q => (ratSyntax q : MetaM Term))
  let tloV ← pad P.tlo (-B)
  let thiV ← pad P.thi B
  let loV ← pad P.lo (-B)
  let hiV ← pad P.hi B
  let T ← Term.exprToSyntax P.timeExpr
  let yV ← vecSyntax (← (List.range n0).toArray.mapM fun i => do
    let iL := Syntax.mkNumLit (toString i)
    `(z t $iL))
  let holdsTac ← `(tactic| (
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals simp [Smooth.Multi.MExpr.denote, Smooth.Multi.FExpr.denote]
    all_goals
      rw [inv_mul_cancel₀]
      intro h0
      first
        | (simp only [Smooth.Multi.FExpr.denote, Smooth.Dynamics.Lift.denote_substF,
            Smooth.Multi.MExpr.denote, Fin.isValue, Matrix.cons_val] at *; norm_num at *; linarith)
        | skip))
  let mut factTacs : Array (TSyntax `tactic) := #[]
  for a in P.atoms, ai in [0:P.atoms.size] do
    let aS := atomStx[ai]!
    let name := mkIdent (Name.mkSimple s!"hsmoothl{ai}")
    if a.kind == 2 then
      factTacs := factTacs.push (← `(tactic|
        have $name := Smooth.Dynamics.Lift.inv_of_holds (hL $aS (by simp) t ht)))
    else if a.kind == 3 then
      -- Only `log`; the reciprocal slot is not in the user's field.
      factTacs := factTacs.push (← `(tactic|
        have $name := Smooth.Dynamics.Lift.log_of_holds (hL $aS (by simp) t ht)))
    else
      factTacs := factTacs.push (← `(tactic| have $name := hL $aS (by simp) t ht))
    factTacs := factTacs.push (← `(tactic|
      simp only [Smooth.Dynamics.Lift.holds_sincos, Smooth.Dynamics.Lift.holds_exp,
        Smooth.Multi.MExpr.denote, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] at $name:ident))
  let mut factNames : Array Ident := (List.range P.atoms.size).toArray.map fun ai =>
    mkIdent (Name.mkSimple s!"hsmoothl{ai}")
  if let some k := P.timeSlot then
    let kL := Syntax.mkNumLit (toString k)
    let tn := mkIdent (Name.mkSimple "hsmoothtime")
    factTacs := #[← `(tactic| have $tn : z t $kL = t :=
      Smooth.Dynamics.Lift.time_of_sol hz rfl (by rw [hz0]; rfl) t ht)] ++ factTacs
    factNames := factNames.push tn
  -- The bounds stay about `FExpr.denote`, which is how the start values are written.
  for n in boundNames do
    boundTacs := boundTacs.push (← `(tactic| try push_cast at $n:ident))
  let seqTac (xs : Array (TSyntax `tactic)) : MetaM (TSyntax `tactic) := do
    let start ← `(tactic| skip)
    xs.foldlM (fun acc x => `(tactic| ($acc; $x))) start
  let boundSeq ← seqTac boundTacs
  let factSeq ← seqTac factTacs
  let factLemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← factNames.mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $n:ident)
  let mut best : Diag := { score := -2, lines := #["No Lohner run was tried."] }
  for (steps, order, prec) in ([(16, 6, 40), (32, 6, 40), (64, 6, 40), (128, 6, 40),
      (256, 6, 40), (256, 8, 48), (512, 8, 64)] : List (Nat × Nat × Nat)) do
    let segs := steps / 16
    let h : Rat := P.T / steps
    let hSyn ← ratSyntax h
    let pLit := Syntax.mkNumLit (toString order)
    let precLit := Syntax.mkNumLit (toString prec)
    let segLit := Syntax.mkNumLit (toString segs)
    let planStx ← `(Smooth.Dynamics.Lohner.lplanTrace $F $hSyn $pLit $precLit 24
      $tloV $thiV 15 $segLit 0 (Smooth.Dynamics.Lohner.boxL $cV $rV))
    say s!"planning {steps} steps"
    let some (plan, reached, last) ← evalTrace planStx | continue
    let diagnose (err : Option String := none) : TacticM Diag :=
      diagnoseLohner P N F tloV thiV steps order prec reached last err
    if reached < steps then
      best := Diag.best best (← diagnose)
      bestRef.set (some best)
      if best.isFalse then return some best
      continue
    say "planned"
    let some (first, rest) := (match plan with | a :: r => some (a, r) | [] => none) | continue
    let loQ := (P.lo.map (·.getD (-B)) ++ .replicate P.slots (-B))
    let hiQ := (P.hi.map (·.getD B) ++ .replicate P.slots B)
    if !(Smooth.Dynamics.Lohner.lInBounds (n := N) (fun i => loQ[i]!) (fun i => hiQ[i]!)
        (rest.getLastD first)) then
      best := Diag.best best (← diagnose)
      bestRef.set (some best)
      if best.isFalse then return some best
      continue
    let firstSyn ← lstSyntax first
    let restArr : Array Term ← rest.toArray.mapM fun S => (lstSyntax S : MetaM Term)
    let restSyn ← `([$restArr,*])
    let check ← `(Smooth.Dynamics.Lohner.lodeCheck $F $hSyn $pLit $precLit 24
      $tloV $thiV 15 (Smooth.Dynamics.Lohner.boxL $cV $rV) $firstSyn $restSyn $loV $hiV)
    let allBounds ← boundNames.mapM fun n => `(term| $n:ident)
    let attempt ← `(tactic| (
      $boundSeq:tactic
      have hsmoothcheck : $check = true := by decide +kernel
      obtain ⟨z, hz0, hz, hW, hE, hL⟩ := Smooth.Dynamics.Lift.lift_ode
        (atoms := $atomsL) (K := $segLit) $x0 (by decide +kernel) (by norm_num) rfl
        (by
          intro i
          fin_cases i <;> first
            | (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
               rw [abs_le]
               push_cast
               constructor <;> linarith [$allBounds,*])
            | (rw [abs_le]; constructor <;> (try norm_num) <;> linarith))
        hsmoothcheck (by $holdsTac:tactic)
      have htime : ((($segLit : ℕ) : ℝ) * (((15 + 1 : ℕ) : ℝ) * (($hSyn : ℚ) : ℝ))) = $T :=
        (by norm_num)
      rw [htime] at hz hW hE hL
      refine ⟨fun t => $yV, ?_, fun t ht => ?_, ?_⟩
      · funext i
        fin_cases i <;> simp [hz0]
      · $factSeq:tactic
        rw [hasDerivWithinAt_pi]
        intro i
        have hc := hasDerivWithinAt_pi.mp (hz t ht) (Fin.castLE (by norm_num) i)
        convert hc using 1 <;> fin_cases i <;>
          simp only [Smooth.Dynamics.Flow.field, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Fin.castLE_mk, Matrix.cons_val] <;>
          simp [Smooth.Multi.MExpr.denote, div_eq_mul_inv, $factLemmas,*] <;>
          ring_nf
      · simp only [Smooth.Dynamics.Flow.Within, Fin.forall_fin_succ] at hE
        norm_num at hE
        casesm* _ ∧ _
        and_intros <;> first
          | (norm_num <;> linarith)
          | linarith
          | (intro t ht
             have hs := hW t ht
             simp only [Smooth.Dynamics.Flow.Within, Fin.forall_fin_succ] at hs
             norm_num at hs ⊢
             casesm* _ ∧ _
             and_intros <;> linarith)))
    match ← tryAttempt attempt with
    | none => return none
    | some msg =>
      best := Diag.best best (← diagnose msg)
      bestRef.set (some best)
  return some best

/-- Tries one validated run on the main goal. Returns `false`, leaving the goal unchanged, if no
run proves it. -/
def runOnce (bestRef : IO.Ref (Option Diag)) : TacticM (Option Diag) := withMainContext do
  let P ← parseGoal (← getMainTarget)
  if !P.atoms.isEmpty || P.timeSlot.isSome then return ← runLift P bestRef
  let B := tubeBound P
  let nLit := Syntax.mkNumLit (toString P.dim)
  let F ← vecSyntax P.field
  let bSyn ← ratSyntax B
  let loV ← vecSyntax (← P.lo.mapM fun q => ratSyntax (q.getD (-B)))
  let hiV ← vecSyntax (← P.hi.mapM fun q => ratSyntax (q.getD B))
  let T ← Term.exprToSyntax P.timeExpr
  let pointStart := P.startLo == P.startHi
  if pointStart && !P.hasSafety then
    let startV ← vecSyntax (← P.startLo.mapM fun q => ratSyntax q)
    for steps in [8, 16, 32] do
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
        let passes ← try evalBool checkE catch _ => pure true
        unless passes do continue
        let fin ← finishTac
        let attempt ← `(tactic| (
          have hsmoothcheck : $check = true := by decide +kernel
          obtain ⟨y, hy0, hy, hE⟩ := Smooth.Dynamics.Flow.ode_explicit hsmoothcheck
          have htime : ((($nStep + 1 : ℕ) : ℝ) * (($hSyn : ℚ) : ℝ)) = $T := (by norm_num)
          $fin))
        if (← tryAttempt attempt).isNone then return none
  let center := (List.range P.dim).toArray.map fun i => (P.startLo[i]! + P.startHi[i]!) / 2
  let radius := (List.range P.dim).toArray.map fun i => (P.startHi[i]! - P.startLo[i]!) / 2
  let cV ← vecSyntax (← center.mapM fun q => (ratSyntax q : MetaM Term))
  let rV ← vecSyntax (← radius.mapM fun q => (ratSyntax q : MetaM Term))
  let tloV ← vecSyntax (← P.tlo.mapM fun q => ratSyntax (q.getD (-B)))
  let thiV ← vecSyntax (← P.thi.mapM fun q => ratSyntax (q.getD B))
  let x0 ← Term.exprToSyntax P.startExpr
  let mut best : Diag := { score := -2, lines := #["No Lohner run was tried."] }
  for (steps, order, prec) in ([(16, 6, 40), (32, 6, 40), (64, 6, 40), (128, 6, 40),
      (256, 6, 40), (256, 8, 48), (512, 8, 64)] : List (Nat × Nat × Nat)) do
    let segs := steps / 16
    let h : Rat := P.T / steps
    let hSyn ← ratSyntax h
    let pLit := Syntax.mkNumLit (toString order)
    let precLit := Syntax.mkNumLit (toString prec)
    let segLit := Syntax.mkNumLit (toString segs)
    let planStx ← `(Smooth.Dynamics.Lohner.lplanTrace
      ($F : Fin $nLit → Smooth.Multi.MExpr $nLit) $hSyn $pLit $precLit 24
      $tloV $thiV 15 $segLit 0 (Smooth.Dynamics.Lohner.boxL $cV $rV))
    let FT ← `(($F : Fin $nLit → Smooth.Multi.MExpr $nLit))
    let some (plan, reached, last) ← evalTrace planStx | continue
    let diagnose (err : Option String := none) : TacticM Diag :=
      diagnoseLohner P P.dim FT tloV thiV steps order prec reached last err
    if reached < steps then
      best := Diag.best best (← diagnose)
      bestRef.set (some best)
      if best.isFalse then return some best
      continue
    let some (first, rest) := (match plan with | a :: r => some (a, r) | [] => none) | continue
    if !(Smooth.Dynamics.Lohner.lInBounds (n := P.dim)
        (fun i => (P.lo[i]!).getD (-B)) (fun i => (P.hi[i]!).getD B) (rest.getLastD first)) then
      best := Diag.best best (← diagnose)
      bestRef.set (some best)
      if best.isFalse then return some best
      continue
    let firstSyn ← lstSyntax first
    let restArr : Array Term ← rest.toArray.mapM fun S => (lstSyntax S : MetaM Term)
    let restSyn ← `([$restArr,*])
    let check ← `(Smooth.Dynamics.Lohner.lodeCheck
      ($F : Fin $nLit → Smooth.Multi.MExpr $nLit) $hSyn $pLit $precLit 24
      $tloV $thiV 15 (Smooth.Dynamics.Lohner.boxL $cV $rV) $firstSyn $restSyn $loV $hiV)
    let fin ← finishLohner
    let attempt ← `(tactic| (
      have hsmoothcheck : $check = true := by decide +kernel
      obtain ⟨y, hy0, hy, hW, hE⟩ := Smooth.Dynamics.Lohner.lode_box (K := $segLit) $x0
        (by norm_num) rfl
        (by
          intro i
          fin_cases i <;> (rw [abs_le]; constructor <;> (try norm_num) <;> linarith))
        hsmoothcheck
      have htime : ((($segLit : ℕ) : ℝ) * (((15 + 1 : ℕ) : ℝ) * (($hSyn : ℚ) : ℝ))) = $T :=
        (by norm_num)
      $fin))
    match ← tryAttempt attempt with
    | none => return none
    | some msg =>
      best := Diag.best best (← diagnose msg)
      bestRef.set (some best)
  return some best

/-- A real numeral for a rational. -/
def realSyntax (q : Rat) : MetaM Term := do
  let num := Syntax.mkNumLit (toString q.num.natAbs)
  let den := Syntax.mkNumLit (toString q.den)
  if q.num < 0 then `((-($num : ℝ) / ($den : ℝ) : ℝ)) else `((($num : ℝ) / ($den : ℝ) : ℝ))

/-- The failure report for a goal, given the closest attempt. `splits` is how many times the start
box was split before this piece. -/
def failReport (P : Problem) (d : Diag) (splits : Nat) : MetaM MessageData := do
  let mut msg := m!"smooth_ode: could not prove the goal"
  let boxed := (List.range P.dim).filter fun i => P.startLo[i]! < P.startHi[i]!
  if !boxed.isEmpty then
    let mut parts : Array MessageData := #[]
    for i in boxed do
      parts := parts.push m!"{P.startEs[i]!} ∈ {fmtI P.startLo[i]! P.startHi[i]!}"
    msg := msg ++ m!" for starts with " ++ MessageData.joinSep parts.toList ", "
    if splits > 0 then
      msg := msg ++ m!", a piece of the start box after {splits} split(s)"
  msg := msg ++ "."
  for l in d.lines do
    msg := msg ++ m!"\n{l}"
  unless d.isFalse || d.timedOut || d.score < 0 do
    msg := msg ++ m!"\nTried box runs up to 32 steps and Lohner runs up to 512 steps of order up \
      to 8. Set the environment variable SMOOTH_ODE_LOG to a file path to log each attempt."
  return msg

/-- Proves the main goal, splitting the widest uncertain start coordinate in half when no single
run works. Each half reads its tighter bound from the new hypothesis. A goal that a rigorous
enclosure shows to be false fails at once. -/
partial def solveSplit (depth : Nat) : TacticM Unit := withMainContext do
  let P ← parseGoal (← getMainTarget)
  let splits := solveSplit.maxSplits - depth
  let bestRef ← IO.mkRef (none : Option Diag)
  -- On running out of heartbeats, report the closest attempt so far instead of a bare timeout.
  let r ← tryCatchRuntimeEx (some <$> runOnce bestRef) fun e => do
    unless e.isRuntime do throw e
    let d := (← bestRef.get).getD { score := -1, lines := #[] }
    throwError (← failReport P { d with timedOut := true, lines := d.lines.push s!"smooth_ode ran out of \
      heartbeats before trying every run. Raise the limit with `set_option maxHeartbeats` to \
      let it try longer runs." } splits)
  let some (some d) := r | return
  if d.isFalse || depth == 0 then throwError (← failReport P d splits)
  let widths := (List.range P.dim).map fun i => (i, P.startHi[i]! - P.startLo[i]!)
  let best := widths.foldl (fun b w => if b.2 < w.2 then w else b) (0, 0)
  unless 0 < best.2 do throwError (← failReport P d splits)
  let i := best.1
  let x ← Term.exprToSyntax P.startEs[i]!
  let mid ← realSyntax ((P.startLo[i]! + P.startHi[i]!) / 2)
  evalTactic (← `(tactic| rcases le_total $x $mid with hsplit | hsplit))
  let goals ← getGoals
  for g in goals do
    setGoals [g]
    solveSplit (depth - 1)
  setGoals []
where
  maxSplits : Nat := 6

/-- Introduces the start variables, then proves the goal. -/
def runOde : TacticM Unit := do
  -- Keep the goal's binder names, so failure reports can name the start variables.
  liftMetaTactic fun g => do
    let k := getIntrosSize (← g.getType)
    let (_, g) ← g.introNP k
    return [g]
  solveSplit solveSplit.maxSplits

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

/-- Plain boxes up to 32 steps fail here, so this uses the checkpointed Lohner run. -/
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

end Examples
