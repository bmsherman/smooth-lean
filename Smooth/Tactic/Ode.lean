module

public import Smooth.Tactic.Box
public meta import Smooth.Tactic.Box
public meta import Smooth.Dynamics.Flow
public import Smooth.Dynamics.Lohner
public meta import Smooth.Dynamics.Lohner
public meta import Lean

@[expose] public section

/-!
# Surface Tactic for Validated ODEs (`Smooth.Tactic.Ode`)

`smooth_ode` proves that a polynomial initial value problem has a solution with a stated endpoint
enclosure. The start may be a box: goals of the form `∀ a, lo ≤ a → a ≤ hi → ∃ y, y 0 = ![a, …] ∧ …`
are accepted, and so is a conjunct `∀ t ∈ Set.Icc 0 T, lo ≤ y t i ∧ y t i ≤ hi` bounding the whole
trajectory. An uncertain parameter can be added as a state with zero derivative. There is no
subdivision of the start box, so wide boxes give loose enclosures.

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

/-- The parsed initial value problem. -/
structure Problem where
  dim : Nat
  /-- Lower bounds on the start; equal to `startHi` for a rational start. -/
  startLo : Array Rat
  startHi : Array Rat
  startExpr : Expr
  field : Array Term
  T : Rat
  timeExpr : Expr
  lo : Array (Option Rat)
  hi : Array (Option Rat)
  /-- Bounds required on the whole trajectory, if the goal states any. -/
  tlo : Array (Option Rat)
  thi : Array (Option Rat)
  hasSafety : Bool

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
      let mut field : Array Term := #[]
      for c in fieldEs do
        let (stx, _) ← (reifyWith (fun e => coordOf? y t e) c).run #[]
        field := field.push stx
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
        { dim, startLo, startHi, startExpr := startV, field, T, timeExpr, lo, hi, tlo, thi,
          hasSafety }
      return P

/-- A tube large enough never to be the binding constraint on a stated problem. -/
def tubeBound (P : Problem) : Rat :=
  let bounds := P.startLo ++ P.startHi ++ P.lo.filterMap id ++ P.hi.filterMap id ++
    P.tlo.filterMap id ++ P.thi.filterMap id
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

/-- Runs a proof attempt, restoring the state if it fails. -/
def tryAttempt (attempt : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  try
    Term.withoutErrToSorry <| withoutRecover <| evalTactic attempt
    return true
  catch _ =>
    saved.restore
    return false

/-- Evaluates a checkpoint plan with compiled code. -/
def evalPlan (stx : Term) : TacticM (Option (List Smooth.Dynamics.Lohner.LSt)) := do
  let ty := mkApp (mkConst ``Option [0])
    (mkApp (mkConst ``List [0]) (mkConst ``Smooth.Dynamics.Lohner.LSt))
  try
    let e ← Term.withSynthesize <| Term.elabTermEnsuringType stx ty
    let e ← instantiateMVars e
    unsafe evalExpr (Option (List Smooth.Dynamics.Lohner.LSt)) ty e
  catch _ => return none

/-- Syntax for a Lohner state. -/
def lstSyntax (S : Smooth.Dynamics.Lohner.LSt) : MetaM Term := do
  let m ← S.m.toArray.mapM ratSyntax
  let rows ← S.A.toArray.mapM fun r => do
    let xs ← r.toArray.mapM ratSyntax
    `([$xs,*])
  let u ← S.u.toArray.mapM ratSyntax
  `(({ m := [$m,*], A := [$rows,*], u := [$u,*] } : Smooth.Dynamics.Lohner.LSt))

/-- Proves the goal. -/
def runOde : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  withMainContext do
  let P ← parseGoal (← getMainTarget)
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
        if ← tryAttempt attempt then return
  let center := (List.range P.dim).toArray.map fun i => (P.startLo[i]! + P.startHi[i]!) / 2
  let radius := (List.range P.dim).toArray.map fun i => (P.startHi[i]! - P.startLo[i]!) / 2
  let cV ← vecSyntax (← center.mapM fun q => (ratSyntax q : MetaM Term))
  let rV ← vecSyntax (← radius.mapM fun q => (ratSyntax q : MetaM Term))
  let tloV ← vecSyntax (← P.tlo.mapM fun q => ratSyntax (q.getD (-B)))
  let thiV ← vecSyntax (← P.thi.mapM fun q => ratSyntax (q.getD B))
  let x0 ← Term.exprToSyntax P.startExpr
  for (steps, order, prec) in [(16, 6, 40), (32, 6, 40), (64, 6, 40), (128, 6, 40), (256, 6, 40),
      (256, 8, 48), (512, 8, 64)] do
    let segs := steps / 16
    let h : Rat := P.T / steps
    let hSyn ← ratSyntax h
    let pLit := Syntax.mkNumLit (toString order)
    let precLit := Syntax.mkNumLit (toString prec)
    let segLit := Syntax.mkNumLit (toString segs)
    let planStx ← `(Smooth.Dynamics.Lohner.lplan
      ($F : Fin $nLit → Smooth.Multi.MExpr $nLit) $hSyn $pLit $precLit 24
      $tloV $thiV 15 $segLit (Smooth.Dynamics.Lohner.boxL $cV $rV))
    let some plan ← evalPlan planStx | continue
    let some (first, rest) := (match plan with | a :: r => some (a, r) | [] => none) | continue
    if !(Smooth.Dynamics.Lohner.lInBounds (n := P.dim)
        (fun i => (P.lo[i]!).getD (-B)) (fun i => (P.hi[i]!).getD B) (rest.getLastD first)) then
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
    if ← tryAttempt attempt then return
  throwError "smooth_ode: no box run up to 32 steps and no Lohner run up to 512 steps proves \
    these bounds"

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

end Examples
