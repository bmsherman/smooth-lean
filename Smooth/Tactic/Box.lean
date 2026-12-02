module

public import Smooth.Dynamics.Flow
public import Smooth.Multi.Elementary
public meta import Smooth.Multi.Elementary
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.CasesM
public meta import Lean

@[expose] public section

/-!
# Surface Tactic for Box Inequalities (`Smooth.Tactic.Box`)

`smooth_box` proves a strict inequality over real variables with rational bounds. It handles
polynomials, division, `sin`, `cos`, `exp`, and `log`:

```
example (x y : ℝ) (hx : x ∈ Set.Icc (-1) 1) (hy : |y| ≤ 1) : x * y < 2 + x ^ 2 := by
  smooth_box
```

The tactic reads the goal and bounds into an `FExpr`. A polynomial goal is checked by `posBox`
through `FExpr.toPoly?`, and any other goal by `posF`. Both results are stated about
`FExpr.denote` and connected back to the original goal by `push_cast` and `linarith`, so a
reification bug can only make the tactic fail. `smooth_ode` reads vector fields with the same
reader, printed as `MExpr`.
-/

namespace Smooth.Multi

/-- Checks `0 < e` on the box `[lo, hi]`. -/
def posBoxIcc {n : ℕ} (e : MExpr n) (fuel : ℕ) (lo hi : Fin n → ℚ) : Bool :=
  posBox e fuel (midOf lo hi) (radOf lo hi)

theorem posBoxIcc_sound {n : ℕ} {e : MExpr n} {fuel : ℕ} {lo hi : Fin n → ℚ}
    (h : posBoxIcc e fuel lo hi = true) {x : Fin n → ℝ}
    (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ)) : 0 < e.denote x :=
  posBox_sound h (inBox_midOf hx)

/-- Checks `0 < e` on the box `[lo, hi]` with the polynomial engine. Fails for an `e` outside the
polynomial fragment. -/
def posPolyIcc {n : ℕ} (e : FExpr n) (fuel : ℕ) (lo hi : Fin n → ℚ) : Bool :=
  match e.toPoly? with
  | some p => posBoxIcc p fuel lo hi
  | none => false

theorem posPolyIcc_sound {n : ℕ} {e : FExpr n} {fuel : ℕ} {lo hi : Fin n → ℚ}
    (h : posPolyIcc e fuel lo hi = true) {x : Fin n → ℝ}
    (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ)) : 0 < e.denote x := by
  unfold posPolyIcc at h
  split at h
  · rename_i p hp
    rw [← FExpr.denote_toPoly? hp]
    exact posBoxIcc_sound h hx
  · exact absurd h Bool.false_ne_true

end Smooth.Multi

namespace Smooth.Tactic.BoxTactic

public meta section

open Lean Meta Elab Tactic

/-- Evaluates a closed rational expression over `ℝ` (including scientific decimal literals and casts). -/
partial def constQ? (e : Expr) : MetaM (Option Rat) := do
  let e ← instantiateMVars e
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) =>
      match (← whnf n) with
      | .lit (.natVal v) => return some (v : Rat)
      | _ => return none
  | (``Zero.zero, _) => return some 0
  | (``One.one, _) => return some 1
  | (``OfScientific.ofScientific, #[_, _, m, s, exp]) =>
      let some mv ← natLit? m | return none
      let some sv ← boolLit? s | return none
      let some ev ← natLit? exp | return none
      return some (OfScientific.ofScientific mv sv ev)
  | (``NatCast.natCast, #[_, _, a]) | (``Nat.cast, #[_, _, a])
  | (``IntCast.intCast, #[_, _, a]) | (``Int.cast, #[_, _, a])
  | (``RatCast.ratCast, #[_, _, a]) | (``Rat.cast, #[_, _, a]) =>
      constQ? a
  | (``Int.ofNat, #[n]) => return (← natLit? n).map fun v => (v : Rat)
  | (``Int.negSucc, #[n]) => return (← natLit? n).map fun v => -((v + 1 : Nat) : Rat)
  | (``Neg.neg, #[_, _, a]) => return (← constQ? a).map (- ·)
  | (``Inv.inv, #[_, _, a]) =>
      match ← constQ? a with
      | some q => return if q = 0 then none else some q⁻¹
      | none => return none
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return binary (· + ·) (← constQ? a) (← constQ? b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return binary (· - ·) (← constQ? a) (← constQ? b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return binary (· * ·) (← constQ? a) (← constQ? b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      match ← constQ? a, ← constQ? b with
      | some p, some q => return if q = 0 then none else some (p / q)
      | _, _ => return none
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      match ← constQ? a, ← natLit? k with
      | some p, some m => return some (p ^ m)
      | _, _ => return none
  | _ => return none
where
  binary (g : Rat → Rat → Rat) (a b : Option Rat) : Option Rat :=
    match a, b with
    | some p, some q => some (g p q)
    | _, _ => none
  natLit? (n : Expr) : MetaM (Option Nat) := do
    match (← whnf n) with
    | .lit (.natVal v) => return some v
    | e' => return e'.nat?
  boolLit? (b : Expr) : MetaM (Option Bool) := do
    match (← whnf b) with
    | .const ``Bool.true _ => return some true
    | .const ``Bool.false _ => return some false
    | _ => return none

/-- A rational as a term of type `ℚ`. -/
def ratSyntax (q : Rat) : MetaM Term := do
  let num := Syntax.mkNumLit (toString q.num.natAbs)
  let den := Syntax.mkNumLit (toString q.den)
  if q.den == 1 then
    return ← if q.num < 0 then `((-($num : ℚ) : ℚ)) else `((($num : ℚ) : ℚ))
  if q.num < 0 then `((-($num : ℚ) / ($den : ℚ) : ℚ)) else `((($num : ℚ) / ($den : ℚ) : ℚ))

/-- A reified real expression. Variables are numbered in order of first appearance, and a
reified tree is printed either as an `MExpr` or as an `FExpr`. -/
inductive RExpr where
  | const (q : Rat)
  | var (i : Nat)
  | neg (a : RExpr)
  | add (a b : RExpr)
  | sub (a b : RExpr)
  | mul (a b : RExpr)
  | div (a b : RExpr)
  | pow (a : RExpr) (k : Nat)
  | sin (a : RExpr)
  | cos (a : RExpr)
  | exp (a : RExpr)
  | log (a : RExpr)
  deriving Inhabited

/-- Reifies a real expression. `atom` assigns a coordinate to each leaf that is not arithmetic or,
when `elementary` holds, `sin`, `cos`, `exp`, `log`, or a division. Without `elementary`, only
division by a nonzero rational constant is accepted, so the result is a polynomial. -/
partial def reifyR (elementary : Bool) (atom : Expr → StateT (Array Expr) MetaM (Option Nat))
    (e : Expr) (caller : String := "smooth_box") : StateT (Array Expr) MetaM RExpr := do
  let go x := reifyR elementary atom x caller
  if let some q ← constQ? e then return .const q
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← go a) (← go b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return .sub (← go a) (← go b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← go a) (← go b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      if elementary then return .div (← go a) (← go b)
      match ← constQ? b with
      | some q =>
          if q = 0 then throwError "{caller}: division by zero"
          return .div (← go a) (.const q)
      | none => throwError "{caller}: only division by a rational constant is supported"
  | (``Neg.neg, #[_, _, a]) => return .neg (← go a)
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      let k' ← whnf k
      let some m := (match k' with | .lit (.natVal v) => some v | _ => k'.nat?)
        | throwError "{caller}: exponent must be a numeral"
      return .pow (← go a) m
  | (``Real.sin, #[a]) => if elementary then return .sin (← go a) else leaf e
  | (``Real.cos, #[a]) => if elementary then return .cos (← go a) else leaf e
  | (``Real.exp, #[a]) => if elementary then return .exp (← go a) else leaf e
  | (``Real.log, #[a]) => if elementary then return .log (← go a) else leaf e
  | _ => leaf e
where
  leaf (e : Expr) : StateT (Array Expr) MetaM RExpr := do
    match ← atom e with
    | some i => return .var i
    | none => throwError "{caller}: unsupported term{indentExpr e}"

/-- Registers a free variable as the next coordinate. -/
def fvarAtom (e : Expr) : StateT (Array Expr) MetaM (Option Nat) := do
  unless e.isFVar do return none
  let vars ← get
  match vars.findIdx? (· == e) with
  | some i => return some i
  | none =>
      modify (·.push e)
      return some vars.size

namespace RExpr

/-- Whether the polynomial engine accepts the expression, matching `FExpr.toPoly?`. -/
def isPoly : RExpr → Bool
  | .const _ | .var _ => true
  | .neg a | .pow a _ => a.isPoly
  | .add a b | .sub a b | .mul a b => a.isPoly && b.isPoly
  | .div a (.const _) => a.isPoly
  | _ => false

/-- The expression as `FExpr` syntax. -/
partial def fexpr : RExpr → MetaM Term
  | .const q => do `(Smooth.Multi.FExpr.const $(← ratSyntax q))
  | .var i => `(Smooth.Multi.FExpr.var $(Syntax.mkNumLit (toString i)))
  | .neg a => do `(Smooth.Multi.FExpr.neg $(← a.fexpr))
  | .add a b => do `(Smooth.Multi.FExpr.add $(← a.fexpr) $(← b.fexpr))
  | .sub a b => do `(Smooth.Multi.FExpr.sub $(← a.fexpr) $(← b.fexpr))
  | .mul a b => do `(Smooth.Multi.FExpr.mul $(← a.fexpr) $(← b.fexpr))
  | .div a b => do `(Smooth.Multi.FExpr.div $(← a.fexpr) $(← b.fexpr))
  | .pow a k => do `(Smooth.Multi.FExpr.pow $(← a.fexpr) $(Syntax.mkNumLit (toString k)))
  | .sin a => do `(Smooth.Multi.FExpr.sin $(← a.fexpr))
  | .cos a => do `(Smooth.Multi.FExpr.cos $(← a.fexpr))
  | .exp a => do `(Smooth.Multi.FExpr.exp $(← a.fexpr))
  | .log a => do `(Smooth.Multi.FExpr.log $(← a.fexpr))

/-- The expression as `MExpr` syntax, written as `FExpr.toPoly?` would compute it. -/
partial def mexpr : RExpr → MetaM Term
  | .const q => do `(Smooth.Multi.MExpr.const $(← ratSyntax q))
  | .var i => `(Smooth.Multi.MExpr.var $(Syntax.mkNumLit (toString i)))
  | .neg a => do `(Smooth.Multi.MExpr.sub (Smooth.Multi.MExpr.const 0) $(← a.mexpr))
  | .add a b => do `(Smooth.Multi.MExpr.add $(← a.mexpr) $(← b.mexpr))
  | .sub a b => do `(Smooth.Multi.MExpr.sub $(← a.mexpr) $(← b.mexpr))
  | .mul a b => do `(Smooth.Multi.MExpr.mul $(← a.mexpr) $(← b.mexpr))
  | .div a (.const q) => do
      `(Smooth.Multi.MExpr.mul $(← a.mexpr) (Smooth.Multi.MExpr.const $(← ratSyntax q⁻¹)))
  | .pow _ 0 => `(Smooth.Multi.MExpr.const 1)
  | .pow a k => do
      let a' ← a.mexpr
      let mut out := a'
      for _ in [1:k] do
        out ← `(Smooth.Multi.MExpr.mul $out $a')
      return out
  | _ => throwError "smooth_box: not a polynomial"

end RExpr

/-- Reifies a real polynomial as `MExpr` syntax. `atom` assigns a coordinate to each
non-arithmetic leaf. `smooth_ode` uses it to read vector fields. -/
def reifyWith (atom : Expr → StateT (Array Expr) MetaM (Option Nat)) (e : Expr)
    (caller : String := "smooth_ode") : StateT (Array Expr) MetaM Term := do
  (← reifyR false atom e caller).mexpr

/-- Evaluates a closed Boolean check with compiled code. -/
def evalBool (e : Expr) : MetaM Bool := unsafe evalExpr Bool (mkConst ``Bool) e

/-- Tightest rational bounds on `x` among the hypotheses. -/
def findBounds (x : Expr) : MetaM (Option Rat × Option Rat) := do
  let mut lo : Option Rat := none
  let mut hi : Option Rat := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let parts := match ty.getAppFnArgs with
      | (``LE.le, #[_, _, a, b]) | (``LT.lt, #[_, _, a, b]) => some (a, b)
      | (``GE.ge, #[_, _, a, b]) | (``GT.gt, #[_, _, a, b]) => some (b, a)
      | _ => none
    let some (a, b) := parts | continue
    if b.consumeMData == x then
      if let some q ← constQ? a then
        lo := some (match lo with | some p => max p q | none => q)
    if a.consumeMData == x then
      if let some q ← constQ? b then
        hi := some (match hi with | some p => min p q | none => q)
  return (lo, hi)

/-- The two sides of a goal, as `small < large`, and whether the goal is non-strict. -/
def goalSides (g : Expr) : MetaM (Expr × Expr × Bool) := do
  match (← instantiateMVars g).consumeMData.getAppFnArgs with
  | (``LT.lt, #[_, _, a, b]) => return (a, b, false)
  | (``GT.gt, #[_, _, a, b]) => return (b, a, false)
  | (``LE.le, #[_, _, a, b]) => return (a, b, true)
  | (``GE.ge, #[_, _, a, b]) => return (b, a, true)
  | _ => throwError "smooth_box: the goal must be an inequality between real expressions"

/-- A vector literal `![a, b, c]`. -/
def vecSyntax (xs : Array Term) : MetaM Term := `(![$xs,*])

/-- Bound vectors for a list of variables. -/
def boundVectors (vars : Array Expr) : TacticM (Term × Term × Term) := do
  let mut los : Array Term := #[]
  let mut his : Array Term := #[]
  let mut xs : Array Term := #[]
  for x in vars do
    let (lo?, hi?) ← findBounds x
    let some lo := lo? | throwError "smooth_box: no rational lower bound for {x}"
    let some hi := hi? | throwError "smooth_box: no rational upper bound for {x}"
    los := los.push (← ratSyntax lo)
    his := his.push (← ratSyntax hi)
    xs := xs.push (← Term.exprToSyntax x)
  return (← vecSyntax los, ← vecSyntax his, ← vecSyntax xs)

/-- Proves `small < large` for the reified difference `e`. A polynomial goes to `posPolyIcc`
with increasing splitting budgets, anything else to `posFIcc` with increasing precision. Both
soundness theorems speak about `FExpr.denote`, so one script finishes either check. -/
def runChecks (e : RExpr) (vars : Array Expr) : TacticM Unit := withMainContext do
  if vars.isEmpty then throwError "smooth_box: the goal has no variables"
  let eSyn ← e.fexpr
  let nLit := Syntax.mkNumLit (toString vars.size)
  let (loV, hiV, xV) ← boundVectors vars
  let lit (k : Nat) := Syntax.mkNumLit (toString k)
  let (checks, limit) ← if e.isPoly then
      pure ((← [4, 8, 12, 16, 20, 24].mapM fun fuel => do
        return (← `(Smooth.Multi.posPolyIcc ($eSyn : Smooth.Multi.FExpr $nLit) $(lit fuel)
          $loV $hiV), ← `(Smooth.Multi.posPolyIcc_sound))), "24 splits per path")
    else
      pure ((← ([(24, 8), (40, 14), (64, 20)].flatMap fun (prec, terms) =>
          [0, 4, 8, 12, 16].map fun fuel => (prec, terms, fuel)).mapM fun (prec, terms, fuel) => do
        return (← `(Smooth.Multi.posFIcc ($eSyn : Smooth.Multi.FExpr $nLit) $(lit prec)
          $(lit terms) $(lit fuel) $loV $hiV), ← `(Smooth.Multi.posFIcc_sound))),
        "64-bit precision and 16 splits per path")
  let mut lastErr : Option Exception := none
  for (check, sound) in checks do
    let checkE ← Term.withSynthesize <| Term.elabTermEnsuringType check (mkConst ``Bool)
    let passes ← try evalBool (← instantiateMVars checkE) catch _ => pure false
    unless passes do continue
    let saved ← saveState
    try
      let attempt ← `(tactic| (
        have hsmoothcheck : $check = true := by decide +kernel
        have hsmoothpos := $sound hsmoothcheck (x := $xV) (by
          intro i
          fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp <;> linarith)
        simp only [Smooth.Multi.FExpr.denote, Fin.isValue, Matrix.cons_val] at hsmoothpos
        push_cast at hsmoothpos
        linarith))
      Term.withoutErrToSorry <| withoutRecover <| evalTactic attempt
      return
    catch ex =>
      lastErr := some ex
      saved.restore
  match lastErr with
  | some ex => throwError "smooth_box: no certificate found up to {limit}\n{ex.toMessageData}"
  | none => throwError "smooth_box: no certificate found up to {limit}"

/-- Proves the goal from the variable bounds in the context. -/
def runBox : TacticM Unit := withMainContext do
  evalTactic (← `(tactic| intros))
  evalTactic (← `(tactic| try simp only [Set.mem_Icc, abs_le] at *))
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  withMainContext do
    let (small, large, _) ← goalSides (← getMainTarget)
    let (e, vars) ← (do
      return .sub (← reifyR true fvarAtom large) (← reifyR true fvarAtom small)
      : StateT (Array Expr) MetaM RExpr).run #[]
    runChecks e vars

end

/-- Proves a strict elementary inequality over variables with rational bounds in the context. A
non-strict goal is proved by establishing the strict inequality. -/
elab "smooth_box" : tactic => runBox

end Smooth.Tactic.BoxTactic

section Examples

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

end Examples
