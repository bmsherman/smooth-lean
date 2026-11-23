module

public import Smooth.Dynamics.Flow
public import Smooth.Multi.Elementary
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.CasesM
public meta import Lean

@[expose] public section

/-!
# Surface Tactic for Box Inequalities (`Smooth.Tactic.Box`)

`smooth_box` proves a strict inequality over real variables with rational bounds. It handles
polynomials, division, `sin`, `cos`, and `exp`:

```
example (x y : ℝ) (hx : x ∈ Set.Icc (-1) 1) (hy : |y| ≤ 1) : x * y < 2 + x ^ 2 := by
  smooth_box
```

The tactic reads the goal and bounds, builds an `MExpr`, and asks the kernel to run `posBox`. The
result is connected back to the original goal by `norm_num` and `linarith`, so a reification bug
can only make the tactic fail.
-/

namespace Smooth.Multi

/-- The center of a box given by bounds. -/
def midOf {n : ℕ} (lo hi : Fin n → ℚ) (i : Fin n) : ℚ := (lo i + hi i) / 2

/-- The radius of a box given by bounds. -/
def radOf {n : ℕ} (lo hi : Fin n → ℚ) (i : Fin n) : ℚ := (hi i - lo i) / 2

/-- Checks `0 < e` on the box `[lo, hi]`. -/
def posBoxIcc {n : ℕ} (e : MExpr n) (fuel : ℕ) (lo hi : Fin n → ℚ) : Bool :=
  posBox e fuel (midOf lo hi) (radOf lo hi)

theorem posBoxIcc_sound {n : ℕ} {e : MExpr n} {fuel : ℕ} {lo hi : Fin n → ℚ}
    (h : posBoxIcc e fuel lo hi = true) {x : Fin n → ℝ}
    (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ)) : 0 < e.denote x := by
  refine posBox_sound h fun i => ?_
  simp only [midOf, radOf]
  push_cast
  exact abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

end Smooth.Multi

namespace Smooth.Tactic.BoxTactic

public meta section

open Lean Meta Elab Tactic

/-- Evaluates a closed rational expression over `ℝ`. -/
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
      match ← constQ? a, (← whnf k) with
      | some p, .lit (.natVal m) => return some (p ^ m)
      | some p, k' =>
          match k'.nat? with
          | some m => return some (p ^ m)
          | none => return none
      | _, _ => return none
  | _ => return none
where
  binary (g : Rat → Rat → Rat) (a b : Option Rat) : Option Rat :=
    match a, b with
    | some p, some q => some (g p q)
    | _, _ => none

/-- A rational as a term of type `ℚ`. -/
def ratSyntax (q : Rat) : MetaM Term := do
  let num := Syntax.mkNumLit (toString q.num.natAbs)
  let den := Syntax.mkNumLit (toString q.den)
  if q.den == 1 then
    return ← if q.num < 0 then `((-($num : ℚ) : ℚ)) else `((($num : ℚ) : ℚ))
  if q.num < 0 then `((-($num : ℚ) / ($den : ℚ) : ℚ)) else `((($num : ℚ) / ($den : ℚ) : ℚ))

/-- Reifies a real polynomial. `atom` assigns a coordinate to each non-arithmetic leaf. -/
partial def reifyWith (atom : Expr → StateT (Array Expr) MetaM (Option Nat)) (e : Expr) :
    StateT (Array Expr) MetaM Term := do
  let reify := reifyWith atom
  if let some q ← constQ? e then
    let qs ← ratSyntax q
    return ← `(Smooth.Multi.MExpr.const $qs)
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      let a' ← reify a
      let b' ← reify b
      `(Smooth.Multi.MExpr.add $a' $b')
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      let a' ← reify a
      let b' ← reify b
      `(Smooth.Multi.MExpr.sub $a' $b')
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      let a' ← reify a
      let b' ← reify b
      `(Smooth.Multi.MExpr.mul $a' $b')
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      match ← constQ? b with
      | some q =>
          if q = 0 then throwError "smooth_box: division by zero"
          let a' ← reify a
          let qs ← ratSyntax q⁻¹
          `(Smooth.Multi.MExpr.mul $a' (Smooth.Multi.MExpr.const $qs))
      | none => throwError "smooth_box: only division by a rational constant is supported"
  | (``Neg.neg, #[_, _, a]) =>
      let a' ← reify a
      `(Smooth.Multi.MExpr.sub (Smooth.Multi.MExpr.const 0) $a')
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      let k' ← whnf k
      let some m := (match k' with | .lit (.natVal v) => some v | _ => k'.nat?)
        | throwError "smooth_box: exponent must be a numeral"
      if m = 0 then
        return ← `(Smooth.Multi.MExpr.const 1)
      let a' ← reify a
      let mut out := a'
      for _ in [1:m] do
        out ← `(Smooth.Multi.MExpr.mul $out $a')
      return out
  | _ =>
      match ← atom e with
      | some i =>
          let lit := Syntax.mkNumLit (toString i)
          `(Smooth.Multi.MExpr.var $lit)
      | none => throwError "smooth_box: unsupported term{indentExpr e}"

/-- Reifies a real polynomial, collecting its free variables. -/
def reify (e : Expr) : StateT (Array Expr) MetaM Term :=
  reifyWith (fun e => do
    unless e.isFVar do return none
    let vars ← get
    match vars.findIdx? (· == e) with
    | some i => return some i
    | none =>
        modify (·.push e)
        return some vars.size) e

/-- Reifies an elementary expression, keeping its syntactic shape. -/
partial def reifyF (e : Expr) : StateT (Array Expr) MetaM Term := do
  if let some q ← constQ? e then
    let qs ← ratSyntax q
    return ← `(Smooth.Multi.FExpr.const $qs)
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      let a' ← reifyF a
      let b' ← reifyF b
      `(Smooth.Multi.FExpr.add $a' $b')
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      let a' ← reifyF a
      let b' ← reifyF b
      `(Smooth.Multi.FExpr.sub $a' $b')
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      let a' ← reifyF a
      let b' ← reifyF b
      `(Smooth.Multi.FExpr.mul $a' $b')
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      let a' ← reifyF a
      let b' ← reifyF b
      `(Smooth.Multi.FExpr.div $a' $b')
  | (``Neg.neg, #[_, _, a]) =>
      let a' ← reifyF a
      `(Smooth.Multi.FExpr.neg $a')
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      let k' ← whnf k
      let some m := (match k' with | .lit (.natVal v) => some v | _ => k'.nat?)
        | throwError "smooth_box: exponent must be a numeral"
      let a' ← reifyF a
      let mLit := Syntax.mkNumLit (toString m)
      `(Smooth.Multi.FExpr.pow $a' $mLit)
  | (``Real.sin, #[a]) =>
      let a' ← reifyF a
      `(Smooth.Multi.FExpr.sin $a')
  | (``Real.cos, #[a]) =>
      let a' ← reifyF a
      `(Smooth.Multi.FExpr.cos $a')
  | (``Real.exp, #[a]) =>
      let a' ← reifyF a
      `(Smooth.Multi.FExpr.exp $a')
  | _ =>
      unless e.isFVar do throwError "smooth_box: unsupported term{indentExpr e}"
      let vars ← get
      let i ← match vars.findIdx? (· == e) with
        | some i => pure i
        | none =>
            modify (·.push e)
            pure vars.size
      let lit := Syntax.mkNumLit (toString i)
      `(Smooth.Multi.FExpr.var $lit)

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
  | _ => throwError "smooth_box: the goal must be an inequality between real polynomials"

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

/-- Proves an elementary inequality, trying increasing precision and splitting budgets. -/
def runBoxF (small large : Expr) : TacticM Unit := withMainContext do
  let (eSyn, vars) ← (do
    let a ← reifyF large
    let b ← reifyF small
    `(Smooth.Multi.FExpr.sub $a $b) : StateT (Array Expr) MetaM Term).run #[]
  if vars.isEmpty then throwError "smooth_box: the goal has no variables"
  let nLit := Syntax.mkNumLit (toString vars.size)
  let (loV, hiV, xV) ← boundVectors vars
  for (prec, terms) in [(24, 8), (40, 14), (64, 20)] do
    for fuel in [0, 4, 8, 12, 16] do
      let pLit := Syntax.mkNumLit (toString prec)
      let tLit := Syntax.mkNumLit (toString terms)
      let fLit := Syntax.mkNumLit (toString fuel)
      let check ← `(Smooth.Multi.posFIcc ($eSyn : Smooth.Multi.FExpr $nLit) $pLit $tLit $fLit
        $loV $hiV)
      let checkE ← Term.withSynthesize <| Term.elabTermEnsuringType check (mkConst ``Bool)
      let checkE ← instantiateMVars checkE
      let passes ← try evalBool checkE catch _ => pure true
      unless passes do continue
      let saved ← saveState
      try
        let attempt ← `(tactic| (
          have hsmoothcheck : $check = true := by decide +kernel
          have hsmoothpos := Smooth.Multi.posFIcc_sound hsmoothcheck (x := $xV) (by
            intro i
            fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp <;> linarith)
          simp only [Smooth.Multi.FExpr.denote, Fin.isValue, Matrix.cons_val] at hsmoothpos
          push_cast at hsmoothpos
          linarith))
        Term.withoutErrToSorry <| withoutRecover <| evalTactic attempt
        return
      catch _ =>
        saved.restore
  throwError "smooth_box: no certificate found up to 64-bit precision and 16 splits per path"

/-- Proves the goal, trying increasing splitting budgets. -/
def runBox : TacticM Unit := withMainContext do
  evalTactic (← `(tactic| intros))
  evalTactic (← `(tactic| try simp only [Set.mem_Icc, abs_le] at *))
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  withMainContext do
    let goal ← getMainTarget
    let (small, large, _) ← goalSides goal
    let polyResult ← try
        some <$> ((do
          let a ← reify large
          let b ← reify small
          `(Smooth.Multi.MExpr.sub $a $b) : StateT (Array Expr) MetaM Term).run #[])
      catch _ => pure none
    let some (eSyn, vars) := polyResult
      | runBoxF small large
    if vars.isEmpty then
      throwError "smooth_box: the goal has no variables"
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
    let nLit := Syntax.mkNumLit (toString vars.size)
    let loV ← vecSyntax los
    let hiV ← vecSyntax his
    let xV ← vecSyntax xs
    let finish ← `(tactic| linarith)
    let mut lastErr : Option Exception := none
    for fuel in [4, 8, 12, 16, 20, 24] do
      let fuelLit := Syntax.mkNumLit (toString fuel)
      let saved ← saveState
      try
        let attempt ← `(tactic| (
          have hsmoothcheck :
              Smooth.Multi.posBoxIcc ($eSyn : Smooth.Multi.MExpr $nLit) $fuelLit $loV $hiV =
                true := by decide +kernel
          have hsmoothpos := Smooth.Multi.posBoxIcc_sound hsmoothcheck (x := $xV) (by
            intro i
            fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp <;> linarith)
          norm_num [Smooth.Multi.MExpr.denote] at hsmoothpos
          $finish:tactic))
        Term.withoutErrToSorry <| withoutRecover <| evalTactic attempt
        return
      catch ex =>
        lastErr := some ex
        saved.restore
    match lastErr with
    | some ex =>
        throwError "smooth_box: no certificate found up to 24 splits per path\n{ex.toMessageData}"
    | none => throwError "smooth_box: failed"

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

end Examples
