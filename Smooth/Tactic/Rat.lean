module

public import Smooth.Interval.Basic
public meta import Smooth.Interval.Basic
public meta import Lean

/-!
# Shared Rational Literal Extraction, Outward Formatting, and Compiled Eval Helpers (`Smooth.Tactic.Rat`)

Provides shared `meta` utilities used across `Smooth.Tactic.{Reify,SmoothDecide,Box,Ode}`:
- `evalNatLit?`, `evalBoolLit?`, `evalIntLit?`, `evalRatLit?`: closed literal / rational expression evaluation.
- `mkRatExpr`, `mkRatDecideEq`, `mkRatCastReal`: constructing `Rat` literals and `ℝ`-cast terms.
- `ratToDecimalOutward`, `ratToDecimalString`, `formatSInterval`: outward-rounded decimal formatting.
- `evalTermAs`: generic compiled-code evaluation of an elaborated syntax term.
-/

namespace Smooth.Tactic

public meta section

open Lean Meta Elab Tactic
open Smooth
open FloatLib.Numerics.Interval

/-- Construct a `Rat` expression via `mkRat q.num q.den`. -/
def mkRatExpr (q : Rat) : Expr :=
  mkApp2 (mkConst ``mkRat) (toExpr q.num) (toExpr q.den)

/-- Construct a proof `q₁Expr = q₂Expr` for closed `Rat` expressions via `of_decide_eq_true`. -/
def mkRatDecideEq (q₁Expr q₂Expr : Expr) : MetaM Expr := do
  let eqExpr ← mkEq q₁Expr q₂Expr
  let inst ← synthInstance (mkApp (mkConst ``Decidable) eqExpr)
  let hTrue ← mkEqRefl (mkConst ``Bool.true)
  return mkAppN (mkConst ``of_decide_eq_true) #[eqExpr, inst, hTrue]

/-- Construct `(qExpr : ℝ)` via `Rat.cast`. -/
def mkRatCastReal (qExpr : Expr) : MetaM Expr :=
  mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some qExpr]

/-- Evaluate a closed `Nat` literal/arithmetic expression. -/
partial def evalNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e := (← instantiateMVars e).consumeMData
  if let some n := e.rawNatLit? then
    return some n
  match_expr e with
  | Zero.zero _ _ => return some 0
  | One.one _ _ => return some 1
  | OfNat.ofNat _ n _ => evalNatLit? n
  | Nat.succ k => return (← evalNatLit? k).map (· + 1)
  | HAdd.hAdd _ _ _ _ a b =>
      let some va ← evalNatLit? a | return none
      let some vb ← evalNatLit? b | return none
      return some (va + vb)
  | HMul.hMul _ _ _ _ a b =>
      let some va ← evalNatLit? a | return none
      let some vb ← evalNatLit? b | return none
      return some (va * vb)
  | _ =>
      let e' ← whnf e
      if e' != e then
        if let some n := e'.rawNatLit? then
          return some n
      return none

/-- Evaluate a closed `Bool` literal expression. -/
def evalBoolLit? (e : Expr) : MetaM (Option Bool) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isConstOf ``Bool.true then return some true
  if e.isConstOf ``Bool.false then return some false
  let e' ← whnf e
  if e'.isConstOf ``Bool.true then return some true
  if e'.isConstOf ``Bool.false then return some false
  return none

/-- Evaluate a closed `Int` literal/arithmetic expression. -/
partial def evalIntLit? (e : Expr) : MetaM (Option Int) := do
  let e := (← instantiateMVars e).consumeMData
  match_expr e with
  | Int.ofNat n => return (← evalNatLit? n).map Int.ofNat
  | Int.negSucc n => return (← evalNatLit? n).map Int.negSucc
  | Zero.zero _ _ => return some 0
  | One.one _ _ => return some 1
  | OfNat.ofNat _ n _ => return (← evalNatLit? n).map Int.ofNat
  | NatCast.natCast _ _ n => return (← evalNatLit? n).map Int.ofNat
  | Nat.cast _ _ n => return (← evalNatLit? n).map Int.ofNat
  | Neg.neg _ _ a => return (← evalIntLit? a).map (-·)
  | HAdd.hAdd _ _ _ _ a b =>
      let some va ← evalIntLit? a | return none
      let some vb ← evalIntLit? b | return none
      return some (va + vb)
  | HSub.hSub _ _ _ _ a b =>
      let some va ← evalIntLit? a | return none
      let some vb ← evalIntLit? b | return none
      return some (va - vb)
  | HMul.hMul _ _ _ _ a b =>
      let some va ← evalIntLit? a | return none
      let some vb ← evalIntLit? b | return none
      return some (va * vb)
  | _ => return none

/-- Evaluate a closed `Rat`/`ℝ` rational expression (supporting numerals, casts, scientific
    decimals, `mkRat`, `-`, `⁻¹`, `+`, `-`, `*`, `/`, and integer/natural powers).
    When `rejectZeroDiv := true`, division/inversion by `0` returns `none`. -/
partial def evalRatLit? (e : Expr) (rejectZeroDiv : Bool := false) : MetaM (Option Rat) := do
  let e := (← instantiateMVars e).consumeMData
  match_expr e with
  | Zero.zero _ _ => return some 0
  | One.one _ _ => return some 1
  | OfNat.ofNat _ n _ => return (← evalNatLit? n).map (fun k => (k : Rat))
  | NatCast.natCast _ _ n => return (← evalNatLit? n).map (fun k => (k : Rat))
  | Nat.cast _ _ n => return (← evalNatLit? n).map (fun k => (k : Rat))
  | IntCast.intCast _ _ z => return (← evalIntLit? z).map (fun k => (k : Rat))
  | Int.cast _ _ z => return (← evalIntLit? z).map (fun k => (k : Rat))
  | RatCast.ratCast _ _ a => evalRatLit? a rejectZeroDiv
  | Rat.cast _ _ a => evalRatLit? a rejectZeroDiv
  | Int.ofNat n => return (← evalNatLit? n).map (fun k => (k : Rat))
  | Int.negSucc n => return (← evalNatLit? n).map (fun k => -((k + 1 : Nat) : Rat))
  | OfScientific.ofScientific _ _ m s exp =>
      let some mv ← evalNatLit? m | return none
      let some sv ← evalBoolLit? s | return none
      let some ev ← evalNatLit? exp | return none
      return some (OfScientific.ofScientific mv sv ev)
  | mkRat num den =>
      let some nv ← evalIntLit? num | return none
      let some dv ← evalNatLit? den | return none
      return some (mkRat nv dv)
  | Neg.neg _ _ a => return (← evalRatLit? a rejectZeroDiv).map (-·)
  | Inv.inv _ _ a =>
      let some va ← evalRatLit? a rejectZeroDiv | return none
      if rejectZeroDiv && va == 0 then return none
      return some va⁻¹
  | HAdd.hAdd _ _ _ _ a b =>
      let some va ← evalRatLit? a rejectZeroDiv | return none
      let some vb ← evalRatLit? b rejectZeroDiv | return none
      return some (va + vb)
  | HSub.hSub _ _ _ _ a b =>
      let some va ← evalRatLit? a rejectZeroDiv | return none
      let some vb ← evalRatLit? b rejectZeroDiv | return none
      return some (va - vb)
  | HMul.hMul _ _ _ _ a b =>
      let some va ← evalRatLit? a rejectZeroDiv | return none
      let some vb ← evalRatLit? b rejectZeroDiv | return none
      return some (va * vb)
  | HDiv.hDiv _ _ _ _ a b =>
      let some va ← evalRatLit? a rejectZeroDiv | return none
      let some vb ← evalRatLit? b rejectZeroDiv | return none
      if rejectZeroDiv && vb == 0 then return none
      return some (va / vb)
  | HPow.hPow _ _ _ _ a b =>
      let some va ← evalRatLit? a rejectZeroDiv | return none
      if let some n ← evalNatLit? b then
        return some (va ^ n)
      if let some z ← evalIntLit? b then
        return some (va ^ z)
      return none
  | Pow.pow _ _ _ a b =>
      let some va ← evalRatLit? a rejectZeroDiv | return none
      if let some n ← evalNatLit? b then
        return some (va ^ n)
      if let some z ← evalIntLit? b then
        return some (va ^ z)
      return none
  | _ => return none

/-! ### Outward-Rounded Decimal Formatting -/

private def stripTrailingZeros (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (· == '0')).reverse

private def padLeftZeros (n : Nat) (s : String) : String :=
  if s.length >= n then s
  else String.ofList (List.replicate (n - s.length) '0') ++ s

/-- Format `q : Rat` as a decimal string with at most `digits` fractional digits,
    rounded outward (`roundUp = true` rounds toward `+∞`, `false` toward `-∞`). -/
def ratToDecimalOutward (q : Rat) (roundUp : Bool) (digits : Nat := 10) : String :=
  if q == 0 then "0"
  else
    let isNeg := q < 0
    let qAbs := if isNeg then -q else q
    let num : Nat := qAbs.num.natAbs
    let den : Nat := qAbs.den
    let scale : Nat := 10 ^ digits
    let scaled := num * scale
    let roundAway := if isNeg then !roundUp else roundUp
    let k : Nat :=
      if roundAway then (scaled + den - 1) / den
      else scaled / den
    let intPart := k / scale
    let fracPart := k % scale
    let sign := if isNeg && k != 0 then "-" else ""
    if fracPart == 0 then s!"{sign}{intPart}"
    else
      let fracStr := stripTrailingZeros (padLeftZeros digits (toString fracPart))
      s!"{sign}{intPart}.{fracStr}"

/-- Format `q : Rat` rounded toward `-∞`. -/
def ratToDecimalString (q : Rat) (digits : Nat := 10) : String :=
  ratToDecimalOutward q false digits

private def formatEBound (p : Nat) (isUpper : Bool) : EBound → String
  | .negInf => "-∞"
  | .posInf => "+∞"
  | .finite z => ratToDecimalOutward (BinaryGrid.toRat p z) isUpper

/-- Pretty-print an `SInterval` at precision `p` using outward-rounded decimals. -/
def formatSInterval (p : Nat) (I : SInterval) : String :=
  if I.isEmpty then "∅ (empty)"
  else s!"[{formatEBound p false I.lo}, {formatEBound p true I.hi}]"

/-! ### Generic Compiled Term Evaluation -/

/-- Elaborate a term syntax `stx` at expected type `ty` and evaluate it in compiled code. -/
def evalTermAs (α : Type) (ty : Expr) (stx : Term) : TacticM (Option α) := do
  try
    let e ← Term.withSynthesize <| Term.elabTermEnsuringType stx ty
    let e ← instantiateMVars e
    return some (← unsafe evalExpr α ty e)
  catch _ => return none

end

end Smooth.Tactic
