module

public import Smooth.Lang.Syntax
public meta import Lean

public meta section

/-!
# Surface Language Macros and Bidirectional Elaborator (`Smooth.Lang.Elab`)

Provides custom syntax categories `smooth_ty` and `smooth_term`, together with the
elaborators `smooth_ty[ ... ]` and `smooth[ ... ]` targeting `Smooth.Lang.STy` and
`Smooth.Lang.Term`:

- Bidirectional type inference and metavariable unification for lambdas (`fun x => ...`,
  `fun (x : τ) => ...`, multi-binder forms), `let` bindings, `if/then/else`, and `natRec`.
- Overloaded arithmetic (`+`, `-`, `*`, unary `-`), division (`/`), powers (`^` Nat literal
  to `powNat`, non-literal exponent to `positivePow`), comparisons (`<`, `>`, `<=`, `≤`, `==`),
  smooth/boolean logic (`&&`, `||`, `!`), pairs `(a, b)` and projections `.1`, `.2`, and `()`.
- Exact rational parsing of integer and scientific/decimal literals (`0.5`, `3.14`, `1e-3`).
- First-class / higher-order builtin primitives (automatically eta-expanded when unsaturated)
  and zero-weakening splicing of closed Lean `Term [] τ` identifiers (plus explicit `$(e)`
  splices) via `Term.wkClosed`.
-/

namespace Smooth.Lang

open Lean Elab Meta Term

/-- Syntax category for `Smooth` surface types. -/
declare_syntax_cat smooth_ty

/-- Syntax category for `Smooth` binder lists. -/
declare_syntax_cat smooth_binder

/-- Syntax category for `Smooth` surface expressions. -/
declare_syntax_cat smooth_term

syntax ident : smooth_ty
syntax:70 ident smooth_ty:71 : smooth_ty
syntax:35 smooth_ty:36 " × " smooth_ty:35 : smooth_ty
syntax:25 smooth_ty:26 " → " smooth_ty:25 : smooth_ty
syntax:25 smooth_ty:26 " -> " smooth_ty:25 : smooth_ty
syntax "(" smooth_ty ")" : smooth_ty
syntax "$(" term ")" : smooth_ty

syntax ident : smooth_binder
syntax "_" : smooth_binder
syntax "(" (ident <|> "_")+ " : " smooth_ty ")" : smooth_binder

syntax ident : smooth_term
syntax num : smooth_term
syntax scientific : smooth_term
syntax "()" : smooth_term
syntax "$(" term ")" : smooth_term
syntax "(" smooth_term ")" : smooth_term
syntax "(" smooth_term " : " smooth_ty ")" : smooth_term
syntax "(" smooth_term ", " smooth_term,+ ")" : smooth_term
syntax:1000 (name := smoothProj) smooth_term:1000 noWs "." noWs num : smooth_term
syntax:90 smooth_term:90 smooth_term:91 : smooth_term
syntax:80 smooth_term:81 " ^ " smooth_term:80 : smooth_term
syntax:75 "-" smooth_term:75 : smooth_term
syntax:75 "!" smooth_term:75 : smooth_term
syntax:70 smooth_term:70 " * " smooth_term:71 : smooth_term
syntax:70 smooth_term:70 " / " smooth_term:71 : smooth_term
syntax:65 smooth_term:65 " + " smooth_term:66 : smooth_term
syntax:65 smooth_term:65 " - " smooth_term:66 : smooth_term
syntax:50 smooth_term:51 " < " smooth_term:51 : smooth_term
syntax:50 smooth_term:51 " > " smooth_term:51 : smooth_term
syntax:50 smooth_term:51 " <= " smooth_term:51 : smooth_term
syntax:50 smooth_term:51 " ≤ " smooth_term:51 : smooth_term
syntax:50 smooth_term:51 " == " smooth_term:51 : smooth_term
syntax:35 smooth_term:36 " && " smooth_term:35 : smooth_term
syntax:30 smooth_term:31 " || " smooth_term:30 : smooth_term
syntax:min "fun " smooth_binder+ " => " smooth_term:min : smooth_term
syntax:min "λ " smooth_binder+ " => " smooth_term:min : smooth_term
syntax:min "let " ident (" : " smooth_ty)? " := " smooth_term "; " smooth_term:min : smooth_term
syntax:min "if " smooth_term " then " smooth_term " else " smooth_term:min : smooth_term

/-- Elaborate a `smooth_ty` syntax tree to a Lean `Expr` of type `STy`. -/
partial def elabSmoothTy (stx : TSyntax `smooth_ty) : TermElabM Expr := do
  match stx with
  | `(smooth_ty| $id:ident) =>
      match id.getId with
      | `R | `Real => return mkConst ``STy.real
      | `SBool => return mkConst ``STy.sbool
      | `Z | `Int => return mkConst ``STy.int
      | `Bool => return mkConst ``STy.bool
      | `Unit => return mkConst ``STy.unit
      | _ => Term.elabTerm id (some (mkConst ``STy))
  | `(smooth_ty| $ctor:ident $arg:smooth_ty) =>
      let argTy ← elabSmoothTy arg
      match ctor.getId with
      | `OShape => return mkApp (mkConst ``OShape) argTy
      | `KShape => return mkApp (mkConst ``KShape) argTy
      | `Maximizer => return mkApp (mkConst ``Maximizer) argTy
      | `Integral => return mkApp (mkConst ``Integral) argTy
      | n => throwErrorAt ctor "unknown smooth type constructor '{n}'"
  | `(smooth_ty| $α:smooth_ty × $β:smooth_ty) =>
      return mkApp2 (mkConst ``STy.prod) (← elabSmoothTy α) (← elabSmoothTy β)
  | `(smooth_ty| $α:smooth_ty → $β:smooth_ty) =>
      return mkApp2 (mkConst ``STy.fn) (← elabSmoothTy α) (← elabSmoothTy β)
  | `(smooth_ty| $α:smooth_ty -> $β:smooth_ty) =>
      return mkApp2 (mkConst ``STy.fn) (← elabSmoothTy α) (← elabSmoothTy β)
  | `(smooth_ty| ($τ:smooth_ty)) => elabSmoothTy τ
  | `(smooth_ty| $($t:term)) => Term.elabTerm t (some (mkConst ``STy))
  | _ => throwErrorAt stx "invalid smooth type syntax"

/-- Elaborate a `smooth_ty[ ... ]` expression into `Smooth.Lang.STy`. -/
elab "smooth_ty[" τ:smooth_ty "]" : term => elabSmoothTy τ

namespace ElabInternal

/-- Elaboration result pairing a `STy` expression and a `Term Γ ty` expression. -/
structure ElabRes where
  ty : Expr
  tm : Expr

def mkNilSTy : Expr :=
  mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``STy)

def mkSTyList (tys : List Expr) : Expr :=
  tys.foldr (fun t acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) t acc) mkNilSTy

def mkTermType (γ ty : Expr) : Expr :=
  mkApp2 (mkConst ``Term) γ ty

def mkRatExpr (q : Rat) : Expr :=
  mkApp2 (mkConst ``mkRat) (toExpr q.num) (toExpr q.den)

/-- Parse a decimal or scientific literal string (e.g. `"0.5"`, `"3.14"`, `"1e-3"`) into `Rat`. -/
def parseScientificToRat? (raw : String) : Option Rat := do
  let s := raw.replace "_" ""
  let (mantStr, expVal) ← match s.splitOn "e" with
    | [m] =>
        match m.splitOn "E" with
        | [m'] => pure (m', (0 : Int))
        | [m', e'] =>
            let e ← parseSignedInt? e'
            pure (m', e)
        | _ => failure
    | [m, e'] =>
        let e ← parseSignedInt? e'
        pure (m, e)
    | _ => failure
  let (digitsStr, fracLen) ← match mantStr.splitOn "." with
    | [i] => pure (i, 0)
    | [i, f] => pure (i ++ f, f.length)
    | _ => failure
  let m ← digitsStr.toNat?
  let totalExp : Int := expVal - (fracLen : Int)
  if totalExp ≥ 0 then
    return mkRat ((m : Int) * ((10 : Int) ^ totalExp.toNat)) 1
  else
    return mkRat (m : Int) (10 ^ (-totalExp).toNat)
where
  parseSignedInt? (s : String) : Option Int :=
    if s.startsWith "-" then
      (s.drop 1).toNat?.map fun k => -(k : Int)
    else if s.startsWith "+" then
      (s.drop 1).toNat?.map fun k => (k : Int)
    else
      s.toNat?.map fun k => (k : Int)

def lookupVar? (ctx : List (Name × Expr)) (name : Name) : Option (Expr × Expr) :=
  match ctx with
  | [] => none
  | (x, τ) :: rest =>
      let restExpr := mkSTyList (rest.map (·.2))
      if x == name then
        some (τ, mkApp2 (mkConst ``Member.here) τ restExpr)
      else
        match lookupVar? rest name with
        | none => none
        | some (σ, mem) => some (σ, mkApp4 (mkConst ``Member.there) σ τ restExpr mem)

def unifySTy (stx : Syntax) (actual expected : Expr) : TermElabM Unit := do
  if !(← isDefEq actual expected) then
    let actual' ← instantiateMVars actual
    let expected' ← instantiateMVars expected
    throwErrorAt stx "smooth type mismatch: expected {expected'}, got {actual'}"

def ensureExpected (stx : Syntax) (res : ElabRes) (expectedTy? : Option Expr) :
    TermElabM ElabRes := do
  match expectedTy? with
  | none => return res
  | some exp =>
      unifySTy stx res.ty exp
      return ⟨exp, res.tm⟩

def whnfTy? (ty? : Option Expr) : MetaM (Option Expr) := do
  match ty? with
  | none => return none
  | some e => return some (← whnf (← instantiateMVars e))

def isKnownConst (ty? : Option Expr) (c : Name) : MetaM Bool := do
  match ← whnfTy? ty? with
  | some e => return e.isConstOf c
  | none => return false

def decomposeFn? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e' ← whnf (← instantiateMVars e)
  if e'.isAppOfArity ``STy.fn 2 then
    return some (e'.appFn!.appArg!, e'.appArg!)
  else
    return none

def decomposeProd? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e' ← whnf (← instantiateMVars e)
  if e'.isAppOfArity ``STy.prod 2 then
    return some (e'.appFn!.appArg!, e'.appArg!)
  else
    return none

def isBareNumLit : TSyntax `smooth_term → Bool
  | `(smooth_term| $_:num) => true
  | _ => false

def isBareSignedNumLit : TSyntax `smooth_term → Bool
  | `(smooth_term| $_:num) => true
  | `(smooth_term| -$_:num) => true
  | _ => false

def isBareBoolLit : TSyntax `smooth_term → Bool
  | `(smooth_term| true) => true
  | `(smooth_term| false) => true
  | _ => false

/-- Map a builtin unary function name to its `UnaryOp` constant `Expr`. -/
def unaryOpExprOfName? : Name → Option Expr
  | `neg => some (mkConst ``UnaryOp.neg)
  | `recip => some (mkConst ``UnaryOp.recip)
  | `exp => some (mkConst ``UnaryOp.exp)
  | `log => some (mkConst ``UnaryOp.log)
  | `sqrt => some (mkConst ``UnaryOp.sqrt)
  | `sin => some (mkConst ``UnaryOp.sin)
  | `cos => some (mkConst ``UnaryOp.cos)
  | `tan => some (mkConst ``UnaryOp.tan)
  | `atan | `arctan => some (mkConst ``UnaryOp.atan)
  | `asin | `arcsin => some (mkConst ``UnaryOp.asin)
  | `acos | `arccos => some (mkConst ``UnaryOp.acos)
  | `sinh => some (mkConst ``UnaryOp.sinh)
  | `cosh => some (mkConst ``UnaryOp.cosh)
  | `tanh => some (mkConst ``UnaryOp.tanh)
  | `asinh | `arsinh => some (mkConst ``UnaryOp.asinh)
  | `acosh | `arcosh => some (mkConst ``UnaryOp.acosh)
  | `atanh | `artanh => some (mkConst ``UnaryOp.atanh)
  | `abs => some (mkConst ``UnaryOp.abs)
  | `relu => some (mkConst ``UnaryOp.relu)
  | `erf => some (mkConst ``UnaryOp.erf)
  | `gamma => some (mkConst ``UnaryOp.gamma)
  | `logGamma => some (mkConst ``UnaryOp.logGamma)
  | _ => none

/-- Map a builtin binary function name to its `BinaryOp` constant `Expr`. -/
def binaryOpExprOfName? : Name → Option Expr
  | `add => some (mkConst ``BinaryOp.add)
  | `sub => some (mkConst ``BinaryOp.sub)
  | `mul => some (mkConst ``BinaryOp.mul)
  | `div => some (mkConst ``BinaryOp.div)
  | `max => some (mkConst ``BinaryOp.max)
  | `min => some (mkConst ``BinaryOp.min)
  | `positivePow => some (mkConst ``BinaryOp.positivePow)
  | _ => none

/-- Flatten a left-nested application syntax node into `(head, args)`. -/
partial def flattenApp : TSyntax `smooth_term → TSyntax `smooth_term × List (TSyntax `smooth_term)
  | `(smooth_term| $f:smooth_term $a:smooth_term) =>
      let (head, args) := flattenApp f
      (head, args ++ [a])
  | stx => (stx, [])

/-- Extract a `Nat` expression from either a `smooth_term` numeral literal or `$(term)`. -/
def elabNatParam (stx : TSyntax `smooth_term) : TermElabM Expr := do
  match stx with
  | `(smooth_term| $n:num) => return mkNatLit n.getNat
  | `(smooth_term| $($t:term)) => Term.elabTerm t (some (mkConst ``Nat))
  | _ => throwErrorAt stx "expected a natural number literal or $(n : Nat)"

/-- Elaborate a closed (or context-matching) Lean term splice. -/
def elabLeanSplice (stx : TSyntax `term) (ctx : List (Name × Expr))
    (expectedTy? : Option Expr) : TermElabM ElabRes := do
  let γ := mkSTyList (ctx.map (·.2))
  let tau ← match expectedTy? with
    | some exp => pure exp
    | none => mkFreshExprMVar (mkConst ``STy)
  let closedTy := mkTermType mkNilSTy tau
  if ctx.isEmpty then
    let tm ← Term.withSynthesize (postpone := .yes) <| Term.elabTerm stx (some closedTy)
    return ⟨tau, tm⟩
  else
    let saved ← saveState
    try
      let tm ← Term.withSynthesize (postpone := .yes) <| Term.elabTerm stx (some closedTy)
      return ⟨tau, mkApp3 (mkConst ``Term.wkClosed) γ tau tm⟩
    catch e =>
      restoreState saved
      let openTy := mkTermType γ tau
      try
        let tm ← Term.withSynthesize (postpone := .yes) <| Term.elabTerm stx (some openTy)
        return ⟨tau, tm⟩
      catch _ =>
        throw e

/-- Flatten binders into `(binderName, optional STy Expr)`. -/
def expandBinders (binders : Array (TSyntax `smooth_binder)) :
    TermElabM (List (Name × Option Expr)) := do
  let mut out : List (Name × Option Expr) := []
  for b in binders do
    match b with
    | `(smooth_binder| $x:ident) =>
        out := out ++ [(x.getId, none)]
    | `(smooth_binder| _) =>
        out := out ++ [(Name.anonymous, none)]
    | `(smooth_binder| ($xs* : $τ:smooth_ty)) =>
        let ty ← elabSmoothTy τ
        for x in xs do
          let nm := if x.raw.isIdent then x.raw.getId else Name.anonymous
          out := out ++ [(nm, some ty)]
    | _ => throwErrorAt b "invalid smooth binder"
  return out

/-- Build `Term.wk (.step .id)` weakening `tm : Term γ τ` into `σ :: γ`. -/
def stepOne (γ σ τ tm : Expr) : Expr :=
  let δ := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) σ γ
  let wk := mkApp4 (mkConst ``Wk.step) γ γ σ (mkApp (mkConst ``Wk.id) γ)
  mkApp5 (mkConst ``Term.wk) γ δ τ wk tm

mutual

/-- Elaborate a `smooth_term` into `ElabRes` (`ty : Expr`, `tm : Term Γ ty`). -/
partial def elabSmoothTerm (ctx : List (Name × Expr)) (stx : TSyntax `smooth_term)
    (expectedTy? : Option Expr) : TermElabM ElabRes := do
  let γ := mkSTyList (ctx.map (·.2))
  let finish (res : ElabRes) := ensureExpected stx res expectedTy?
  if stx.raw.isOfKind ``smoothProj then
    let pStx : TSyntax `smooth_term := ⟨stx.raw[0]!⟩
    let idxStx := stx.raw[2]!
    let n := idxStx.isNatLit?.getD 0
    if n != 1 && n != 2 then
      throwErrorAt idxStx "pair projection must be .1 or .2, got .{n}"
    let α ← mkFreshExprMVar (mkConst ``STy)
    let β ← mkFreshExprMVar (mkConst ``STy)
    if n == 1 then
      if let some exp := expectedTy? then
        unifySTy stx α exp
    else
      if let some exp := expectedTy? then
        unifySTy stx β exp
    let pRes ← elabSmoothTerm ctx pStx (some (mkApp2 (mkConst ``STy.prod) α β))
    if n == 1 then
      return ← finish ⟨α, mkApp4 (mkConst ``Term.fst) γ α β pRes.tm⟩
    else
      return ← finish ⟨β, mkApp4 (mkConst ``Term.snd) γ α β pRes.tm⟩
  match stx with
  | `(smooth_term| ()) =>
      finish ⟨mkConst ``STy.unit, mkApp (mkConst ``Term.unitLit) γ⟩

  | `(smooth_term| $n:num) =>
      if ← isKnownConst expectedTy? ``STy.int then
        finish ⟨mkConst ``STy.int, mkApp2 (mkConst ``Term.intLit) γ (toExpr (n.getNat : Int))⟩
      else
        let q : Rat := (n.getNat : Rat)
        finish ⟨mkConst ``STy.real, mkApp2 (mkConst ``Term.ratLit) γ (mkRatExpr q)⟩

  | `(smooth_term| $s:scientific) =>
      let raw := match s.raw with
        | .atom _ val => val
        | .node _ _ args => args.foldl (fun acc a => acc ++ a.getAtomVal) ""
        | _ => ""
      let some q := parseScientificToRat? raw
        | throwErrorAt s "invalid scientific literal '{raw}'"
      finish ⟨mkConst ``STy.real, mkApp2 (mkConst ``Term.ratLit) γ (mkRatExpr q)⟩

  | `(smooth_term| $($t:term)) =>
      let res ← elabLeanSplice t ctx expectedTy?
      finish res

  | `(smooth_term| ($e:smooth_term)) =>
      elabSmoothTerm ctx e expectedTy?

  | `(smooth_term| ($e:smooth_term : $τ:smooth_ty)) =>
      let ty ← elabSmoothTy τ
      let res ← elabSmoothTerm ctx e (some ty)
      finish res

  | `(smooth_term| ($a:smooth_term, $bs:smooth_term,*)) =>
      let elems := bs.getElems.toList
      let rec elabTuple (first : TSyntax `smooth_term) (rest : List (TSyntax `smooth_term))
          (exp? : Option Expr) : TermElabM ElabRes := do
        match rest with
        | [] => elabSmoothTerm ctx first exp?
        | x :: xs =>
            let (expA?, expB?) ← match exp? with
              | none => pure (none, none)
              | some e =>
                  match ← decomposeProd? e with
                  | some (α, β) => pure (some α, some β)
                  | none =>
                      let α ← mkFreshExprMVar (mkConst ``STy)
                      let β ← mkFreshExprMVar (mkConst ``STy)
                      unifySTy stx (mkApp2 (mkConst ``STy.prod) α β) e
                      pure (some α, some β)
            let resA ← elabSmoothTerm ctx first expA?
            let resB ← elabTuple x xs expB?
            let prodTy := mkApp2 (mkConst ``STy.prod) resA.ty resB.ty
            let pairTm := mkApp5 (mkConst ``Term.pair) γ resA.ty resB.ty resA.tm resB.tm
            return ⟨prodTy, pairTm⟩
      let res ← elabTuple a elems expectedTy?
      finish res

  | `(smooth_term| -$e:smooth_term) =>
      if ← isKnownConst expectedTy? ``STy.int then
        let eRes ← elabSmoothTerm ctx e (some (mkConst ``STy.int))
        let zeroTm := mkApp2 (mkConst ``Term.intLit) γ (toExpr (0 : Int))
        finish ⟨mkConst ``STy.int, mkApp3 (mkConst ``Term.intSub) γ zeroTm eRes.tm⟩
      else
        let eRes ← elabSmoothTerm ctx e expectedTy?
        if ← isKnownConst (some eRes.ty) ``STy.int then
          let zeroTm := mkApp2 (mkConst ``Term.intLit) γ (toExpr (0 : Int))
          finish ⟨mkConst ``STy.int, mkApp3 (mkConst ``Term.intSub) γ zeroTm eRes.tm⟩
        else
          unifySTy e eRes.ty (mkConst ``STy.real)
          let negTm := mkApp3 (mkConst ``Term.unaryOp) γ (mkConst ``UnaryOp.neg) eRes.tm
          finish ⟨mkConst ``STy.real, negTm⟩

  | `(smooth_term| !$e:smooth_term) =>
      if ← isKnownConst expectedTy? ``STy.bool then
        let eRes ← elabSmoothTerm ctx e (some (mkConst ``STy.bool))
        let ff := mkApp2 (mkConst ``Term.boolLit) γ (mkConst ``Bool.false)
        let tt := mkApp2 (mkConst ``Term.boolLit) γ (mkConst ``Bool.true)
        let tm := mkApp5 (mkConst ``Term.ifBool) γ (mkConst ``STy.bool) eRes.tm ff tt
        finish ⟨mkConst ``STy.bool, tm⟩
      else
        let eRes ← elabSmoothTerm ctx e expectedTy?
        if ← isKnownConst (some eRes.ty) ``STy.bool then
          let ff := mkApp2 (mkConst ``Term.boolLit) γ (mkConst ``Bool.false)
          let tt := mkApp2 (mkConst ``Term.boolLit) γ (mkConst ``Bool.true)
          let tm := mkApp5 (mkConst ``Term.ifBool) γ (mkConst ``STy.bool) eRes.tm ff tt
          finish ⟨mkConst ``STy.bool, tm⟩
        else
          unifySTy e eRes.ty (mkConst ``STy.sbool)
          finish ⟨mkConst ``STy.sbool, mkApp2 (mkConst ``Term.sNot) γ eRes.tm⟩

  | `(smooth_term| $a:smooth_term ^ $b:smooth_term) =>
      let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.real))
      if isBareNumLit b then
        let `(smooth_term| $n:num) := b | unreachable!
        finish ⟨mkConst ``STy.real, mkApp3 (mkConst ``Term.powNat) γ (mkNatLit n.getNat) aRes.tm⟩
      else
        let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.real))
        let tm := mkApp4 (mkConst ``Term.binaryOp) γ (mkConst ``BinaryOp.positivePow) aRes.tm bRes.tm
        finish ⟨mkConst ``STy.real, tm⟩

  | `(smooth_term| $a:smooth_term * $b:smooth_term) =>
      let res ← elabOverloadedArith ctx stx ``Term.intMul ``BinaryOp.mul a b expectedTy?
      finish res

  | `(smooth_term| $a:smooth_term / $b:smooth_term) =>
      let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.real))
      let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.real))
      let tm := mkApp4 (mkConst ``Term.binaryOp) γ (mkConst ``BinaryOp.div) aRes.tm bRes.tm
      finish ⟨mkConst ``STy.real, tm⟩

  | `(smooth_term| $a:smooth_term + $b:smooth_term) =>
      let res ← elabOverloadedArith ctx stx ``Term.intAdd ``BinaryOp.add a b expectedTy?
      finish res

  | `(smooth_term| $a:smooth_term - $b:smooth_term) =>
      let res ← elabOverloadedArith ctx stx ``Term.intSub ``BinaryOp.sub a b expectedTy?
      finish res

  | `(smooth_term| $a:smooth_term < $b:smooth_term) =>
      let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.real))
      let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.real))
      finish ⟨mkConst ``STy.sbool, mkApp3 (mkConst ``Term.ltReal) γ aRes.tm bRes.tm⟩

  | `(smooth_term| $a:smooth_term > $b:smooth_term) =>
      let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.real))
      let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.real))
      finish ⟨mkConst ``STy.sbool, mkApp3 (mkConst ``Term.gtReal) γ aRes.tm bRes.tm⟩

  | `(smooth_term| $a:smooth_term <= $b:smooth_term) =>
      let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.int))
      let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.int))
      finish ⟨mkConst ``STy.bool, mkApp3 (mkConst ``Term.intLe) γ aRes.tm bRes.tm⟩

  | `(smooth_term| $a:smooth_term ≤ $b:smooth_term) =>
      let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.int))
      let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.int))
      finish ⟨mkConst ``STy.bool, mkApp3 (mkConst ``Term.intLe) γ aRes.tm bRes.tm⟩

  | `(smooth_term| $a:smooth_term == $b:smooth_term) =>
      let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.int))
      let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.int))
      finish ⟨mkConst ``STy.bool, mkApp3 (mkConst ``Term.intEq) γ aRes.tm bRes.tm⟩

  | `(smooth_term| $a:smooth_term && $b:smooth_term) =>
      if ← isKnownConst expectedTy? ``STy.bool then
        let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.bool))
        let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.bool))
        let ff := mkApp2 (mkConst ``Term.boolLit) γ (mkConst ``Bool.false)
        let tm := mkApp5 (mkConst ``Term.ifBool) γ (mkConst ``STy.bool) aRes.tm bRes.tm ff
        finish ⟨mkConst ``STy.bool, tm⟩
      else if ← isKnownConst expectedTy? ``STy.sbool then
        let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.sbool))
        let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.sbool))
        finish ⟨mkConst ``STy.sbool, mkApp3 (mkConst ``Term.sAnd) γ aRes.tm bRes.tm⟩
      else if !isBareBoolLit a then
        let aRes ← elabSmoothTerm ctx a none
        if ← isKnownConst (some aRes.ty) ``STy.bool then
          let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.bool))
          let ff := mkApp2 (mkConst ``Term.boolLit) γ (mkConst ``Bool.false)
          let tm := mkApp5 (mkConst ``Term.ifBool) γ (mkConst ``STy.bool) aRes.tm bRes.tm ff
          finish ⟨mkConst ``STy.bool, tm⟩
        else
          unifySTy a aRes.ty (mkConst ``STy.sbool)
          let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.sbool))
          finish ⟨mkConst ``STy.sbool, mkApp3 (mkConst ``Term.sAnd) γ aRes.tm bRes.tm⟩
      else
        let bRes ← elabSmoothTerm ctx b none
        if ← isKnownConst (some bRes.ty) ``STy.bool then
          let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.bool))
          let ff := mkApp2 (mkConst ``Term.boolLit) γ (mkConst ``Bool.false)
          let tm := mkApp5 (mkConst ``Term.ifBool) γ (mkConst ``STy.bool) aRes.tm bRes.tm ff
          finish ⟨mkConst ``STy.bool, tm⟩
        else
          unifySTy b bRes.ty (mkConst ``STy.sbool)
          let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.sbool))
          finish ⟨mkConst ``STy.sbool, mkApp3 (mkConst ``Term.sAnd) γ aRes.tm bRes.tm⟩

  | `(smooth_term| $a:smooth_term || $b:smooth_term) =>
      if ← isKnownConst expectedTy? ``STy.bool then
        let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.bool))
        let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.bool))
        let tt := mkApp2 (mkConst ``Term.boolLit) γ (mkConst ``Bool.true)
        let tm := mkApp5 (mkConst ``Term.ifBool) γ (mkConst ``STy.bool) aRes.tm tt bRes.tm
        finish ⟨mkConst ``STy.bool, tm⟩
      else if ← isKnownConst expectedTy? ``STy.sbool then
        let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.sbool))
        let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.sbool))
        finish ⟨mkConst ``STy.sbool, mkApp3 (mkConst ``Term.sOr) γ aRes.tm bRes.tm⟩
      else if !isBareBoolLit a then
        let aRes ← elabSmoothTerm ctx a none
        if ← isKnownConst (some aRes.ty) ``STy.bool then
          let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.bool))
          let tt := mkApp2 (mkConst ``Term.boolLit) γ (mkConst ``Bool.true)
          let tm := mkApp5 (mkConst ``Term.ifBool) γ (mkConst ``STy.bool) aRes.tm tt bRes.tm
          finish ⟨mkConst ``STy.bool, tm⟩
        else
          unifySTy a aRes.ty (mkConst ``STy.sbool)
          let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.sbool))
          finish ⟨mkConst ``STy.sbool, mkApp3 (mkConst ``Term.sOr) γ aRes.tm bRes.tm⟩
      else
        let bRes ← elabSmoothTerm ctx b none
        if ← isKnownConst (some bRes.ty) ``STy.bool then
          let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.bool))
          let tt := mkApp2 (mkConst ``Term.boolLit) γ (mkConst ``Bool.true)
          let tm := mkApp5 (mkConst ``Term.ifBool) γ (mkConst ``STy.bool) aRes.tm tt bRes.tm
          finish ⟨mkConst ``STy.bool, tm⟩
        else
          unifySTy b bRes.ty (mkConst ``STy.sbool)
          let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.sbool))
          finish ⟨mkConst ``STy.sbool, mkApp3 (mkConst ``Term.sOr) γ aRes.tm bRes.tm⟩

  | `(smooth_term| fun $bs:smooth_binder* => $body:smooth_term) =>
      let binders ← expandBinders bs
      let res ← elabLam ctx binders body expectedTy? stx
      finish res

  | `(smooth_term| λ $bs:smooth_binder* => $body:smooth_term) =>
      let binders ← expandBinders bs
      let res ← elabLam ctx binders body expectedTy? stx
      finish res

  | `(smooth_term| let $x:ident $[: $τ?]? := $val:smooth_term; $body:smooth_term) =>
      let valExp? ← match τ? with
        | some τ => some <$> elabSmoothTy τ
        | none => pure none
      let valRes ← elabSmoothTerm ctx val valExp?
      let bodyRes ← elabSmoothTerm ((x.getId, valRes.ty) :: ctx) body expectedTy?
      let tm := mkApp5 (mkConst ``Term.letE) γ valRes.ty bodyRes.ty valRes.tm bodyRes.tm
      finish ⟨bodyRes.ty, tm⟩

  | `(smooth_term| if $c:smooth_term then $t:smooth_term else $e:smooth_term) =>
      let cRes ← elabSmoothTerm ctx c (some (mkConst ``STy.bool))
      let tRes ← elabSmoothTerm ctx t expectedTy?
      let eRes ← elabSmoothTerm ctx e (some tRes.ty)
      let tm := mkApp5 (mkConst ``Term.ifBool) γ tRes.ty cRes.tm tRes.tm eRes.tm
      finish ⟨tRes.ty, tm⟩

  | `(smooth_term| $id:ident) =>
      elabAtomIdent ctx id expectedTy?

  | `(smooth_term| $_:smooth_term $_:smooth_term) =>
      let (head, args) := flattenApp stx
      elabAppSpine ctx head args expectedTy?

  | _ => throwErrorAt stx "unsupported smooth term syntax"

/-- Elaborate overloaded `+`, `-`, `*` on `.int` or `.real`. -/
partial def elabOverloadedArith (ctx : List (Name × Expr)) (stx : Syntax)
    (intCtor binOpCtor : Name)
    (a b : TSyntax `smooth_term) (expectedTy? : Option Expr) : TermElabM ElabRes := do
  let γ := mkSTyList (ctx.map (·.2))
  let mkReal (aRes bRes : ElabRes) : ElabRes :=
    ⟨mkConst ``STy.real, mkApp4 (mkConst ``Term.binaryOp) γ (mkConst binOpCtor) aRes.tm bRes.tm⟩
  let mkInt (aRes bRes : ElabRes) : ElabRes :=
    ⟨mkConst ``STy.int, mkApp3 (mkConst intCtor) γ aRes.tm bRes.tm⟩
  if ← isKnownConst expectedTy? ``STy.int then
    let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.int))
    let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.int))
    return mkInt aRes bRes
  else if ← isKnownConst expectedTy? ``STy.real then
    let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.real))
    let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.real))
    return mkReal aRes bRes
  else if !isBareSignedNumLit a then
    let aRes ← elabSmoothTerm ctx a none
    if ← isKnownConst (some aRes.ty) ``STy.int then
      let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.int))
      return mkInt aRes bRes
    else
      unifySTy stx aRes.ty (mkConst ``STy.real)
      let bRes ← elabSmoothTerm ctx b (some (mkConst ``STy.real))
      return mkReal aRes bRes
  else
    let bRes ← elabSmoothTerm ctx b none
    if ← isKnownConst (some bRes.ty) ``STy.int then
      let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.int))
      return mkInt aRes bRes
    else
      unifySTy stx bRes.ty (mkConst ``STy.real)
      let aRes ← elabSmoothTerm ctx a (some (mkConst ``STy.real))
      return mkReal aRes bRes

/-- Elaborate a lambda telescope with bidirectional type propagation. -/
partial def elabLam (ctx : List (Name × Expr)) (binders : List (Name × Option Expr))
    (body : TSyntax `smooth_term) (expectedTy? : Option Expr) (stx : Syntax) :
    TermElabM ElabRes := do
  match binders with
  | [] => elabSmoothTerm ctx body expectedTy?
  | (name, ann?) :: rest =>
      let γ := mkSTyList (ctx.map (·.2))
      let (domTy, bodyExp?) ← match expectedTy? with
        | none =>
            let α ← match ann? with
              | some t => pure t
              | none => mkFreshExprMVar (mkConst ``STy)
            pure (α, none)
        | some exp =>
            match ← decomposeFn? exp with
            | some (expDom, expCod) =>
                let α ← match ann? with
                  | some t =>
                      unifySTy stx t expDom
                      pure t
                  | none => pure expDom
                pure (α, some expCod)
            | none =>
                let α ← match ann? with
                  | some t => pure t
                  | none => mkFreshExprMVar (mkConst ``STy)
                let β ← mkFreshExprMVar (mkConst ``STy)
                unifySTy stx (mkApp2 (mkConst ``STy.fn) α β) exp
                pure (α, some β)
      let bodyRes ← elabLam ((name, domTy) :: ctx) rest body bodyExp? stx
      let fnTy := mkApp2 (mkConst ``STy.fn) domTy bodyRes.ty
      let lamTm := mkApp4 (mkConst ``Term.lam) γ domTy bodyRes.ty bodyRes.tm
      return ⟨fnTy, lamTm⟩

/-- Apply a compiled function `ElabRes` to a list of argument syntaxes. -/
partial def applyArgs (ctx : List (Name × Expr)) (fnRes : ElabRes)
    (args : List (TSyntax `smooth_term)) (stx : Syntax) : TermElabM ElabRes := do
  let γ := mkSTyList (ctx.map (·.2))
  match args with
  | [] => return fnRes
  | arg :: rest =>
      let (dom, cod) ← match ← decomposeFn? fnRes.ty with
        | some p => pure p
        | none =>
            let α ← mkFreshExprMVar (mkConst ``STy)
            let β ← mkFreshExprMVar (mkConst ``STy)
            unifySTy stx fnRes.ty (mkApp2 (mkConst ``STy.fn) α β)
            pure (α, β)
      let argRes ← elabSmoothTerm ctx arg (some dom)
      let appTm := mkApp5 (mkConst ``Term.app) γ dom cod fnRes.tm argRes.tm
      applyArgs ctx ⟨cod, appTm⟩ rest stx

/-- Elaborate a bare identifier (local bound variable, nullary/eta-expanded builtin, or Lean splice). -/
partial def elabAtomIdent (ctx : List (Name × Expr)) (id : Ident)
    (expectedTy? : Option Expr) : TermElabM ElabRes := do
  elabAppSpine ctx (← `(smooth_term| $id:ident)) [] expectedTy?

/-- Elaborate an application spine `(head, args)`, recognizing builtins when not shadowed in `ctx`. -/
partial def elabAppSpine (ctx : List (Name × Expr)) (head : TSyntax `smooth_term)
    (args : List (TSyntax `smooth_term)) (expectedTy? : Option Expr) : TermElabM ElabRes := do
  let γ := mkSTyList (ctx.map (·.2))
  let finish (res : ElabRes) := ensureExpected head res expectedTy?
  let r := Lean.mkConst ``STy.real
  let sb := Lean.mkConst ``STy.sbool
  let zi := Lean.mkConst ``STy.int
  let bl := Lean.mkConst ``STy.bool
  let fnRR := mkApp2 (mkConst ``STy.fn) r r
  let fnRS := mkApp2 (mkConst ``STy.fn) r sb
  let elab1 (dom cod : Expr) (ctor : Name) : TermElabM ElabRes := do
    match args with
    | [] =>
        let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) dom γ
        let v0 := mkApp3 (mkConst ``Term.var) γ1 dom (mkApp2 (mkConst ``Member.here) dom γ)
        let body := mkApp2 (mkConst ctor) γ1 v0
        let tm := mkApp4 (mkConst ``Term.lam) γ dom cod body
        return ⟨mkApp2 (mkConst ``STy.fn) dom cod, tm⟩
    | a :: rest =>
        let aRes ← elabSmoothTerm ctx a (some dom)
        let tm := mkApp2 (mkConst ctor) γ aRes.tm
        applyArgs ctx ⟨cod, tm⟩ rest head
  let elab2 (dom1 dom2 cod : Expr) (ctor : Name) : TermElabM ElabRes := do
    match args with
    | [] =>
        let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) dom1 γ
        let γ2 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) dom2 γ1
        let v1 := mkApp3 (mkConst ``Term.var) γ2 dom1
          (mkApp4 (mkConst ``Member.there) dom1 dom2 γ1 (mkApp2 (mkConst ``Member.here) dom1 γ))
        let v0 := mkApp3 (mkConst ``Term.var) γ2 dom2 (mkApp2 (mkConst ``Member.here) dom2 γ1)
        let body := mkApp3 (mkConst ctor) γ2 v1 v0
        let inner := mkApp4 (mkConst ``Term.lam) γ1 dom2 cod body
        let outer := mkApp4 (mkConst ``Term.lam) γ dom1 (mkApp2 (mkConst ``STy.fn) dom2 cod) inner
        return ⟨mkApp2 (mkConst ``STy.fn) dom1 (mkApp2 (mkConst ``STy.fn) dom2 cod), outer⟩
    | [a] =>
        let aRes ← elabSmoothTerm ctx a (some dom1)
        let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) dom2 γ
        let aWk := stepOne γ dom2 dom1 aRes.tm
        let v0 := mkApp3 (mkConst ``Term.var) γ1 dom2 (mkApp2 (mkConst ``Member.here) dom2 γ)
        let body := mkApp3 (mkConst ctor) γ1 aWk v0
        let tm := mkApp4 (mkConst ``Term.lam) γ dom2 cod body
        return ⟨mkApp2 (mkConst ``STy.fn) dom2 cod, tm⟩
    | a :: b :: rest =>
        let aRes ← elabSmoothTerm ctx a (some dom1)
        let bRes ← elabSmoothTerm ctx b (some dom2)
        let tm := mkApp3 (mkConst ctor) γ aRes.tm bRes.tm
        applyArgs ctx ⟨cod, tm⟩ rest head
  match head with
  | `(smooth_term| $id:ident) =>
      let name := id.getId
      -- 1. Bound variable in smooth context takes highest precedence.
      if let some (varTy, mem) := lookupVar? ctx name then
        finish (← applyArgs ctx ⟨varTy, mkApp3 (mkConst ``Term.var) γ varTy mem⟩ args head)
      -- 2. Unary real operations.
      else if let some opExpr := unaryOpExprOfName? name then
        let res ← match args with
          | [] =>
              let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) r γ
              let v0 := mkApp3 (mkConst ``Term.var) γ1 r (mkApp2 (mkConst ``Member.here) r γ)
              let body := mkApp3 (mkConst ``Term.unaryOp) γ1 opExpr v0
              let tm := mkApp4 (mkConst ``Term.lam) γ r r body
              pure ⟨fnRR, tm⟩
          | a :: rest =>
              let aRes ← elabSmoothTerm ctx a (some r)
              let tm := mkApp3 (mkConst ``Term.unaryOp) γ opExpr aRes.tm
              applyArgs ctx ⟨r, tm⟩ rest head
        finish res
      -- 3. Binary real operations.
      else if let some opExpr := binaryOpExprOfName? name then
        let res ← match args with
          | [] =>
              let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) r γ
              let γ2 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) r γ1
              let v1 := mkApp3 (mkConst ``Term.var) γ2 r
                (mkApp4 (mkConst ``Member.there) r r γ1 (mkApp2 (mkConst ``Member.here) r γ))
              let v0 := mkApp3 (mkConst ``Term.var) γ2 r (mkApp2 (mkConst ``Member.here) r γ1)
              let body := mkApp4 (mkConst ``Term.binaryOp) γ2 opExpr v1 v0
              let inner := mkApp4 (mkConst ``Term.lam) γ1 r r body
              let outer := mkApp4 (mkConst ``Term.lam) γ r fnRR inner
              pure ⟨mkApp2 (mkConst ``STy.fn) r fnRR, outer⟩
          | [a] =>
              let aRes ← elabSmoothTerm ctx a (some r)
              let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) r γ
              let aWk := stepOne γ r r aRes.tm
              let v0 := mkApp3 (mkConst ``Term.var) γ1 r (mkApp2 (mkConst ``Member.here) r γ)
              let body := mkApp4 (mkConst ``Term.binaryOp) γ1 opExpr aWk v0
              let tm := mkApp4 (mkConst ``Term.lam) γ r r body
              pure ⟨fnRR, tm⟩
          | a :: b :: rest =>
              let aRes ← elabSmoothTerm ctx a (some r)
              let bRes ← elabSmoothTerm ctx b (some r)
              let tm := mkApp4 (mkConst ``Term.binaryOp) γ opExpr aRes.tm bRes.tm
              applyArgs ctx ⟨r, tm⟩ rest head
        finish res
      else
        match name with
        | `pi | `π =>
            finish (← applyArgs ctx ⟨r, mkApp (mkConst ``Term.pi) γ⟩ args head)
        | `strue =>
            finish (← applyArgs ctx ⟨sb, mkApp2 (mkConst ``Term.sboolLit) γ (mkConst ``Bool.true)⟩ args head)
        | `sfalse =>
            finish (← applyArgs ctx ⟨sb, mkApp2 (mkConst ``Term.sboolLit) γ (mkConst ``Bool.false)⟩ args head)
        | `true =>
            let res ← if ← isKnownConst expectedTy? ``STy.sbool then
              applyArgs ctx ⟨sb, mkApp2 (mkConst ``Term.sboolLit) γ (mkConst ``Bool.true)⟩ args head
            else
              applyArgs ctx ⟨bl, mkApp2 (mkConst ``Term.boolLit) γ (mkConst ``Bool.true)⟩ args head
            finish res
        | `false =>
            let res ← if ← isKnownConst expectedTy? ``STy.sbool then
              applyArgs ctx ⟨sb, mkApp2 (mkConst ``Term.sboolLit) γ (mkConst ``Bool.false)⟩ args head
            else
              applyArgs ctx ⟨bl, mkApp2 (mkConst ``Term.boolLit) γ (mkConst ``Bool.false)⟩ args head
            finish res
        | `intToReal => finish (← elab1 zi r ``Term.intToReal)
        | `sNot => finish (← elab1 sb sb ``Term.sNot)
        | `integral01 => finish (← elab1 fnRR r ``Term.integral01)
        | `max01 => finish (← elab1 fnRR r ``Term.max01)
        | `min01 => finish (← elab1 fnRR r ``Term.min01)
        | `argmax01 => finish (← elab1 fnRR r ``Term.argmax01)
        | `argmin01 => finish (← elab1 fnRR r ``Term.argmin01)
        | `forall01 => finish (← elab1 fnRS sb ``Term.forall01)
        | `exists01 => finish (← elab1 fnRS sb ``Term.exists01)
        | `cutRoot => finish (← elab1 fnRR r ``Term.cutRoot)
        | `firstRoot => finish (← elab1 fnRR r ``Term.firstRoot)
        | `gaussianIntegral => finish (← elab1 fnRR r ``Term.gaussianIntegral)
        | `deriv => finish (← elab2 fnRR r r ``Term.deriv)
        | `gammaExpectation => finish (← elab2 r fnRR r ``Term.gammaExpectation)
        | `poissonExpectation => finish (← elab2 r fnRR r ``Term.poissonExpectation)
        | `ltReal => finish (← elab2 r r sb ``Term.ltReal)
        | `gtReal => finish (← elab2 r r sb ``Term.gtReal)
        | `sAnd => finish (← elab2 sb sb sb ``Term.sAnd)
        | `sOr => finish (← elab2 sb sb sb ``Term.sOr)
        | `intAdd => finish (← elab2 zi zi zi ``Term.intAdd)
        | `intSub => finish (← elab2 zi zi zi ``Term.intSub)
        | `intMul => finish (← elab2 zi zi zi ``Term.intMul)
        | `intLe => finish (← elab2 zi zi bl ``Term.intLe)
        | `intEq => finish (← elab2 zi zi bl ``Term.intEq)
        | `fst =>
            match args with
            | a :: rest =>
                let α ← mkFreshExprMVar (mkConst ``STy)
                let β ← mkFreshExprMVar (mkConst ``STy)
                let aRes ← elabSmoothTerm ctx a (some (mkApp2 (mkConst ``STy.prod) α β))
                let tm := mkApp4 (mkConst ``Term.fst) γ α β aRes.tm
                finish (← applyArgs ctx ⟨α, tm⟩ rest head)
            | [] => throwErrorAt head "fst requires an argument"
        | `snd =>
            match args with
            | a :: rest =>
                let α ← mkFreshExprMVar (mkConst ``STy)
                let β ← mkFreshExprMVar (mkConst ``STy)
                let aRes ← elabSmoothTerm ctx a (some (mkApp2 (mkConst ``STy.prod) α β))
                let tm := mkApp4 (mkConst ``Term.snd) γ α β aRes.tm
                finish (← applyArgs ctx ⟨β, tm⟩ rest head)
            | [] => throwErrorAt head "snd requires an argument"
        | `powNat =>
            match args with
            | nStx :: a :: rest =>
                let nExpr ← elabNatParam nStx
                let aRes ← elabSmoothTerm ctx a (some r)
                let tm := mkApp3 (mkConst ``Term.powNat) γ nExpr aRes.tm
                finish (← applyArgs ctx ⟨r, tm⟩ rest head)
            | [nStx] =>
                let nExpr ← elabNatParam nStx
                let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) r γ
                let v0 := mkApp3 (mkConst ``Term.var) γ1 r (mkApp2 (mkConst ``Member.here) r γ)
                let body := mkApp3 (mkConst ``Term.powNat) γ1 nExpr v0
                let tm := mkApp4 (mkConst ``Term.lam) γ r r body
                finish ⟨fnRR, tm⟩
            | [] => throwErrorAt head "powNat requires a natural exponent"
        | `nthDeriv =>
            match args with
            | nStx :: f :: x :: rest =>
                let nExpr ← elabNatParam nStx
                let fRes ← elabSmoothTerm ctx f (some fnRR)
                let xRes ← elabSmoothTerm ctx x (some r)
                let tm := mkApp4 (mkConst ``Term.nthDeriv) γ nExpr fRes.tm xRes.tm
                finish (← applyArgs ctx ⟨r, tm⟩ rest head)
            | [nStx, f] =>
                let nExpr ← elabNatParam nStx
                let fRes ← elabSmoothTerm ctx f (some fnRR)
                let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) r γ
                let fWk := stepOne γ r fnRR fRes.tm
                let v0 := mkApp3 (mkConst ``Term.var) γ1 r (mkApp2 (mkConst ``Member.here) r γ)
                let body := mkApp4 (mkConst ``Term.nthDeriv) γ1 nExpr fWk v0
                let tm := mkApp4 (mkConst ``Term.lam) γ r r body
                finish ⟨fnRR, tm⟩
            | [nStx] =>
                let nExpr ← elabNatParam nStx
                let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) fnRR γ
                let γ2 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) r γ1
                let v1 := mkApp3 (mkConst ``Term.var) γ2 fnRR
                  (mkApp4 (mkConst ``Member.there) fnRR r γ1 (mkApp2 (mkConst ``Member.here) fnRR γ))
                let v0 := mkApp3 (mkConst ``Term.var) γ2 r (mkApp2 (mkConst ``Member.here) r γ1)
                let body := mkApp4 (mkConst ``Term.nthDeriv) γ2 nExpr v1 v0
                let inner := mkApp4 (mkConst ``Term.lam) γ1 r r body
                let outer := mkApp4 (mkConst ``Term.lam) γ fnRR fnRR inner
                finish ⟨mkApp2 (mkConst ``STy.fn) fnRR fnRR, outer⟩
            | [] => throwErrorAt head "nthDeriv requires an order parameter"
        | `natRec =>
            match args with
            | nStx :: zStx :: stepStx :: rest =>
                let nExpr ← elabNatParam nStx
                let τ ← match expectedTy? with
                  | some exp =>
                      if rest.isEmpty then pure exp else mkFreshExprMVar (mkConst ``STy)
                  | none => mkFreshExprMVar (mkConst ``STy)
                let zRes ← elabSmoothTerm ctx zStx (some τ)
                let stepTy := mkApp2 (mkConst ``STy.fn) zi (mkApp2 (mkConst ``STy.fn) τ τ)
                let stepRes ← elabSmoothTerm ctx stepStx (some stepTy)
                let tm := mkApp5 (mkConst ``Term.natRec) γ τ nExpr zRes.tm stepRes.tm
                finish (← applyArgs ctx ⟨τ, tm⟩ rest head)
            | _ => throwErrorAt head "natRec requires 3 arguments: natRec n base step"
        | _ =>
            -- 4. Automatic splicing of closed Lean `Term [] τ` identifiers via `wkClosed`.
            let headExp? := if args.isEmpty then expectedTy? else none
            let headRes ← elabLeanSplice id ctx headExp?
            finish (← applyArgs ctx headRes args head)
  | _ =>
      let headExp? := if args.isEmpty then expectedTy? else none
      let headRes ← elabSmoothTerm ctx head headExp?
      finish (← applyArgs ctx headRes args head)

end

end ElabInternal

/-- Elaborate `smooth[ ... ]` into a typed `Smooth.Lang.Term Γ τ`. -/
elab "smooth[" t:smooth_term "]" : term <= expectedType => do
  let exp ← whnf (← instantiateMVars expectedType)
  if exp.isAppOfArity ``Smooth.Lang.Term 2 then
    let expΓ := exp.appFn!.appArg!
    let expτ := exp.appArg!
    let res ← ElabInternal.elabSmoothTerm [] t (some expτ)
    let nilExpr := ElabInternal.mkNilSTy
    if ← isDefEq expΓ nilExpr then
      return res.tm
    else
      return mkApp3 (mkConst ``Term.wkClosed) expΓ res.ty res.tm
  else
    let res ← ElabInternal.elabSmoothTerm [] t none
    return res.tm

end Smooth.Lang
