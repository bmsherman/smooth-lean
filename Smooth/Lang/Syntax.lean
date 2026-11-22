module

@[expose] public section

/-!
# Smooth Surface Language Syntax (`Smooth.Lang.Syntax`)

Intrinsically-typed de Bruijn AST for the `Smooth` differentiable real-analysis language.

- `STy` defines value types (`unit`, `real`, `sbool`, `int`, `bool`, `prod`, `fn`) along with
  domain-specific aliases `OShape`, `KShape`, `Maximizer`, and `Integral`.
- `Member` and `Wk` represent de Bruijn variable indices and context weakenings.
- `Term Γ τ` represents well-typed expressions in context `Γ` of type `τ`, including
  differentiation (`deriv`, `nthDeriv`), compact integration/optimization/quantification
  (`integral01`, `max01`, `min01`, `argmax01`, `argmin01`, `forall01`, `exists01`),
  root finding (`cutRoot`, `firstRoot`), and unbounded expectations (`gaussianIntegral`,
  `gammaExpectation`, `poissonExpectation`).
-/

namespace Smooth.Lang

/-- Types of the `Smooth` surface language. -/
inductive STy : Type where
  | unit
  | real
  | sbool
  | int
  | bool
  | prod (α β : STy)
  | fn (α β : STy)
  deriving DecidableEq, Repr, Inhabited

/-- Open subset predicate `τ → SBool` (positive values denote membership). -/
abbrev OShape (τ : STy) : STy := .fn τ .sbool

/-- Compact subset representation `(τ → SBool) → SBool` via universal quantification. -/
abbrev KShape (τ : STy) : STy := .fn (.fn τ .sbool) .sbool

/-- Compact optimization domain `(τ → ℝ) → ℝ` via supremum over the set. -/
abbrev Maximizer (τ : STy) : STy := .fn (.fn τ .real) .real

/-- Integration / probability distribution representation `(τ → ℝ) → ℝ` via expectation. -/
abbrev Integral (τ : STy) : STy := .fn (.fn τ .real) .real

/-- Proof-relevant de Bruijn variable membership in a typing context `Γ`. -/
inductive Member : STy → List STy → Type where
  | here  : {τ : STy} → {Γ : List STy} → Member τ (τ :: Γ)
  | there : {τ σ : STy} → {Γ : List STy} → Member τ Γ → Member τ (σ :: Γ)
  deriving DecidableEq, Repr

/-- Context weakening morphisms `Wk Γ Δ` (order-preserving embeddings from `Γ` into `Δ`). -/
inductive Wk : List STy → List STy → Type where
  | id   : {Γ : List STy} → Wk Γ Γ
  | step : {Γ Δ : List STy} → {σ : STy} → Wk Γ Δ → Wk Γ (σ :: Δ)
  | lift : {Γ Δ : List STy} → {σ : STy} → Wk Γ Δ → Wk (σ :: Γ) (σ :: Δ)
  deriving DecidableEq, Repr

namespace Wk

/-- Composition of context weakenings (`w₂ ∘ w₁`). -/
def comp : {Γ Δ Ξ : List STy} → Wk Δ Ξ → Wk Γ Δ → Wk Γ Ξ
  | _, _, _, .id, w₁ => w₁
  | _, _, _, .step w₂, w₁ => .step (comp w₂ w₁)
  | _, _, _, .lift w₂, .id => .lift w₂
  | _, _, _, .lift w₂, .step w₁ => .step (comp w₂ w₁)
  | _, _, _, .lift w₂, .lift w₁ => .lift (comp w₂ w₁)

/-- Canonical weakening from the empty context `[]` into any context `Γ`. -/
def wkClosed : {Γ : List STy} → Wk [] Γ
  | [] => .id
  | _ :: _ => .step wkClosed

@[simp]
theorem comp_id {Γ Δ : List STy} (w : Wk Γ Δ) : comp w .id = w := by
  induction w with
  | id => rfl
  | step _ ih => simp [comp, ih]
  | lift _ _ => rfl

@[simp]
theorem id_comp {Γ Δ : List STy} (w : Wk Γ Δ) : comp .id w = w := rfl

end Wk

/-- Apply a context weakening to a de Bruijn variable index. -/
def Member.wk {τ : STy} : {Γ Δ : List STy} → Wk Γ Δ → Member τ Γ → Member τ Δ
  | _, _, .id, m => m
  | _, _, .step w, m => .there (Member.wk w m)
  | _, _, .lift _, .here => .here
  | _, _, .lift w, .there m => .there (Member.wk w m)

@[simp]
theorem Member.wk_id {τ : STy} {Γ : List STy} (m : Member τ Γ) :
    Member.wk .id m = m := rfl

theorem Member.wk_comp {τ : STy} :
    {Γ Δ Ξ : List STy} → (w₂ : Wk Δ Ξ) → (w₁ : Wk Γ Δ) → (m : Member τ Γ) →
    Member.wk (Wk.comp w₂ w₁) m = Member.wk w₂ (Member.wk w₁ m)
  | _, _, _, .id, _, _ => rfl
  | _, _, _, .step w₂, w₁, m => by simp [Wk.comp, Member.wk, Member.wk_comp w₂ w₁ m]
  | _, _, _, .lift _, .id, _ => rfl
  | _, _, _, .lift w₂, .step w₁, m => by simp [Wk.comp, Member.wk, Member.wk_comp w₂ w₁ m]
  | _, _, _, .lift _, .lift _, .here => rfl
  | _, _, _, .lift w₂, .lift w₁, .there m => by simp [Wk.comp, Member.wk, Member.wk_comp w₂ w₁ m]

/-- Primitive unary real-valued operations. -/
inductive UnaryOp : Type where
  | neg
  | recip
  | exp
  | log
  | sqrt
  | sin
  | cos
  | tan
  | atan
  | asin
  | acos
  | sinh
  | cosh
  | tanh
  | asinh
  | acosh
  | atanh
  | abs
  | relu
  | erf
  | gamma
  | logGamma
  deriving DecidableEq, Repr

/-- Primitive binary real-valued operations. -/
inductive BinaryOp : Type where
  | add
  | sub
  | mul
  | div
  | max
  | min
  | positivePow
  deriving DecidableEq, Repr

/-- Intrinsically-typed terms of the `Smooth` surface language. -/
inductive Term : List STy → STy → Type where
  | var                : {Γ : List STy} → {τ : STy} → Member τ Γ → Term Γ τ
  | lam                : {Γ : List STy} → {α β : STy} → Term (α :: Γ) β → Term Γ (.fn α β)
  | app                : {Γ : List STy} → {α β : STy} → Term Γ (.fn α β) → Term Γ α → Term Γ β
  | letE               : {Γ : List STy} → {α β : STy} → Term Γ α → Term (α :: Γ) β → Term Γ β
  | unitLit            : {Γ : List STy} → Term Γ .unit
  | pair               : {Γ : List STy} → {α β : STy} → Term Γ α → Term Γ β → Term Γ (.prod α β)
  | fst                : {Γ : List STy} → {α β : STy} → Term Γ (.prod α β) → Term Γ α
  | snd                : {Γ : List STy} → {α β : STy} → Term Γ (.prod α β) → Term Γ β
  | ratLit             : {Γ : List STy} → Rat → Term Γ .real
  | pi                 : {Γ : List STy} → Term Γ .real
  | intLit             : {Γ : List STy} → Int → Term Γ .int
  | intToReal          : {Γ : List STy} → Term Γ .int → Term Γ .real
  | intAdd             : {Γ : List STy} → Term Γ .int → Term Γ .int → Term Γ .int
  | intSub             : {Γ : List STy} → Term Γ .int → Term Γ .int → Term Γ .int
  | intMul             : {Γ : List STy} → Term Γ .int → Term Γ .int → Term Γ .int
  | intLe              : {Γ : List STy} → Term Γ .int → Term Γ .int → Term Γ .bool
  | intEq              : {Γ : List STy} → Term Γ .int → Term Γ .int → Term Γ .bool
  | boolLit            : {Γ : List STy} → Bool → Term Γ .bool
  | ifBool             : {Γ : List STy} → {τ : STy} → Term Γ .bool → Term Γ τ → Term Γ τ → Term Γ τ
  | natRec             : {Γ : List STy} → {τ : STy} → Nat → Term Γ τ → Term Γ (.fn .int (.fn τ τ)) → Term Γ τ
  | unaryOp            : {Γ : List STy} → UnaryOp → Term Γ .real → Term Γ .real
  | binaryOp           : {Γ : List STy} → BinaryOp → Term Γ .real → Term Γ .real → Term Γ .real
  | powNat             : {Γ : List STy} → Nat → Term Γ .real → Term Γ .real
  | sboolLit           : {Γ : List STy} → Bool → Term Γ .sbool
  | ltReal             : {Γ : List STy} → Term Γ .real → Term Γ .real → Term Γ .sbool
  | gtReal             : {Γ : List STy} → Term Γ .real → Term Γ .real → Term Γ .sbool
  | sNot               : {Γ : List STy} → Term Γ .sbool → Term Γ .sbool
  | sAnd               : {Γ : List STy} → Term Γ .sbool → Term Γ .sbool → Term Γ .sbool
  | sOr                : {Γ : List STy} → Term Γ .sbool → Term Γ .sbool → Term Γ .sbool
  | deriv              : {Γ : List STy} → Term Γ (.fn .real .real) → Term Γ .real → Term Γ .real
  | nthDeriv           : {Γ : List STy} → Nat → Term Γ (.fn .real .real) → Term Γ .real → Term Γ .real
  | integral01         : {Γ : List STy} → Term Γ (.fn .real .real) → Term Γ .real
  | max01              : {Γ : List STy} → Term Γ (.fn .real .real) → Term Γ .real
  | min01              : {Γ : List STy} → Term Γ (.fn .real .real) → Term Γ .real
  | argmax01           : {Γ : List STy} → Term Γ (.fn .real .real) → Term Γ .real
  | argmin01           : {Γ : List STy} → Term Γ (.fn .real .real) → Term Γ .real
  | forall01           : {Γ : List STy} → Term Γ (.fn .real .sbool) → Term Γ .sbool
  | exists01           : {Γ : List STy} → Term Γ (.fn .real .sbool) → Term Γ .sbool
  | cutRoot            : {Γ : List STy} → Term Γ (.fn .real .real) → Term Γ .real
  | firstRoot          : {Γ : List STy} → Term Γ (.fn .real .real) → Term Γ .real
  | gaussianIntegral   : {Γ : List STy} → Term Γ (.fn .real .real) → Term Γ .real
  | gammaExpectation   : {Γ : List STy} → Term Γ .real → Term Γ (.fn .real .real) → Term Γ .real
  | poissonExpectation : {Γ : List STy} → Term Γ .real → Term Γ (.fn .real .real) → Term Γ .real

namespace Term

/-- Weaken a term along a context morphism `Wk Γ Δ`. -/
def wk : {Γ Δ : List STy} → {τ : STy} → Wk Γ Δ → Term Γ τ → Term Δ τ
  | _, _, _, w, .var m => .var (Member.wk w m)
  | _, _, _, w, .lam body => .lam (wk (.lift w) body)
  | _, _, _, w, .app f a => .app (wk w f) (wk w a)
  | _, _, _, w, .letE e body => .letE (wk w e) (wk (.lift w) body)
  | _, _, _, _, .unitLit => .unitLit
  | _, _, _, w, .pair a b => .pair (wk w a) (wk w b)
  | _, _, _, w, .fst p => .fst (wk w p)
  | _, _, _, w, .snd p => .snd (wk w p)
  | _, _, _, _, .ratLit q => .ratLit q
  | _, _, _, _, .pi => .pi
  | _, _, _, _, .intLit n => .intLit n
  | _, _, _, w, .intToReal e => .intToReal (wk w e)
  | _, _, _, w, .intAdd a b => .intAdd (wk w a) (wk w b)
  | _, _, _, w, .intSub a b => .intSub (wk w a) (wk w b)
  | _, _, _, w, .intMul a b => .intMul (wk w a) (wk w b)
  | _, _, _, w, .intLe a b => .intLe (wk w a) (wk w b)
  | _, _, _, w, .intEq a b => .intEq (wk w a) (wk w b)
  | _, _, _, _, .boolLit b => .boolLit b
  | _, _, _, w, .ifBool c t e => .ifBool (wk w c) (wk w t) (wk w e)
  | _, _, _, w, .natRec n z step => .natRec n (wk w z) (wk w step)
  | _, _, _, w, .unaryOp op e => .unaryOp op (wk w e)
  | _, _, _, w, .binaryOp op a b => .binaryOp op (wk w a) (wk w b)
  | _, _, _, w, .powNat n e => .powNat n (wk w e)
  | _, _, _, _, .sboolLit b => .sboolLit b
  | _, _, _, w, .ltReal a b => .ltReal (wk w a) (wk w b)
  | _, _, _, w, .gtReal a b => .gtReal (wk w a) (wk w b)
  | _, _, _, w, .sNot x => .sNot (wk w x)
  | _, _, _, w, .sAnd a b => .sAnd (wk w a) (wk w b)
  | _, _, _, w, .sOr a b => .sOr (wk w a) (wk w b)
  | _, _, _, w, .deriv f x => .deriv (wk w f) (wk w x)
  | _, _, _, w, .nthDeriv n f x => .nthDeriv n (wk w f) (wk w x)
  | _, _, _, w, .integral01 f => .integral01 (wk w f)
  | _, _, _, w, .max01 f => .max01 (wk w f)
  | _, _, _, w, .min01 f => .min01 (wk w f)
  | _, _, _, w, .argmax01 f => .argmax01 (wk w f)
  | _, _, _, w, .argmin01 f => .argmin01 (wk w f)
  | _, _, _, w, .forall01 p => .forall01 (wk w p)
  | _, _, _, w, .exists01 p => .exists01 (wk w p)
  | _, _, _, w, .cutRoot f => .cutRoot (wk w f)
  | _, _, _, w, .firstRoot f => .firstRoot (wk w f)
  | _, _, _, w, .gaussianIntegral f => .gaussianIntegral (wk w f)
  | _, _, _, w, .gammaExpectation α f => .gammaExpectation (wk w α) (wk w f)
  | _, _, _, w, .poissonExpectation rate f => .poissonExpectation (wk w rate) (wk w f)

/-- Weaken a closed term `Term [] τ` into an arbitrary typing context `Γ`. -/
def wkClosed {Γ : List STy} {τ : STy} (t : Term [] τ) : Term Γ τ :=
  wk Wk.wkClosed t

private theorem member_wk_lift_ext {Γ Δ : List STy} {α : STy} {w₁ w₂ : Wk Γ Δ}
    (h : ∀ {σ : STy} (m : Member σ Γ), Member.wk w₁ m = Member.wk w₂ m)
    {σ : STy} (m : Member σ (α :: Γ)) :
    Member.wk (.lift w₁) m = Member.wk (.lift w₂) m := by
  cases m with
  | here => rfl
  | there m => exact congrArg Member.there (h m)

theorem wk_ext {Γ Δ : List STy} {τ : STy} {w₁ w₂ : Wk Γ Δ}
    (h : ∀ {σ : STy} (m : Member σ Γ), Member.wk w₁ m = Member.wk w₂ m)
    (t : Term Γ τ) : wk w₁ t = wk w₂ t := by
  induction t generalizing Δ with
  | var m => simp only [wk, h m]
  | lam _ ih => exact congrArg lam (ih (member_wk_lift_ext h))
  | app _ _ ihf iha => simp only [wk, ihf h, iha h]
  | letE _ _ ihe ihb => simp only [wk, ihe h, ihb (member_wk_lift_ext h)]
  | unitLit => rfl
  | pair _ _ iha ihb => simp only [wk, iha h, ihb h]
  | fst _ ih => simp only [wk, ih h]
  | snd _ ih => simp only [wk, ih h]
  | ratLit => rfl
  | pi => rfl
  | intLit => rfl
  | intToReal _ ih => simp only [wk, ih h]
  | intAdd _ _ iha ihb => simp only [wk, iha h, ihb h]
  | intSub _ _ iha ihb => simp only [wk, iha h, ihb h]
  | intMul _ _ iha ihb => simp only [wk, iha h, ihb h]
  | intLe _ _ iha ihb => simp only [wk, iha h, ihb h]
  | intEq _ _ iha ihb => simp only [wk, iha h, ihb h]
  | boolLit => rfl
  | ifBool _ _ _ ihc iht ihe => simp only [wk, ihc h, iht h, ihe h]
  | natRec _ _ _ ihz ihs => simp only [wk, ihz h, ihs h]
  | unaryOp _ _ ih => simp only [wk, ih h]
  | binaryOp _ _ _ iha ihb => simp only [wk, iha h, ihb h]
  | powNat _ _ ih => simp only [wk, ih h]
  | sboolLit => rfl
  | ltReal _ _ iha ihb => simp only [wk, iha h, ihb h]
  | gtReal _ _ iha ihb => simp only [wk, iha h, ihb h]
  | sNot _ ih => simp only [wk, ih h]
  | sAnd _ _ iha ihb => simp only [wk, iha h, ihb h]
  | sOr _ _ iha ihb => simp only [wk, iha h, ihb h]
  | deriv _ _ ihf ihx => simp only [wk, ihf h, ihx h]
  | nthDeriv _ _ _ ihf ihx => simp only [wk, ihf h, ihx h]
  | integral01 _ ih => simp only [wk, ih h]
  | max01 _ ih => simp only [wk, ih h]
  | min01 _ ih => simp only [wk, ih h]
  | argmax01 _ ih => simp only [wk, ih h]
  | argmin01 _ ih => simp only [wk, ih h]
  | forall01 _ ih => simp only [wk, ih h]
  | exists01 _ ih => simp only [wk, ih h]
  | cutRoot _ ih => simp only [wk, ih h]
  | firstRoot _ ih => simp only [wk, ih h]
  | gaussianIntegral _ ih => simp only [wk, ih h]
  | gammaExpectation _ _ iha ihf => simp only [wk, iha h, ihf h]
  | poissonExpectation _ _ ihl ihf => simp only [wk, ihl h, ihf h]

@[simp]
theorem wk_id {Γ : List STy} {τ : STy} (t : Term Γ τ) : wk .id t = t := by
  induction t with
  | var m => rfl
  | lam a ih =>
      have h : wk (.lift .id) a = wk .id a :=
        wk_ext (fun m => by cases m <;> rfl) a
      simp only [wk, h, ih]
  | app _ _ ihf iha => simp only [wk, ihf, iha]
  | letE _ b ihe ihb =>
      have h : wk (.lift .id) b = wk .id b :=
        wk_ext (fun m => by cases m <;> rfl) b
      simp only [wk, ihe, h, ihb]
  | unitLit => rfl
  | pair _ _ iha ihb => simp only [wk, iha, ihb]
  | fst _ ih => simp only [wk, ih]
  | snd _ ih => simp only [wk, ih]
  | ratLit => rfl
  | pi => rfl
  | intLit => rfl
  | intToReal _ ih => simp only [wk, ih]
  | intAdd _ _ iha ihb => simp only [wk, iha, ihb]
  | intSub _ _ iha ihb => simp only [wk, iha, ihb]
  | intMul _ _ iha ihb => simp only [wk, iha, ihb]
  | intLe _ _ iha ihb => simp only [wk, iha, ihb]
  | intEq _ _ iha ihb => simp only [wk, iha, ihb]
  | boolLit => rfl
  | ifBool _ _ _ ihc iht ihe => simp only [wk, ihc, iht, ihe]
  | natRec _ _ _ ihz ihs => simp only [wk, ihz, ihs]
  | unaryOp _ _ ih => simp only [wk, ih]
  | binaryOp _ _ _ iha ihb => simp only [wk, iha, ihb]
  | powNat _ _ ih => simp only [wk, ih]
  | sboolLit => rfl
  | ltReal _ _ iha ihb => simp only [wk, iha, ihb]
  | gtReal _ _ iha ihb => simp only [wk, iha, ihb]
  | sNot _ ih => simp only [wk, ih]
  | sAnd _ _ iha ihb => simp only [wk, iha, ihb]
  | sOr _ _ iha ihb => simp only [wk, iha, ihb]
  | deriv _ _ ihf ihx => simp only [wk, ihf, ihx]
  | nthDeriv _ _ _ ihf ihx => simp only [wk, ihf, ihx]
  | integral01 _ ih => simp only [wk, ih]
  | max01 _ ih => simp only [wk, ih]
  | min01 _ ih => simp only [wk, ih]
  | argmax01 _ ih => simp only [wk, ih]
  | argmin01 _ ih => simp only [wk, ih]
  | forall01 _ ih => simp only [wk, ih]
  | exists01 _ ih => simp only [wk, ih]
  | cutRoot _ ih => simp only [wk, ih]
  | firstRoot _ ih => simp only [wk, ih]
  | gaussianIntegral _ ih => simp only [wk, ih]
  | gammaExpectation _ _ iha ihf => simp only [wk, iha, ihf]
  | poissonExpectation _ _ ihl ihf => simp only [wk, ihl, ihf]

theorem wk_comp {Γ Δ Ξ : List STy} {τ : STy} (w₂ : Wk Δ Ξ) (w₁ : Wk Γ Δ) (t : Term Γ τ) :
    wk (Wk.comp w₂ w₁) t = wk w₂ (wk w₁ t) := by
  induction t generalizing Δ Ξ with
  | var m => simp only [wk, Member.wk_comp]
  | lam _ ih => exact congrArg lam (ih (.lift w₂) (.lift w₁))
  | app _ _ ihf iha => simp only [wk, ihf, iha]
  | letE _ _ ihe ihb =>
      rw [wk, wk, wk, ihe]
      exact congrArg (letE _) (ihb (.lift w₂) (.lift w₁))
  | unitLit => rfl
  | pair _ _ iha ihb => simp only [wk, iha, ihb]
  | fst _ ih => simp only [wk, ih]
  | snd _ ih => simp only [wk, ih]
  | ratLit => rfl
  | pi => rfl
  | intLit => rfl
  | intToReal _ ih => simp only [wk, ih]
  | intAdd _ _ iha ihb => simp only [wk, iha, ihb]
  | intSub _ _ iha ihb => simp only [wk, iha, ihb]
  | intMul _ _ iha ihb => simp only [wk, iha, ihb]
  | intLe _ _ iha ihb => simp only [wk, iha, ihb]
  | intEq _ _ iha ihb => simp only [wk, iha, ihb]
  | boolLit => rfl
  | ifBool _ _ _ ihc iht ihe => simp only [wk, ihc, iht, ihe]
  | natRec _ _ _ ihz ihs => simp only [wk, ihz, ihs]
  | unaryOp _ _ ih => simp only [wk, ih]
  | binaryOp _ _ _ iha ihb => simp only [wk, iha, ihb]
  | powNat _ _ ih => simp only [wk, ih]
  | sboolLit => rfl
  | ltReal _ _ iha ihb => simp only [wk, iha, ihb]
  | gtReal _ _ iha ihb => simp only [wk, iha, ihb]
  | sNot _ ih => simp only [wk, ih]
  | sAnd _ _ iha ihb => simp only [wk, iha, ihb]
  | sOr _ _ iha ihb => simp only [wk, iha, ihb]
  | deriv _ _ ihf ihx => simp only [wk, ihf, ihx]
  | nthDeriv _ _ _ ihf ihx => simp only [wk, ihf, ihx]
  | integral01 _ ih => simp only [wk, ih]
  | max01 _ ih => simp only [wk, ih]
  | min01 _ ih => simp only [wk, ih]
  | argmax01 _ ih => simp only [wk, ih]
  | argmin01 _ ih => simp only [wk, ih]
  | forall01 _ ih => simp only [wk, ih]
  | exists01 _ ih => simp only [wk, ih]
  | cutRoot _ ih => simp only [wk, ih]
  | firstRoot _ ih => simp only [wk, ih]
  | gaussianIntegral _ ih => simp only [wk, ih]
  | gammaExpectation _ _ iha ihf => simp only [wk, iha, ihf]
  | poissonExpectation _ _ ihl ihf => simp only [wk, ihl, ihf]

end Term

end Smooth.Lang
