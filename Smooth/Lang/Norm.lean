module

public import Smooth.Lang.Denote

@[expose] public section

/-!
# Closed Term β-ζ-ι Normalization (`Smooth.Lang.Norm`)

Capture-avoiding parallel substitution (`TermSubst`, `termSubst`) and computable
β-ζ-ι normalization (`betaNorm`, `betaNormSigma`) with denotational soundness (`denote_betaNorm`).
-/

namespace Smooth.Lang

/-! ### Closed Term β-ζ-ι Normalization (`Term.subst`, `betaNorm`) -/

/-- Context substitution mapping variables in `Γ` to terms in `Δ`. -/
abbrev TermSubst (Γ Δ : List STy) : Type := {τ : STy} → Member τ Γ → Term Δ τ

/-- Lift a substitution under a binder of type `α`. -/
def TermSubst.lift {Γ Δ : List STy} {α : STy} (σ : TermSubst Γ Δ) :
    TermSubst (α :: Γ) (α :: Δ)
  | _, .here => .var .here
  | _, .there m => (σ m).wk (.step .id)

/-- Single-variable substitution replacing variable `0` (`here`) with `a`. -/
def TermSubst.single {Γ : List STy} {α : STy} (a : Term Γ α) :
    TermSubst (α :: Γ) Γ
  | _, .here => a
  | _, .there m => .var m

/-- Capture-avoiding parallel substitution on `Term Γ τ`. -/
def termSubst {Γ Δ : List STy} (σ : TermSubst Γ Δ) : {τ : STy} → Term Γ τ → Term Δ τ
  | _, .var m => σ m
  | _, .lam body => .lam (termSubst σ.lift body)
  | _, .app f a => .app (termSubst σ f) (termSubst σ a)
  | _, .letE e body => .letE (termSubst σ e) (termSubst σ.lift body)
  | _, .unitLit => .unitLit
  | _, .pair a b => .pair (termSubst σ a) (termSubst σ b)
  | _, .fst p => .fst (termSubst σ p)
  | _, .snd p => .snd (termSubst σ p)
  | _, .ratLit q => .ratLit q
  | _, .pi => .pi
  | _, .intLit n => .intLit n
  | _, .intToReal e => .intToReal (termSubst σ e)
  | _, .intAdd a b => .intAdd (termSubst σ a) (termSubst σ b)
  | _, .intSub a b => .intSub (termSubst σ a) (termSubst σ b)
  | _, .intMul a b => .intMul (termSubst σ a) (termSubst σ b)
  | _, .intLe a b => .intLe (termSubst σ a) (termSubst σ b)
  | _, .intEq a b => .intEq (termSubst σ a) (termSubst σ b)
  | _, .boolLit b => .boolLit b
  | _, .ifBool c t e => .ifBool (termSubst σ c) (termSubst σ t) (termSubst σ e)
  | _, .natRec n z step => .natRec n (termSubst σ z) (termSubst σ step)
  | _, .unaryOp op e => .unaryOp op (termSubst σ e)
  | _, .binaryOp op a b => .binaryOp op (termSubst σ a) (termSubst σ b)
  | _, .powNat n e => .powNat n (termSubst σ e)
  | _, .sboolLit b => .sboolLit b
  | _, .ltReal a b => .ltReal (termSubst σ a) (termSubst σ b)
  | _, .gtReal a b => .gtReal (termSubst σ a) (termSubst σ b)
  | _, .sNot x => .sNot (termSubst σ x)
  | _, .sAnd a b => .sAnd (termSubst σ a) (termSubst σ b)
  | _, .sOr a b => .sOr (termSubst σ a) (termSubst σ b)
  | _, .deriv f x => .deriv (termSubst σ f) (termSubst σ x)
  | _, .nthDeriv n f x => .nthDeriv n (termSubst σ f) (termSubst σ x)
  | _, .integral01 f => .integral01 (termSubst σ f)
  | _, .max01 f => .max01 (termSubst σ f)
  | _, .min01 f => .min01 (termSubst σ f)
  | _, .argmax01 f => .argmax01 (termSubst σ f)
  | _, .argmin01 f => .argmin01 (termSubst σ f)
  | _, .forall01 p => .forall01 (termSubst σ p)
  | _, .exists01 p => .exists01 (termSubst σ p)
  | _, .cutRoot f => .cutRoot (termSubst σ f)
  | _, .firstRoot f => .firstRoot (termSubst σ f)
  | _, .gaussianIntegral f => .gaussianIntegral (termSubst σ f)
  | _, .gammaExpectation α f => .gammaExpectation (termSubst σ α) (termSubst σ f)
  | _, .poissonExpectation rate f => .poissonExpectation (termSubst σ rate) (termSubst σ f)

/-- Environment induced by evaluating a `TermSubst Γ Δ` under `env : DenoteEnv Δ`. -/
noncomputable def denoteEnvOfSubst : {Γ Δ : List STy} → TermSubst Γ Δ → DenoteEnv Δ → DenoteEnv Γ
  | [], _, _, _ => .nil
  | _ :: _, _, σ, env =>
      .cons ((σ .here).denote env) (denoteEnvOfSubst (fun m => σ (.there m)) env)

theorem lookup_denoteEnvOfSubst {Γ Δ : List STy} (σ : TermSubst Γ Δ) (env : DenoteEnv Δ)
    {τ : STy} (m : Member τ Γ) :
    (denoteEnvOfSubst σ env).lookup m = (σ m).denote env := by
  induction Γ with
  | nil => exact nomatch m
  | cons α Γ' ih =>
      cases m with
      | here => rfl
      | there m' => exact ih (fun k => σ (.there k)) m'

theorem denote_congr_env {Γ : List STy} {τ : STy} (t : Term Γ τ) {env₁ env₂ : DenoteEnv Γ}
    (h : ∀ {σ : STy} (m : Member σ Γ), env₁.lookup m = env₂.lookup m) :
    t.denote env₁ = t.denote env₂ := by
  induction t with
  | var m => exact h m
  | lam _ ih =>
      funext x
      refine ih (fun m => ?_)
      cases m with
      | here => rfl
      | there m' => exact h m'
  | app _ _ ihf iha => simp only [Term.denote, ihf h, iha h]
  | letE _ _ ihe ihb =>
      simp only [Term.denote, ihe h]
      refine ihb (fun m => ?_)
      cases m with
      | here => rfl
      | there m' => exact h m'
  | unitLit => rfl
  | pair _ _ iha ihb => simp only [Term.denote, iha h, ihb h]
  | fst _ ih => simp only [Term.denote, ih h]
  | snd _ ih => simp only [Term.denote, ih h]
  | ratLit => rfl
  | pi => rfl
  | intLit => rfl
  | intToReal _ ih => simp only [Term.denote, ih h]
  | intAdd _ _ iha ihb => simp only [Term.denote, iha h, ihb h]
  | intSub _ _ iha ihb => simp only [Term.denote, iha h, ihb h]
  | intMul _ _ iha ihb => simp only [Term.denote, iha h, ihb h]
  | intLe _ _ iha ihb => simp only [Term.denote, iha h, ihb h]
  | intEq _ _ iha ihb => simp only [Term.denote, iha h, ihb h]
  | boolLit => rfl
  | ifBool _ _ _ ihc iht ihe => simp only [Term.denote, ihc h, iht h, ihe h]
  | natRec _ _ _ ihz ihs => simp only [Term.denote, ihz h, ihs h]
  | unaryOp _ _ ih => simp only [Term.denote, ih h]
  | binaryOp _ _ _ iha ihb => simp only [Term.denote, iha h, ihb h]
  | powNat _ _ ih => simp only [Term.denote, ih h]
  | sboolLit => rfl
  | ltReal _ _ iha ihb => simp only [Term.denote, iha h, ihb h]
  | gtReal _ _ iha ihb => simp only [Term.denote, iha h, ihb h]
  | sNot _ ih => simp only [Term.denote, ih h]
  | sAnd _ _ iha ihb => simp only [Term.denote, iha h, ihb h]
  | sOr _ _ iha ihb => simp only [Term.denote, iha h, ihb h]
  | deriv _ _ ihf ihx => simp only [Term.denote, ihf h, ihx h]
  | nthDeriv _ _ _ ihf ihx => simp only [Term.denote, ihf h, ihx h]
  | integral01 _ ih => simp only [Term.denote, ih h]
  | max01 _ ih => simp only [Term.denote, ih h]
  | min01 _ ih => simp only [Term.denote, ih h]
  | argmax01 _ ih => simp only [Term.denote, ih h]
  | argmin01 _ ih => simp only [Term.denote, ih h]
  | forall01 _ ih => simp only [Term.denote, ih h]
  | exists01 _ ih => simp only [Term.denote, ih h]
  | cutRoot _ ih => simp only [Term.denote, ih h]
  | firstRoot _ ih => simp only [Term.denote, ih h]
  | gaussianIntegral _ ih => simp only [Term.denote, ih h]
  | gammaExpectation _ _ iha ihf => simp only [Term.denote, iha h, ihf h]
  | poissonExpectation _ _ ihl ihf => simp only [Term.denote, ihl h, ihf h]

theorem denote_subst {Γ Δ : List STy} {τ : STy} (σ : TermSubst Γ Δ)
    (t : Term Γ τ) (env : DenoteEnv Δ) :
    (termSubst σ t).denote env = t.denote (denoteEnvOfSubst σ env) := by
  induction t generalizing Δ with
  | var m => exact (lookup_denoteEnvOfSubst σ env m).symm
  | lam body ih =>
      dsimp only [termSubst, Term.denote]
      funext x
      rw [ih σ.lift (.cons x env)]
      refine denote_congr_env body (fun m => ?_)
      cases m with
      | here =>
          rw [lookup_denoteEnvOfSubst]
          rfl
      | there m' =>
          rw [lookup_denoteEnvOfSubst]
          simp only [TermSubst.lift, denote_wk, DenoteEnv.wk, DenoteEnv.lookup,
            lookup_denoteEnvOfSubst]
  | app _ _ ihf iha => simp only [termSubst, Term.denote, ihf σ env, iha σ env]
  | letE _ body ihe ihb =>
      simp only [termSubst, Term.denote, ihe σ env]
      rw [ihb σ.lift (.cons _ env)]
      refine denote_congr_env body (fun m => ?_)
      cases m with
      | here =>
          rw [lookup_denoteEnvOfSubst]
          rfl
      | there m' =>
          rw [lookup_denoteEnvOfSubst]
          simp only [TermSubst.lift, denote_wk, DenoteEnv.wk, DenoteEnv.lookup,
            lookup_denoteEnvOfSubst]
  | unitLit => rfl
  | pair _ _ iha ihb => simp only [termSubst, Term.denote, iha σ env, ihb σ env]
  | fst _ ih => simp only [termSubst, Term.denote, ih σ env]
  | snd _ ih => simp only [termSubst, Term.denote, ih σ env]
  | ratLit => rfl
  | pi => rfl
  | intLit => rfl
  | intToReal _ ih => simp only [termSubst, Term.denote, ih σ env]
  | intAdd _ _ iha ihb => simp only [termSubst, Term.denote, iha σ env, ihb σ env]
  | intSub _ _ iha ihb => simp only [termSubst, Term.denote, iha σ env, ihb σ env]
  | intMul _ _ iha ihb => simp only [termSubst, Term.denote, iha σ env, ihb σ env]
  | intLe _ _ iha ihb => simp only [termSubst, Term.denote, iha σ env, ihb σ env]
  | intEq _ _ iha ihb => simp only [termSubst, Term.denote, iha σ env, ihb σ env]
  | boolLit => rfl
  | ifBool _ _ _ ihc iht ihe => simp only [termSubst, Term.denote, ihc σ env, iht σ env, ihe σ env]
  | natRec _ _ _ ihz ihs => simp only [termSubst, Term.denote, ihz σ env, ihs σ env]
  | unaryOp _ _ ih => simp only [termSubst, Term.denote, ih σ env]
  | binaryOp _ _ _ iha ihb => simp only [termSubst, Term.denote, iha σ env, ihb σ env]
  | powNat _ _ ih => simp only [termSubst, Term.denote, ih σ env]
  | sboolLit => rfl
  | ltReal _ _ iha ihb => simp only [termSubst, Term.denote, iha σ env, ihb σ env]
  | gtReal _ _ iha ihb => simp only [termSubst, Term.denote, iha σ env, ihb σ env]
  | sNot _ ih => simp only [termSubst, Term.denote, ih σ env]
  | sAnd _ _ iha ihb => simp only [termSubst, Term.denote, iha σ env, ihb σ env]
  | sOr _ _ iha ihb => simp only [termSubst, Term.denote, iha σ env, ihb σ env]
  | deriv _ _ ihf ihx => simp only [termSubst, Term.denote, ihf σ env, ihx σ env]
  | nthDeriv _ _ _ ihf ihx => simp only [termSubst, Term.denote, ihf σ env, ihx σ env]
  | integral01 _ ih => simp only [termSubst, Term.denote, ih σ env]
  | max01 _ ih => simp only [termSubst, Term.denote, ih σ env]
  | min01 _ ih => simp only [termSubst, Term.denote, ih σ env]
  | argmax01 _ ih => simp only [termSubst, Term.denote, ih σ env]
  | argmin01 _ ih => simp only [termSubst, Term.denote, ih σ env]
  | forall01 _ ih => simp only [termSubst, Term.denote, ih σ env]
  | exists01 _ ih => simp only [termSubst, Term.denote, ih σ env]
  | cutRoot _ ih => simp only [termSubst, Term.denote, ih σ env]
  | firstRoot _ ih => simp only [termSubst, Term.denote, ih σ env]
  | gaussianIntegral _ ih => simp only [termSubst, Term.denote, ih σ env]
  | gammaExpectation _ _ iha ihf => simp only [termSubst, Term.denote, iha σ env, ihf σ env]
  | poissonExpectation _ _ ihl ihf => simp only [termSubst, Term.denote, ihl σ env, ihf σ env]

theorem denote_subst_single {Γ : List STy} {α β : STy} (a : Term Γ α) (body : Term (α :: Γ) β)
    (env : DenoteEnv Γ) :
    (termSubst (TermSubst.single a) body).denote env = body.denote (.cons (a.denote env) env) := by
  rw [denote_subst]
  refine denote_congr_env body (fun m => ?_)
  cases m with
  | here => rw [lookup_denoteEnvOfSubst]; rfl
  | there m' => rw [lookup_denoteEnvOfSubst]; rfl

/-- Decide whether `let e` should be inlined (non-scalar closures/pairs or cheap leaves). -/
def shouldInlineLet : {Γ : List STy} → {τ : STy} → Term Γ τ → Bool
  | _, .real, .var _ => true
  | _, .real, .ratLit _ => true
  | _, .real, .pi => true
  | _, .real, _ => false
  | _, .sbool, .var _ => true
  | _, .sbool, .sboolLit _ => true
  | _, .sbool, _ => false
  | _, _, _ => true

/-- Beta-reduce an application if the function reduces to `.lam`. -/
def betaAppStep {Γ : List STy} {α β : STy} (f' : Term Γ (.fn α β)) (a' : Term Γ α) : Term Γ β :=
  match f' with
  | .lam body => termSubst (TermSubst.single a') body
  | _ => .app f' a'

/-- Beta-reduce `.fst` if the pair reduces to `.pair`. -/
def betaFstStep {Γ : List STy} {α β : STy} (p' : Term Γ (.prod α β)) : Term Γ α :=
  match p' with
  | .pair a _ => a
  | _ => .fst p'

/-- Beta-reduce `.snd` if the pair reduces to `.pair`. -/
def betaSndStep {Γ : List STy} {α β : STy} (p' : Term Γ (.prod α β)) : Term Γ β :=
  match p' with
  | .pair _ b => b
  | _ => .snd p'

/-- Iota-reduce `.ifBool` on literal booleans. -/
def betaIfBoolStep {Γ : List STy} {τ : STy} (c' : Term Γ .bool) (t' e' : Term Γ τ) : Term Γ τ :=
  match c' with
  | .boolLit true => t'
  | .boolLit false => e'
  | _ => .ifBool c' t' e'

/-- Single structural β-ζ-ι reduction pass over `Term Γ τ`. -/
def betaNormStep : {Γ : List STy} → {τ : STy} → Term Γ τ → Term Γ τ
  | _, _, .var m => .var m
  | _, _, .lam body => .lam (betaNormStep body)
  | _, _, .app f a => betaAppStep (betaNormStep f) (betaNormStep a)
  | _, _, .letE e body =>
      let e' := betaNormStep e
      let body' := betaNormStep body
      if shouldInlineLet e' then termSubst (TermSubst.single e') body'
      else .letE e' body'
  | _, _, .unitLit => .unitLit
  | _, _, .pair a b => .pair (betaNormStep a) (betaNormStep b)
  | _, _, .fst p => betaFstStep (betaNormStep p)
  | _, _, .snd p => betaSndStep (betaNormStep p)
  | _, _, .ratLit q => .ratLit q
  | _, _, .pi => .pi
  | _, _, .intLit n => .intLit n
  | _, _, .intToReal e => .intToReal (betaNormStep e)
  | _, _, .intAdd a b => .intAdd (betaNormStep a) (betaNormStep b)
  | _, _, .intSub a b => .intSub (betaNormStep a) (betaNormStep b)
  | _, _, .intMul a b => .intMul (betaNormStep a) (betaNormStep b)
  | _, _, .intLe a b => .intLe (betaNormStep a) (betaNormStep b)
  | _, _, .intEq a b => .intEq (betaNormStep a) (betaNormStep b)
  | _, _, .boolLit b => .boolLit b
  | _, _, .ifBool c t e => betaIfBoolStep (betaNormStep c) (betaNormStep t) (betaNormStep e)
  | _, _, .natRec n z step => .natRec n (betaNormStep z) (betaNormStep step)
  | _, _, .unaryOp op e => .unaryOp op (betaNormStep e)
  | _, _, .binaryOp op a b => .binaryOp op (betaNormStep a) (betaNormStep b)
  | _, _, .powNat n e => .powNat n (betaNormStep e)
  | _, _, .sboolLit b => .sboolLit b
  | _, _, .ltReal a b => .ltReal (betaNormStep a) (betaNormStep b)
  | _, _, .gtReal a b => .gtReal (betaNormStep a) (betaNormStep b)
  | _, _, .sNot x => .sNot (betaNormStep x)
  | _, _, .sAnd a b => .sAnd (betaNormStep a) (betaNormStep b)
  | _, _, .sOr a b => .sOr (betaNormStep a) (betaNormStep b)
  | _, _, .deriv f x => .deriv (betaNormStep f) (betaNormStep x)
  | _, _, .nthDeriv n f x => .nthDeriv n (betaNormStep f) (betaNormStep x)
  | _, _, .integral01 f => .integral01 (betaNormStep f)
  | _, _, .max01 f => .max01 (betaNormStep f)
  | _, _, .min01 f => .min01 (betaNormStep f)
  | _, _, .argmax01 f => .argmax01 (betaNormStep f)
  | _, _, .argmin01 f => .argmin01 (betaNormStep f)
  | _, _, .forall01 p => .forall01 (betaNormStep p)
  | _, _, .exists01 p => .exists01 (betaNormStep p)
  | _, _, .cutRoot f => .cutRoot (betaNormStep f)
  | _, _, .firstRoot f => .firstRoot (betaNormStep f)
  | _, _, .gaussianIntegral f => .gaussianIntegral (betaNormStep f)
  | _, _, .gammaExpectation α f => .gammaExpectation (betaNormStep α) (betaNormStep f)
  | _, _, .poissonExpectation rate f => .poissonExpectation (betaNormStep rate) (betaNormStep f)

/-- Iterated `betaNormStep` normalization with fuel `n`. -/
def betaNorm {Γ : List STy} {τ : STy} (n : Nat) (t : Term Γ τ) : Term Γ τ :=
  Nat.rec t (fun _ acc => betaNormStep acc) n

private theorem denote_betaAppStep {Γ : List STy} {α β : STy}
    (f' : Term Γ (.fn α β)) (a' : Term Γ α) (env : DenoteEnv Γ) :
    (betaAppStep f' a').denote env = (f'.denote env) (a'.denote env) := by
  cases f' <;> first | exact denote_subst_single _ _ _ | rfl

private theorem denote_betaFstStep {Γ : List STy} {α β : STy}
    (p' : Term Γ (.prod α β)) (env : DenoteEnv Γ) :
    (betaFstStep p').denote env = (p'.denote env).1 := by
  cases p' <;> rfl

private theorem denote_betaSndStep {Γ : List STy} {α β : STy}
    (p' : Term Γ (.prod α β)) (env : DenoteEnv Γ) :
    (betaSndStep p').denote env = (p'.denote env).2 := by
  cases p' <;> rfl

private theorem denote_betaIfBoolStep {Γ : List STy} {τ : STy}
    (c' : Term Γ .bool) (t' e' : Term Γ τ) (env : DenoteEnv Γ) :
    (betaIfBoolStep c' t' e').denote env = if c'.denote env then t'.denote env else e'.denote env := by
  cases c' with
  | boolLit b => cases b <;> rfl
  | _ => rfl

theorem denote_betaNormStep {Γ : List STy} {τ : STy} (t : Term Γ τ) (env : DenoteEnv Γ) :
    (betaNormStep t).denote env = t.denote env := by
  induction t with
  | var => rfl
  | lam _ ih => funext x; exact ih (.cons x env)
  | app f a ihf iha =>
      simp only [betaNormStep, denote_betaAppStep, ihf env, iha env]
      rfl
  | letE e body ihe ihb =>
      dsimp only [betaNormStep]
      split
      · rw [denote_subst_single, ihb (.cons _ env), ihe env]; rfl
      · simp only [Term.denote, ihe env, ihb (.cons _ env)]
  | unitLit => rfl
  | pair _ _ iha ihb => simp only [betaNormStep, Term.denote, iha env, ihb env]
  | fst p ih =>
      simp only [betaNormStep, denote_betaFstStep, ih env]
      rfl
  | snd p ih =>
      simp only [betaNormStep, denote_betaSndStep, ih env]
      rfl
  | ratLit => rfl
  | pi => rfl
  | intLit => rfl
  | intToReal _ ih => simp only [betaNormStep, Term.denote, ih env]
  | intAdd _ _ iha ihb => simp only [betaNormStep, Term.denote, iha env, ihb env]
  | intSub _ _ iha ihb => simp only [betaNormStep, Term.denote, iha env, ihb env]
  | intMul _ _ iha ihb => simp only [betaNormStep, Term.denote, iha env, ihb env]
  | intLe _ _ iha ihb => simp only [betaNormStep, Term.denote, iha env, ihb env]
  | intEq _ _ iha ihb => simp only [betaNormStep, Term.denote, iha env, ihb env]
  | boolLit => rfl
  | ifBool c t e ihc iht ihe =>
      simp only [betaNormStep, denote_betaIfBoolStep, ihc env, iht env, ihe env]
      rfl
  | natRec _ _ _ ihz ihs => simp only [betaNormStep, Term.denote, ihz env, ihs env]
  | unaryOp _ _ ih => simp only [betaNormStep, Term.denote, ih env]
  | binaryOp _ _ _ iha ihb => simp only [betaNormStep, Term.denote, iha env, ihb env]
  | powNat _ _ ih => simp only [betaNormStep, Term.denote, ih env]
  | sboolLit => rfl
  | ltReal _ _ iha ihb => simp only [betaNormStep, Term.denote, iha env, ihb env]
  | gtReal _ _ iha ihb => simp only [betaNormStep, Term.denote, iha env, ihb env]
  | sNot _ ih => simp only [betaNormStep, Term.denote, ih env]
  | sAnd _ _ iha ihb => simp only [betaNormStep, Term.denote, iha env, ihb env]
  | sOr _ _ iha ihb => simp only [betaNormStep, Term.denote, iha env, ihb env]
  | deriv _ _ ihf ihx => simp only [betaNormStep, Term.denote, ihf env, ihx env]
  | nthDeriv _ _ _ ihf ihx => simp only [betaNormStep, Term.denote, ihf env, ihx env]
  | integral01 _ ih => simp only [betaNormStep, Term.denote, ih env]
  | max01 _ ih => simp only [betaNormStep, Term.denote, ih env]
  | min01 _ ih => simp only [betaNormStep, Term.denote, ih env]
  | argmax01 _ ih => simp only [betaNormStep, Term.denote, ih env]
  | argmin01 _ ih => simp only [betaNormStep, Term.denote, ih env]
  | forall01 _ ih => simp only [betaNormStep, Term.denote, ih env]
  | exists01 _ ih => simp only [betaNormStep, Term.denote, ih env]
  | cutRoot _ ih => simp only [betaNormStep, Term.denote, ih env]
  | firstRoot _ ih => simp only [betaNormStep, Term.denote, ih env]
  | gaussianIntegral _ ih => simp only [betaNormStep, Term.denote, ih env]
  | gammaExpectation _ _ iha ihf => simp only [betaNormStep, Term.denote, iha env, ihf env]
  | poissonExpectation _ _ ihl ihf => simp only [betaNormStep, Term.denote, ihl env, ihf env]

theorem denote_betaNorm {Γ : List STy} {τ : STy} (n : Nat) (t : Term Γ τ) (env : DenoteEnv Γ) :
    (betaNorm n t).denote env = t.denote env := by
  induction n with
  | zero => rfl
  | succ _ ih => exact (denote_betaNormStep _ env).trans ih

/-- Sigma-wrapped closed normalization helper for uniform `MetaM` `evalExpr`. -/
def betaNormSigma {τ : STy} (n : Nat) (t : Term [] τ) : Sigma (Term []) :=
  ⟨τ, betaNorm n t⟩


end Smooth.Lang
