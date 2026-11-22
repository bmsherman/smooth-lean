module

public import Smooth.Lang.Syntax
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Classical Mathlib Denotational Semantics (`Smooth.Lang.Denote`)

Provides the classical real-analytic denotation of `Smooth.Lang.STy` and `Smooth.Lang.Term`:
- `STy.denote` maps `.real` and `.sbool` to `ℝ` (smooth booleans carry positive values for
  true and negative values for false), `.int` to `Int`, `.bool` to `Bool`, `.unit` to `Unit`,
  and `.prod`/`.fn` to `×`/`→`.
- `Term.denote` interprets differentiation via Mathlib's `deriv` / `iteratedDeriv`, compact
  integration/optimization/quantification/roots on `[0, 1]` via `intervalIntegral`, `sSup`/`sInf`,
  and unbounded distributions via `ProbabilityTheory.gaussianReal 0 1`, `Real.Gamma`, and `tsum`.
- Proves weakening invariance (`denote_wk`, `denote_wkClosed`) and semantic bridge lemmas
  (`denote_forall01_pos_iff`, `denote_exists01_pos_iff`, `denote_max01_isGreatest`,
  `denote_argmax01_isMaxOn`, `denote_firstRoot_spec`, etc.).
-/

namespace Smooth.Lang

/-- Classical semantic domain for surface language types. -/
abbrev STy.denote : STy → Type
  | .unit => Unit
  | .real => ℝ
  | .sbool => ℝ
  | .int => Int
  | .bool => Bool
  | .prod α β => α.denote × β.denote
  | .fn α β => α.denote → β.denote

/-- Semantic environment assigning values to every bound variable in `Γ`. -/
inductive DenoteEnv : List STy → Type where
  | nil  : DenoteEnv []
  | cons : {τ : STy} → {Γ : List STy} → τ.denote → DenoteEnv Γ → DenoteEnv (τ :: Γ)

namespace DenoteEnv

/-- Look up the value of a variable `Member τ Γ` in `DenoteEnv Γ`. -/
def lookup : {τ : STy} → {Γ : List STy} → Member τ Γ → DenoteEnv Γ → τ.denote
  | _, _, .here, .cons v _ => v
  | _, _, .there m, .cons _ env => lookup m env

/-- Restrict an environment along a context weakening `Wk Γ Δ`. -/
def wk : {Γ Δ : List STy} → Wk Γ Δ → DenoteEnv Δ → DenoteEnv Γ
  | _, _, .id, env => env
  | _, _, .step w, .cons _ env => wk w env
  | _, _, .lift w, .cons v env => .cons v (wk w env)

@[simp]
theorem lookup_wk {τ : STy} :
    {Γ Δ : List STy} → (w : Wk Γ Δ) → (m : Member τ Γ) → (env : DenoteEnv Δ) →
    lookup (Member.wk w m) env = lookup m (wk w env)
  | _, _, .id, _, _ => rfl
  | _, _, .step w, m, .cons _ env => by simp [Member.wk, lookup, wk, lookup_wk w m env]
  | _, _, .lift _, .here, .cons _ _ => rfl
  | _, _, .lift w, .there m, .cons _ env => by simp [Member.wk, lookup, wk, lookup_wk w m env]

@[simp]
theorem wk_wkClosed : {Γ : List STy} → (env : DenoteEnv Γ) → wk Wk.wkClosed env = .nil
  | [], .nil => rfl
  | _ :: _, .cons _ env => by simp [Wk.wkClosed, wk, wk_wkClosed env]

end DenoteEnv

/-- Classical real-valued denotation of unary primitive operators. -/
noncomputable def UnaryOp.denote : UnaryOp → ℝ → ℝ
  | .neg => fun x => -x
  | .recip => fun x => x⁻¹
  | .exp => Real.exp
  | .log => Real.log
  | .sqrt => Real.sqrt
  | .sin => Real.sin
  | .cos => Real.cos
  | .tan => Real.tan
  | .atan => Real.arctan
  | .asin => Real.arcsin
  | .acos => Real.arccos
  | .sinh => Real.sinh
  | .cosh => Real.cosh
  | .tanh => Real.tanh
  | .asinh => Real.arsinh
  | .acosh => Real.arcosh
  | .atanh => Real.artanh
  | .abs => fun x => |x|
  | .relu => fun x => max 0 x
  | .erf => fun x => (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)
  | .gamma => Real.Gamma
  | .logGamma => Real.log ∘ Real.Gamma

/-- Classical real-valued denotation of binary primitive operators. -/
noncomputable def BinaryOp.denote : BinaryOp → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .max => Max.max
  | .min => Min.min
  | .positivePow => Real.rpow

/-- Classical Mathlib denotation of a `Term Γ τ` under environment `DenoteEnv Γ`. -/
noncomputable def Term.denote : {Γ : List STy} → {τ : STy} → Term Γ τ → DenoteEnv Γ → τ.denote
  | _, _, .var m => fun env => env.lookup m
  | _, _, .lam body => fun env x => denote body (.cons x env)
  | _, _, .app f a => fun env => (denote f env) (denote a env)
  | _, _, .letE e body => fun env => denote body (.cons (denote e env) env)
  | _, _, .unitLit => fun _ => ()
  | _, _, .pair a b => fun env => (denote a env, denote b env)
  | _, _, .fst p => fun env => (denote p env).1
  | _, _, .snd p => fun env => (denote p env).2
  | _, _, .ratLit q => fun _ => (q : ℝ)
  | _, _, .pi => fun _ => Real.pi
  | _, _, .intLit n => fun _ => n
  | _, _, .intToReal e => fun env => ((denote e env : Int) : ℝ)
  | _, _, .intAdd a b => fun env => denote a env + denote b env
  | _, _, .intSub a b => fun env => denote a env - denote b env
  | _, _, .intMul a b => fun env => denote a env * denote b env
  | _, _, .intLe a b => fun env => decide (denote a env ≤ denote b env)
  | _, _, .intEq a b => fun env => decide (denote a env = denote b env)
  | _, _, .boolLit b => fun _ => b
  | _, _, .ifBool c t e => fun env => if denote c env then denote t env else denote e env
  | _, _, .natRec n z step => fun env =>
      Nat.rec (denote z env) (fun k acc => (denote step env) (k : Int) acc) n
  | _, _, .unaryOp op e => fun env => op.denote (denote e env)
  | _, _, .binaryOp op a b => fun env => op.denote (denote a env) (denote b env)
  | _, _, .powNat n e => fun env => (denote e env) ^ n
  | _, _, .sboolLit b => fun _ => if b then 1 else -1
  | _, _, .ltReal a b => fun env => denote b env - denote a env
  | _, _, .gtReal a b => fun env => denote a env - denote b env
  | _, _, .sNot x => fun env => -(denote x env)
  | _, _, .sAnd a b => fun env => min (denote a env) (denote b env)
  | _, _, .sOr a b => fun env => max (denote a env) (denote b env)
  | _, _, .deriv f x => fun env => _root_.deriv (denote f env) (denote x env)
  | _, _, .nthDeriv n f x => fun env => _root_.iteratedDeriv n (denote f env) (denote x env)
  | _, _, .integral01 f => fun env => ∫ x in (0 : ℝ)..1, (denote f env) x
  | _, _, .max01 f => fun env => sSup ((denote f env) '' Set.Icc (0 : ℝ) 1)
  | _, _, .min01 f => fun env => sInf ((denote f env) '' Set.Icc (0 : ℝ) 1)
  | _, _, .argmax01 f => fun env =>
      sInf { x ∈ Set.Icc (0 : ℝ) 1 | ∀ y ∈ Set.Icc (0 : ℝ) 1, (denote f env) y ≤ (denote f env) x }
  | _, _, .argmin01 f => fun env =>
      sInf { x ∈ Set.Icc (0 : ℝ) 1 | ∀ y ∈ Set.Icc (0 : ℝ) 1, (denote f env) x ≤ (denote f env) y }
  | _, _, .forall01 p => fun env => sInf ((denote p env) '' Set.Icc (0 : ℝ) 1)
  | _, _, .exists01 p => fun env => sSup ((denote p env) '' Set.Icc (0 : ℝ) 1)
  | _, _, .cutRoot f => fun env => sInf { x ∈ Set.Icc (0 : ℝ) 1 | (denote f env) x ≤ 0 }
  | _, _, .firstRoot f => fun env => sInf { x ∈ Set.Icc (0 : ℝ) 1 | (denote f env) x ≤ 0 }
  | _, _, .gaussianIntegral f => fun env =>
      ∫ x, (denote f env) x ∂(ProbabilityTheory.gaussianReal 0 1)
  | _, _, .gammaExpectation α f => fun env =>
      (Real.Gamma (denote α env))⁻¹ *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (denote α env - 1) * Real.exp (-x) * (denote f env) x
  | _, _, .poissonExpectation rate f => fun env =>
      ∑' k : ℕ, Real.exp (-(denote rate env)) * (denote rate env) ^ k / (k.factorial : ℝ) *
        (denote f env) (k : ℝ)

/-! ### Weakening Invariance -/

theorem denote_wk {Γ Δ : List STy} {τ : STy} (w : Wk Γ Δ) (t : Term Γ τ) (env : DenoteEnv Δ) :
    (t.wk w).denote env = t.denote (env.wk w) := by
  induction t generalizing Δ with
  | var m => simp only [Term.wk, Term.denote, DenoteEnv.lookup_wk]
  | lam _ ih =>
      funext x
      exact ih (.lift w) (.cons x env)
  | app _ _ ihf iha => simp only [Term.wk, Term.denote, ihf w env, iha w env]
  | letE _ _ ihe ihb =>
      simp only [Term.wk, Term.denote]
      rw [ihe w env]
      exact ihb (.lift w) (.cons _ env)
  | unitLit => rfl
  | pair _ _ iha ihb => simp only [Term.wk, Term.denote, iha w env, ihb w env]
  | fst _ ih => simp only [Term.wk, Term.denote, ih w env]
  | snd _ ih => simp only [Term.wk, Term.denote, ih w env]
  | ratLit => rfl
  | pi => rfl
  | intLit => rfl
  | intToReal _ ih => simp only [Term.wk, Term.denote, ih w env]
  | intAdd _ _ iha ihb => simp only [Term.wk, Term.denote, iha w env, ihb w env]
  | intSub _ _ iha ihb => simp only [Term.wk, Term.denote, iha w env, ihb w env]
  | intMul _ _ iha ihb => simp only [Term.wk, Term.denote, iha w env, ihb w env]
  | intLe _ _ iha ihb => simp only [Term.wk, Term.denote, iha w env, ihb w env]
  | intEq _ _ iha ihb => simp only [Term.wk, Term.denote, iha w env, ihb w env]
  | boolLit => rfl
  | ifBool _ _ _ ihc iht ihe => simp only [Term.wk, Term.denote, ihc w env, iht w env, ihe w env]
  | natRec n _ _ ihz ihs => simp only [Term.wk, Term.denote, ihz w env, ihs w env]
  | unaryOp _ _ ih => simp only [Term.wk, Term.denote, ih w env]
  | binaryOp _ _ _ iha ihb => simp only [Term.wk, Term.denote, iha w env, ihb w env]
  | powNat _ _ ih => simp only [Term.wk, Term.denote, ih w env]
  | sboolLit => rfl
  | ltReal _ _ iha ihb => simp only [Term.wk, Term.denote, iha w env, ihb w env]
  | gtReal _ _ iha ihb => simp only [Term.wk, Term.denote, iha w env, ihb w env]
  | sNot _ ih => simp only [Term.wk, Term.denote, ih w env]
  | sAnd _ _ iha ihb => simp only [Term.wk, Term.denote, iha w env, ihb w env]
  | sOr _ _ iha ihb => simp only [Term.wk, Term.denote, iha w env, ihb w env]
  | deriv _ _ ihf ihx => simp only [Term.wk, Term.denote, ihf w env, ihx w env]
  | nthDeriv _ _ _ ihf ihx => simp only [Term.wk, Term.denote, ihf w env, ihx w env]
  | integral01 _ ih => simp only [Term.wk, Term.denote, ih w env]
  | max01 _ ih => simp only [Term.wk, Term.denote, ih w env]
  | min01 _ ih => simp only [Term.wk, Term.denote, ih w env]
  | argmax01 _ ih => simp only [Term.wk, Term.denote, ih w env]
  | argmin01 _ ih => simp only [Term.wk, Term.denote, ih w env]
  | forall01 _ ih => simp only [Term.wk, Term.denote, ih w env]
  | exists01 _ ih => simp only [Term.wk, Term.denote, ih w env]
  | cutRoot _ ih => simp only [Term.wk, Term.denote, ih w env]
  | firstRoot _ ih => simp only [Term.wk, Term.denote, ih w env]
  | gaussianIntegral _ ih => simp only [Term.wk, Term.denote, ih w env]
  | gammaExpectation _ _ iha ihf => simp only [Term.wk, Term.denote, iha w env, ihf w env]
  | poissonExpectation _ _ ihl ihf => simp only [Term.wk, Term.denote, ihl w env, ihf w env]

@[simp]
theorem denote_wkClosed {Γ : List STy} {τ : STy} (t : Term [] τ) (env : DenoteEnv Γ) :
    (t.wkClosed).denote env = t.denote .nil := by
  rw [Term.wkClosed, denote_wk, DenoteEnv.wk_wkClosed]

/-! ### Smooth-Boolean and Compact-Interval Bridge Lemmas -/

section BridgeLemmas

@[simp]
theorem denote_sboolLit_true {Γ : List STy} (env : DenoteEnv Γ) :
    (Term.sboolLit true).denote env = 1 := rfl

@[simp]
theorem denote_sboolLit_false {Γ : List STy} (env : DenoteEnv Γ) :
    (Term.sboolLit false).denote env = -1 := rfl

theorem denote_ltReal_pos_iff {Γ : List STy} (a b : Term Γ .real) (env : DenoteEnv Γ) :
    0 < (Term.ltReal a b).denote env ↔ a.denote env < b.denote env :=
  sub_pos

theorem denote_ltReal_neg_iff {Γ : List STy} (a b : Term Γ .real) (env : DenoteEnv Γ) :
    (Term.ltReal a b).denote env < 0 ↔ b.denote env < a.denote env :=
  sub_neg

theorem denote_gtReal_pos_iff {Γ : List STy} (a b : Term Γ .real) (env : DenoteEnv Γ) :
    0 < (Term.gtReal a b).denote env ↔ b.denote env < a.denote env :=
  sub_pos

theorem denote_gtReal_neg_iff {Γ : List STy} (a b : Term Γ .real) (env : DenoteEnv Γ) :
    (Term.gtReal a b).denote env < 0 ↔ a.denote env < b.denote env :=
  sub_neg

theorem denote_sNot_pos_iff {Γ : List STy} (p : Term Γ .sbool) (env : DenoteEnv Γ) :
    0 < (Term.sNot p).denote env ↔ p.denote env < 0 :=
  neg_pos

theorem denote_sNot_neg_iff {Γ : List STy} (p : Term Γ .sbool) (env : DenoteEnv Γ) :
    (Term.sNot p).denote env < 0 ↔ 0 < p.denote env :=
  neg_lt_zero

theorem denote_sAnd_pos_iff {Γ : List STy} (a b : Term Γ .sbool) (env : DenoteEnv Γ) :
    0 < (Term.sAnd a b).denote env ↔ 0 < a.denote env ∧ 0 < b.denote env :=
  lt_min_iff

theorem denote_sAnd_neg_iff {Γ : List STy} (a b : Term Γ .sbool) (env : DenoteEnv Γ) :
    (Term.sAnd a b).denote env < 0 ↔ a.denote env < 0 ∨ b.denote env < 0 :=
  min_lt_iff

theorem denote_sOr_pos_iff {Γ : List STy} (a b : Term Γ .sbool) (env : DenoteEnv Γ) :
    0 < (Term.sOr a b).denote env ↔ 0 < a.denote env ∨ 0 < b.denote env :=
  lt_max_iff

theorem denote_sOr_neg_iff {Γ : List STy} (a b : Term Γ .sbool) (env : DenoteEnv Γ) :
    (Term.sOr a b).denote env < 0 ↔ a.denote env < 0 ∧ b.denote env < 0 :=
  max_lt_iff

/-- Positive `forall01 p` implies `p x > 0` for all `x ∈ [0, 1]` unconditionally. -/
theorem pos_of_denote_forall01_pos {Γ : List STy} (p : Term Γ (.fn .real .sbool))
    (env : DenoteEnv Γ) (hpos : 0 < (Term.forall01 p).denote env) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < (p.denote env) x := by
  have hbdd : BddBelow ((p.denote env) '' Set.Icc (0 : ℝ) 1) := by
    by_contra hnb
    have hs : (Term.forall01 p).denote env = 0 := by
      simpa [Term.denote] using Real.sInf_of_not_bddBelow hnb
    linarith
  intro x hx
  exact lt_of_lt_of_le hpos (csInf_le hbdd (Set.mem_image_of_mem _ hx))

/-- For continuous `p` on `[0, 1]`, `∀ x ∈ [0, 1], 0 < p x` implies `0 < (forall01 p).denote env`. -/
theorem denote_forall01_pos {Γ : List STy} (p : Term Γ (.fn .real .sbool))
    (env : DenoteEnv Γ) (hcont : ContinuousOn (p.denote env) (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < (p.denote env) x) :
    0 < (Term.forall01 p).denote env := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have himg_ne : ((p.denote env) '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨_, Set.mem_image_of_mem _ hx₀⟩
  refine lt_of_lt_of_le (hpos x₀ hx₀) (le_csInf himg_ne ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

/-- For continuous `p` on `[0, 1]`, `0 < (forall01 p).denote env ↔ ∀ x ∈ [0, 1], 0 < p x`. -/
theorem denote_forall01_pos_iff {Γ : List STy} (p : Term Γ (.fn .real .sbool))
    (env : DenoteEnv Γ) (hcont : ContinuousOn (p.denote env) (Set.Icc (0 : ℝ) 1)) :
    0 < (Term.forall01 p).denote env ↔ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < (p.denote env) x :=
  ⟨pos_of_denote_forall01_pos p env, denote_forall01_pos p env hcont⟩

/-- For continuous `p` on `[0, 1]`, `(forall01 p).denote env < 0 ↔ ∃ x ∈ [0, 1], p x < 0`. -/
theorem denote_forall01_neg_iff {Γ : List STy} (p : Term Γ (.fn .real .sbool))
    (env : DenoteEnv Γ) (hcont : ContinuousOn (p.denote env) (Set.Icc (0 : ℝ) 1)) :
    (Term.forall01 p).denote env < 0 ↔ ∃ x ∈ Set.Icc (0 : ℝ) 1, (p.denote env) x < 0 := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hbdd : BddBelow ((p.denote env) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddBelow
  have himg_ne : ((p.denote env) '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨_, Set.mem_image_of_mem _ hx₀⟩
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    have hle : 0 ≤ (Term.forall01 p).denote env := by
      refine le_csInf himg_ne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hnot y hy
    linarith
  · rintro ⟨x, hx, hneg⟩
    exact lt_of_le_of_lt (csInf_le hbdd (Set.mem_image_of_mem _ hx)) hneg

/-- Positive `exists01 p` implies `∃ x ∈ [0, 1], 0 < p x` unconditionally. -/
theorem exists_pos_of_denote_exists01_pos {Γ : List STy} (p : Term Γ (.fn .real .sbool))
    (env : DenoteEnv Γ) (hpos : 0 < (Term.exists01 p).denote env) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < (p.denote env) x := by
  have hbdd : BddAbove ((p.denote env) '' Set.Icc (0 : ℝ) 1) := by
    by_contra hna
    have hs : (Term.exists01 p).denote env = 0 := by
      simpa [Term.denote] using Real.sSup_of_not_bddAbove hna
    linarith
  have himg_ne : ((p.denote env) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(p.denote env) 0, Set.mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxpos⟩ := (lt_csSup_iff hbdd himg_ne).1 hpos
  exact ⟨x, hx, hxpos⟩

/-- For continuous `p` on `[0, 1]`, `(∃ x ∈ [0, 1], 0 < p x) → 0 < (exists01 p).denote env`. -/
theorem denote_exists01_pos {Γ : List STy} (p : Term Γ (.fn .real .sbool))
    (env : DenoteEnv Γ) (hcont : ContinuousOn (p.denote env) (Set.Icc (0 : ℝ) 1))
    (hex : ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < (p.denote env) x) :
    0 < (Term.exists01 p).denote env := by
  have hbdd : BddAbove ((p.denote env) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  obtain ⟨x, hx, hxpos⟩ := hex
  exact lt_of_lt_of_le hxpos (le_csSup hbdd (Set.mem_image_of_mem _ hx))

/-- For continuous `p` on `[0, 1]`, `0 < (exists01 p).denote env ↔ ∃ x ∈ [0, 1], 0 < p x`. -/
theorem denote_exists01_pos_iff {Γ : List STy} (p : Term Γ (.fn .real .sbool))
    (env : DenoteEnv Γ) (hcont : ContinuousOn (p.denote env) (Set.Icc (0 : ℝ) 1)) :
    0 < (Term.exists01 p).denote env ↔ ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < (p.denote env) x :=
  ⟨exists_pos_of_denote_exists01_pos p env, denote_exists01_pos p env hcont⟩

/-- For continuous `p` on `[0, 1]`, `(exists01 p).denote env < 0 ↔ ∀ x ∈ [0, 1], p x < 0`. -/
theorem denote_exists01_neg_iff {Γ : List STy} (p : Term Γ (.fn .real .sbool))
    (env : DenoteEnv Γ) (hcont : ContinuousOn (p.denote env) (Set.Icc (0 : ℝ) 1)) :
    (Term.exists01 p).denote env < 0 ↔ ∀ x ∈ Set.Icc (0 : ℝ) 1, (p.denote env) x < 0 := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hbdd : BddAbove ((p.denote env) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  constructor
  · intro hlt x hx
    exact lt_of_le_of_lt (le_csSup hbdd (Set.mem_image_of_mem _ hx)) hlt
  · intro hneg
    have hle : (Term.exists01 p).denote env ≤ (p.denote env) x₀ := by
      refine csSup_le ⟨_, Set.mem_image_of_mem _ hx₀⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hmax hy
    exact lt_of_le_of_lt hle (hneg x₀ hx₀)

/-- For continuous `f` on `[0, 1]`, `(max01 f).denote env` is the greatest value on `[0, 1]`. -/
theorem denote_max01_isGreatest {Γ : List STy} (f : Term Γ (.fn .real .real))
    (env : DenoteEnv Γ) (hcont : ContinuousOn (f.denote env) (Set.Icc (0 : ℝ) 1)) :
    IsGreatest ((f.denote env) '' Set.Icc (0 : ℝ) 1) ((Term.max01 f).denote env) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hmem : (f.denote env) x₀ ∈ (f.denote env) '' Set.Icc (0 : ℝ) 1 :=
    Set.mem_image_of_mem _ hx₀
  have hle : ∀ y ∈ (f.denote env) '' Set.Icc (0 : ℝ) 1, y ≤ (f.denote env) x₀ := by
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  have hsup : (Term.max01 f).denote env = (f.denote env) x₀ :=
    le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨_, hle⟩ hmem)
  rw [hsup]
  exact ⟨hmem, hle⟩

/-- For continuous `f` on `[0, 1]`, `(min01 f).denote env` is the least value on `[0, 1]`. -/
theorem denote_min01_isLeast {Γ : List STy} (f : Term Γ (.fn .real .real))
    (env : DenoteEnv Γ) (hcont : ContinuousOn (f.denote env) (Set.Icc (0 : ℝ) 1)) :
    IsLeast ((f.denote env) '' Set.Icc (0 : ℝ) 1) ((Term.min01 f).denote env) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hmem : (f.denote env) x₀ ∈ (f.denote env) '' Set.Icc (0 : ℝ) 1 :=
    Set.mem_image_of_mem _ hx₀
  have hge : ∀ y ∈ (f.denote env) '' Set.Icc (0 : ℝ) 1, (f.denote env) x₀ ≤ y := by
    rintro _ ⟨y, hy, rfl⟩
    exact hmin hy
  have hinf : (Term.min01 f).denote env = (f.denote env) x₀ :=
    le_antisymm (csInf_le ⟨_, hge⟩ hmem) (le_csInf ⟨_, hmem⟩ hge)
  rw [hinf]
  exact ⟨hmem, hge⟩

/-- For continuous `f` on `[0, 1]`, `(argmax01 f).denote env` lies in `[0, 1]` and maximizes `f`. -/
theorem denote_argmax01_isMaxOn {Γ : List STy} (f : Term Γ (.fn .real .real))
    (env : DenoteEnv Γ) (hcont : ContinuousOn (f.denote env) (Set.Icc (0 : ℝ) 1)) :
    (Term.argmax01 f).denote env ∈ Set.Icc (0 : ℝ) 1 ∧
      IsMaxOn (f.denote env) (Set.Icc (0 : ℝ) 1) ((Term.argmax01 f).denote env) := by
  let S : Set ℝ :=
    { x ∈ Set.Icc (0 : ℝ) 1 | ∀ y ∈ Set.Icc (0 : ℝ) 1, (f.denote env) y ≤ (f.denote env) x }
  have hne : S.Nonempty := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hcont
  have hS_eq : S = (Set.Icc (0 : ℝ) 1) ∩ (f.denote env) ⁻¹' Set.Ici ((Term.max01 f).denote env) := by
    ext x
    have hg := denote_max01_isGreatest f env hcont
    constructor
    · rintro ⟨hx, hmax⟩
      refine ⟨hx, ?_⟩
      change (Term.max01 f).denote env ≤ (f.denote env) x
      rcases hg.1 with ⟨y₀, hy₀, hy₀eq⟩
      rw [← hy₀eq]
      exact hmax y₀ hy₀
    · rintro ⟨hx, hge⟩
      refine ⟨hx, fun y hy => ?_⟩
      exact le_trans (hg.2 (Set.mem_image_of_mem _ hy)) hge
  have hclosed : IsClosed S := by
    rw [hS_eq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hbdd : BddBelow S := ⟨0, fun _ hx => hx.1.1⟩
  have hmem : (Term.argmax01 f).denote env ∈ S := hclosed.csInf_mem hne hbdd
  exact ⟨hmem.1, fun y hy => hmem.2 y hy⟩

/-- For continuous `f` on `[0, 1]`, `(argmin01 f).denote env` lies in `[0, 1]` and minimizes `f`. -/
theorem denote_argmin01_isMinOn {Γ : List STy} (f : Term Γ (.fn .real .real))
    (env : DenoteEnv Γ) (hcont : ContinuousOn (f.denote env) (Set.Icc (0 : ℝ) 1)) :
    (Term.argmin01 f).denote env ∈ Set.Icc (0 : ℝ) 1 ∧
      IsMinOn (f.denote env) (Set.Icc (0 : ℝ) 1) ((Term.argmin01 f).denote env) := by
  let S : Set ℝ :=
    { x ∈ Set.Icc (0 : ℝ) 1 | ∀ y ∈ Set.Icc (0 : ℝ) 1, (f.denote env) x ≤ (f.denote env) y }
  have hne : S.Nonempty := isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ hcont
  have hS_eq : S = (Set.Icc (0 : ℝ) 1) ∩ (f.denote env) ⁻¹' Set.Iic ((Term.min01 f).denote env) := by
    ext x
    have hl := denote_min01_isLeast f env hcont
    constructor
    · rintro ⟨hx, hmin⟩
      refine ⟨hx, ?_⟩
      change (f.denote env) x ≤ (Term.min01 f).denote env
      rcases hl.1 with ⟨y₀, hy₀, hy₀eq⟩
      rw [← hy₀eq]
      exact hmin y₀ hy₀
    · rintro ⟨hx, hle⟩
      refine ⟨hx, fun y hy => ?_⟩
      exact le_trans hle (hl.2 (Set.mem_image_of_mem _ hy))
  have hclosed : IsClosed S := by
    rw [hS_eq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbdd : BddBelow S := ⟨0, fun _ hx => hx.1.1⟩
  have hmem : (Term.argmin01 f).denote env ∈ S := hclosed.csInf_mem hne hbdd
  exact ⟨hmem.1, fun y hy => hmem.2 y hy⟩

/-- For continuous `f` on `[0, 1]` with `∃ x ∈ [0, 1], f x ≤ 0`, `firstRoot f` (and `cutRoot f`)
    denotes the leftmost point in `[0, 1]` where `f x ≤ 0`. -/
theorem denote_firstRoot_spec {Γ : List STy} (f : Term Γ (.fn .real .real))
    (env : DenoteEnv Γ) (hcont : ContinuousOn (f.denote env) (Set.Icc (0 : ℝ) 1))
    (hroot : ∃ x ∈ Set.Icc (0 : ℝ) 1, (f.denote env) x ≤ 0) :
    (Term.firstRoot f).denote env ∈ Set.Icc (0 : ℝ) 1 ∧
      (f.denote env) ((Term.firstRoot f).denote env) ≤ 0 ∧
      ∀ x ∈ Set.Ico (0 : ℝ) ((Term.firstRoot f).denote env), 0 < (f.denote env) x := by
  let S : Set ℝ := { x ∈ Set.Icc (0 : ℝ) 1 | (f.denote env) x ≤ 0 }
  have hne : S.Nonempty := hroot
  have hS_eq : S = (Set.Icc (0 : ℝ) 1) ∩ (f.denote env) ⁻¹' Set.Iic 0 := rfl
  have hclosed : IsClosed S := by
    rw [hS_eq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbdd : BddBelow S := ⟨0, fun _ hx => hx.1.1⟩
  have hmem : (Term.firstRoot f).denote env ∈ S := hclosed.csInf_mem hne hbdd
  refine ⟨hmem.1, hmem.2, fun x hx => ?_⟩
  by_contra hnot
  push Not at hnot
  have hx_in : x ∈ S := ⟨⟨hx.1, le_trans hx.2.le hmem.1.2⟩, hnot⟩
  have hle : (Term.firstRoot f).denote env ≤ x := csInf_le hbdd hx_in
  linarith [hx.2]

/-- `cutRoot` shares the same classical `sInf` specification on `[0, 1]`. -/
theorem denote_cutRoot_spec {Γ : List STy} (f : Term Γ (.fn .real .real))
    (env : DenoteEnv Γ) (hcont : ContinuousOn (f.denote env) (Set.Icc (0 : ℝ) 1))
    (hroot : ∃ x ∈ Set.Icc (0 : ℝ) 1, (f.denote env) x ≤ 0) :
    (Term.cutRoot f).denote env ∈ Set.Icc (0 : ℝ) 1 ∧
      (f.denote env) ((Term.cutRoot f).denote env) ≤ 0 ∧
      ∀ x ∈ Set.Ico (0 : ℝ) ((Term.cutRoot f).denote env), 0 < (f.denote env) x :=
  denote_firstRoot_spec f env hcont hroot

end BridgeLemmas

end Smooth.Lang
