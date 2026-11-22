module

public import Smooth.Lang.Eval
public meta import Smooth.Lang.Eval
public import Smooth.Lang.Elab
public meta import Smooth.Lang.Elab
public import Smooth.Cert.Basic
public meta import Smooth.Cert.Basic
public import Smooth.Cert.Generate
public meta import Smooth.Cert.Generate
public import Smooth.Cert.Probability
public meta import Smooth.Cert.Probability
public import Smooth.Tactic.Reify
public meta import Smooth.Tactic.Reify
public meta import Lean
public meta import Lean.Meta.Native

/-!
# Automated Reflection Tactics for `Smooth` (`Smooth.Tactic.SmoothDecide`)

Provides end-to-end automated theorem proving and interactive evaluation for real-analysis
goals via kernel-checked reflection into `Smooth.Lang.Term` and `Smooth.Lang.eval`:

- **Rational bound extractor (`extractRatExpr`)**: extracts `q : Rat` and a proof
  `((q : Rat) : ℝ) = e` from general rational `ℝ` expressions (including arithmetic
  combinations, scientific decimals, casts, negations, reciprocals, and powers).
- **Automatic regularity prover (`proveTermRegular`)**: fast `IsPureTerm` path via
  `termRegular_of_isPureTerm` plus full structural synthesis for `integral01`, `forall01`,
  `exists01`, `max01`, `min01`, `argmax01`, `argmin01`, `cutRoot`, `firstRoot`, `sAnd`,
  `sOr`, `sNot`, `ltReal`, `gtReal`, `binaryOp`, `unaryOp`, `pair`, `fst`, `snd`, `letE`,
  discharging `ContinuousOn` / calculus conditions via Mathlib `fun_prop` and `continuity`.
- **Escalating `EvalConfig` search in `MetaM`**: evaluates candidate configs in compiled
  `MetaM` (`evalExpr Bool`) so the Lean kernel only checks `Eq.refl true` (`decide +kernel`)
  once on a known-passing configuration.
- **User-facing tactics & commands**:
  - `smooth_decide` (with optional config overrides `(prec := ...)`, `(quadDepth := ...)`, etc.)
  - `smooth_decide!` (opt-in `native_decide` mode via `Lean.Meta.nativeEqTrue`)
  - `smooth_bound` (specialized entry point for `x ∈ Set.Icc lo hi`, `lo ≤ x ∧ x ≤ hi`,
    `lo ≤ x`, `x ≤ hi`)
  - `#smooth_eval smooth[ ... ]` (command evaluating closed `.real`/`.sbool` terms)
-/

namespace Smooth.Tactic

section Helpers

@[expose] public section

open Smooth
open Smooth.Lang
open FloatLib.Numerics.Interval

/-! ### Additional Rational Cast Helpers -/

theorem ratCast_add {q₁ q₂ : ℚ} {x₁ x₂ : ℝ} (h₁ : (q₁ : ℝ) = x₁) (h₂ : (q₂ : ℝ) = x₂) :
    ((q₁ + q₂ : ℚ) : ℝ) = x₁ + x₂ := by
  rw [Rat.cast_add, h₁, h₂]

theorem ratCast_sub {q₁ q₂ : ℚ} {x₁ x₂ : ℝ} (h₁ : (q₁ : ℝ) = x₁) (h₂ : (q₂ : ℝ) = x₂) :
    ((q₁ - q₂ : ℚ) : ℝ) = x₁ - x₂ := by
  rw [Rat.cast_sub, h₁, h₂]

theorem ratCast_mul {q₁ q₂ : ℚ} {x₁ x₂ : ℝ} (h₁ : (q₁ : ℝ) = x₁) (h₂ : (q₂ : ℝ) = x₂) :
    ((q₁ * q₂ : ℚ) : ℝ) = x₁ * x₂ := by
  rw [Rat.cast_mul, h₁, h₂]

theorem ratCast_pow {q : ℚ} {x : ℝ} (n : ℕ) (h : (q : ℝ) = x) :
    ((q ^ n : ℚ) : ℝ) = x ^ n := by
  rw [Rat.cast_pow, h]

theorem ratCast_zpow {q : ℚ} {x : ℝ} (z : ℤ) (h : (q : ℝ) = x) :
    ((q ^ z : ℚ) : ℝ) = x ^ z := by
  rw [Rat.cast_zpow, h]

/-! ### One-Sided & Generalized Bound Reflection Helpers -/

/-- Computable kernel-checkable lower bound checker `lo ≤ t.denote .nil`. -/
def checkClosedLower (cfg : EvalConfig) (t : Term [] .real) (lo : Rat) : Bool :=
  Smooth.Cert.checkLowerRat cfg.prec (evalClosed cfg t) lo

/-- Computable kernel-checkable upper bound checker `t.denote .nil ≤ hi`. -/
def checkClosedUpper (cfg : EvalConfig) (t : Term [] .real) (hi : Rat) : Bool :=
  Smooth.Cert.checkUpperRat cfg.prec (evalClosed cfg t) hi

theorem le_of_checkClosedLower {cfg : EvalConfig} {t : Term [] .real} {lo : Rat}
    (hreg : TermRegular cfg [] t (fun _ => .nil))
    (hchk : checkClosedLower cfg t lo = true) :
    (lo : ℝ) ≤ t.denote .nil :=
  Smooth.Cert.le_of_checkLowerRat hchk
    (eval_sound cfg [] t Unit.unit .nil (fun _ => .nil) (EnvSound.nil _) hreg)

theorem le_of_checkClosedUpper {cfg : EvalConfig} {t : Term [] .real} {hi : Rat}
    (hreg : TermRegular cfg [] t (fun _ => .nil))
    (hchk : checkClosedUpper cfg t hi = true) :
    t.denote .nil ≤ (hi : ℝ) :=
  Smooth.Cert.le_of_checkUpperRat hchk
    (eval_sound cfg [] t Unit.unit .nil (fun _ => .nil) (EnvSound.nil _) hreg)

theorem reify_lower_rat_of_bound {tx : Term [] .real} {qLo : Rat} {lo x : ℝ}
    (hlo_eq : (qLo : ℝ) = lo) (hx : tx.denote .nil = x)
    (hlo : (qLo : ℝ) ≤ tx.denote .nil) :
    lo ≤ x := by
  rw [← hlo_eq, ← hx]
  exact hlo

theorem reify_upper_rat_of_bound {tx : Term [] .real} {qHi : Rat} {x hi : ℝ}
    (hhi_eq : (qHi : ℝ) = hi) (hx : tx.denote .nil = x)
    (hhi : tx.denote .nil ≤ (qHi : ℝ)) :
    x ≤ hi := by
  rw [← hhi_eq, ← hx]
  exact hhi

theorem reify_rat_le_of_eq {q : Rat} {lo val : ℝ} (hq : (q : ℝ) = lo) (h : (q : ℝ) ≤ val) :
    lo ≤ val :=
  hq ▸ h

theorem reify_le_rat_of_eq {q : Rat} {hi val : ℝ} (hq : (q : ℝ) = hi) (h : val ≤ (q : ℝ)) :
    val ≤ hi :=
  hq ▸ h

theorem reify_mem_Ioo_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (tlo tx thi : Term Γ .real) (lo x hi : ℝ)
    (hlo : tlo.denote env = lo) (hx : tx.denote env = x) (hhi : thi.denote env = hi)
    (hpos : 0 < (Term.sAnd (Term.ltReal tlo tx) (Term.ltReal tx thi)).denote env) :
    x ∈ Set.Ioo lo hi := by
  have ⟨h1, h2⟩ := (denote_sAnd_pos_iff (Term.ltReal tlo tx) (Term.ltReal tx thi) env).1 hpos
  exact ⟨reify_lt_of_pos env tlo tx lo x hlo hx h1, reify_lt_of_pos env tx thi x hi hx hhi h2⟩

theorem reify_mem_Ioc_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (tlo tx thi : Term Γ .real) (lo x hi : ℝ)
    (hlo : tlo.denote env = lo) (hx : tx.denote env = x) (hhi : thi.denote env = hi)
    (hpos : 0 < (Term.sAnd (Term.ltReal tlo tx) (Term.ltReal tx thi)).denote env) :
    x ∈ Set.Ioc lo hi := by
  have ⟨h1, h2⟩ := (denote_sAnd_pos_iff (Term.ltReal tlo tx) (Term.ltReal tx thi) env).1 hpos
  exact ⟨reify_lt_of_pos env tlo tx lo x hlo hx h1,
    le_of_lt (reify_lt_of_pos env tx thi x hi hx hhi h2)⟩

theorem reify_mem_Ico_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (tlo tx thi : Term Γ .real) (lo x hi : ℝ)
    (hlo : tlo.denote env = lo) (hx : tx.denote env = x) (hhi : thi.denote env = hi)
    (hpos : 0 < (Term.sAnd (Term.ltReal tlo tx) (Term.ltReal tx thi)).denote env) :
    x ∈ Set.Ico lo hi := by
  have ⟨h1, h2⟩ := (denote_sAnd_pos_iff (Term.ltReal tlo tx) (Term.ltReal tx thi) env).1 hpos
  exact ⟨le_of_lt (reify_lt_of_pos env tlo tx lo x hlo hx h1),
    reify_lt_of_pos env tx thi x hi hx hhi h2⟩

theorem reify_ne_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (ta tb : Term Γ .real) (a b : ℝ)
    (ha : ta.denote env = a) (hb : tb.denote env = b)
    (hpos : 0 < (Term.sOr (Term.ltReal ta tb) (Term.ltReal tb ta)).denote env) :
    a ≠ b := by
  rcases (denote_sOr_pos_iff (Term.ltReal ta tb) (Term.ltReal tb ta) env).1 hpos with h1 | h2
  · exact ne_of_lt (reify_lt_of_pos env ta tb a b ha hb h1)
  · exact ne_of_gt (reify_lt_of_pos env tb ta b a hb ha h2)

/-! ### Parametric Continuity & Regularity Combinators -/

theorem continuousOn_erf_denote {g : ℝ → ℝ} {s : Set ℝ} (hg : ContinuousOn g s) :
    ContinuousOn (fun x => (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..g x, Real.exp (-t ^ 2)) s :=
  (Smooth.Probability.contDiff_erfReal 0).continuous.comp_continuousOn hg

theorem continuousOn_sInf01_param {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x => sInf ((F x) '' Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) := by
  have huc : UniformContinuousOn (fun q : ℝ × ℝ => F q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    IsCompact.uniformContinuousOn_of_continuous (isCompact_Icc.prod isCompact_Icc) hF
  refine UniformContinuousOn.continuousOn ?_
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx x' hx' hxx' => ?_⟩
  have hcont_x : ContinuousOn (F x) (Set.Icc (0 : ℝ) 1) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx, ht⟩)
  have hcont_x' : ContinuousOn (F x') (Set.Icc (0 : ℝ) 1) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx', ht⟩)
  have himg_x : ((F x) '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨F x 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have himg_x' : ((F x') '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨F x' 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd_x : BddBelow ((F x) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont_x).bddBelow
  have hbdd_x' : BddBelow ((F x') '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont_x').bddBelow
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (F x t) (F x' t) < ε / 2 := fun t ht => by
    apply hdist (x, t) ⟨hx, ht⟩ (x', t) ⟨hx', ht⟩
    simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hxx'
  have h1 : sInf ((F x') '' Set.Icc (0 : ℝ) 1) - ε / 2 ≤ sInf ((F x) '' Set.Icc (0 : ℝ) 1) := by
    apply le_csInf himg_x
    rintro _ ⟨t, ht, rfl⟩
    have hpt := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hbound t ht)
    have hinf := csInf_le hbdd_x' (Set.mem_image_of_mem (F x') ht)
    linarith
  have h2 : sInf ((F x) '' Set.Icc (0 : ℝ) 1) - ε / 2 ≤ sInf ((F x') '' Set.Icc (0 : ℝ) 1) := by
    apply le_csInf himg_x'
    rintro _ ⟨t, ht, rfl⟩
    have hpt := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hbound t ht)
    have hinf := csInf_le hbdd_x (Set.mem_image_of_mem (F x) ht)
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

theorem continuousOn_sSup01_param {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x => sSup ((F x) '' Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) := by
  have huc : UniformContinuousOn (fun q : ℝ × ℝ => F q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    IsCompact.uniformContinuousOn_of_continuous (isCompact_Icc.prod isCompact_Icc) hF
  refine UniformContinuousOn.continuousOn ?_
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx x' hx' hxx' => ?_⟩
  have hcont_x : ContinuousOn (F x) (Set.Icc (0 : ℝ) 1) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx, ht⟩)
  have hcont_x' : ContinuousOn (F x') (Set.Icc (0 : ℝ) 1) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx', ht⟩)
  have himg_x : ((F x) '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨F x 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have himg_x' : ((F x') '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨F x' 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd_x : BddAbove ((F x) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont_x).bddAbove
  have hbdd_x' : BddAbove ((F x') '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont_x').bddAbove
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (F x t) (F x' t) < ε / 2 := fun t ht => by
    apply hdist (x, t) ⟨hx, ht⟩ (x', t) ⟨hx', ht⟩
    simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hxx'
  have h1 : sSup ((F x) '' Set.Icc (0 : ℝ) 1) ≤ sSup ((F x') '' Set.Icc (0 : ℝ) 1) + ε / 2 := by
    apply csSup_le himg_x
    rintro _ ⟨t, ht, rfl⟩
    have hpt := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hbound t ht)
    have hsup := le_csSup hbdd_x' (Set.mem_image_of_mem (F x') ht)
    linarith
  have h2 : sSup ((F x') '' Set.Icc (0 : ℝ) 1) ≤ sSup ((F x) '' Set.Icc (0 : ℝ) 1) + ε / 2 := by
    apply csSup_le himg_x'
    rintro _ ⟨t, ht, rfl⟩
    have hpt := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hbound t ht)
    have hsup := le_csSup hbdd_x (Set.mem_image_of_mem (F x) ht)
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

theorem continuousOn_integral01_param {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, F x t) (Set.Icc (0 : ℝ) 1) := by
  have huc : UniformContinuousOn (fun q : ℝ × ℝ => F q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    IsCompact.uniformContinuousOn_of_continuous (isCompact_Icc.prod isCompact_Icc) hF
  refine UniformContinuousOn.continuousOn ?_
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx x' hx' hxx' => ?_⟩
  have hint_x : IntervalIntegrable (F x) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx, ht⟩)
  have hint_x' : IntervalIntegrable (F x') MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx', ht⟩)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_x hint_x']
  have hnorm : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖F x t - F x' t‖ ≤ ε / 2 := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_icc := Set.Ioc_subset_Icc_self ht
    have hpt := hdist (x, t) ⟨hx, ht_icc⟩ (x', t) ⟨hx', ht_icc⟩
      (by simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hxx')
    simpa [Real.norm_eq_abs, Real.dist_eq] using hpt.le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
  exact lt_of_le_of_lt hle (half_lt_self hε)

theorem termRegular_closed_of_with {cfg : EvalConfig} {τ : STy} (t : Term [] τ)
    (h : TermRegularWith cfg [] Unit.unit t .nil (fun _ => .nil)) :
    TermRegular cfg [] t (fun _ => .nil) := by
  unfold TermRegular
  split
  · trivial
  · intro x₀ env _
    cases x₀
    cases env
    exact h

theorem termRegularWith_closed_of_reg {cfg : EvalConfig} {τ : STy} (t : Term [] τ)
    (h : TermRegular cfg [] t (fun _ => .nil)) :
    TermRegularWith cfg [] Unit.unit t .nil (fun _ => .nil) :=
  termRegularWith_of_termRegular (EnvSound.nil _) h

theorem termRegularWith_integral01_nil {cfg : EvalConfig} {Γ : List STy}
    (f : Term Γ (.fn .real .real)) (env : EvalEnv cfg [] Γ) (envDen : DomPoint [] → DenoteEnv Γ)
    (hf : TermRegularWith cfg [] Unit.unit f env envDen)
    (hcont : ContinuousOn (fun t => (f.denote (envDen Unit.unit)) t) (Set.Icc (0 : ℝ) 1)) :
    TermRegularWith cfg [] Unit.unit (.integral01 f) env envDen :=
  ⟨hf, hcont, fun _ => by simpa [Smooth.Integral.ParamSmoothOn] using hcont⟩

theorem termRegularWith_ifBool_true {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {Γ : List STy} {τ : STy} (c : Term Γ .bool) (t e : Term Γ τ)
    (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (hc_reg : TermRegularWith cfg s x₀ c env envDen)
    (hc_val : eval cfg s c env = true)
    (ht_reg : TermRegularWith cfg s x₀ t env envDen) :
    TermRegularWith cfg s x₀ (.ifBool c t e) env envDen := by
  refine ⟨hc_reg, ?_⟩
  simp only [hc_val, ↓reduceIte]
  exact ht_reg

theorem termRegularWith_ifBool_false {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {Γ : List STy} {τ : STy} (c : Term Γ .bool) (t e : Term Γ τ)
    (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (hc_reg : TermRegularWith cfg s x₀ c env envDen)
    (hc_val : eval cfg s c env = false)
    (he_reg : TermRegularWith cfg s x₀ e env envDen) :
    TermRegularWith cfg s x₀ (.ifBool c t e) env envDen := by
  refine ⟨hc_reg, ?_⟩
  simp only [hc_val, Bool.false_eq_true, ↓reduceIte]
  exact he_reg

theorem termRegularWith_ifBool_both {cfg : EvalConfig} {s : Shape} {x₀ : DomPoint s}
    {Γ : List STy} {τ : STy} (c : Term Γ .bool) (t e : Term Γ τ)
    (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (hc_reg : TermRegularWith cfg s x₀ c env envDen)
    (ht_reg : TermRegularWith cfg s x₀ t env envDen)
    (he_reg : TermRegularWith cfg s x₀ e env envDen) :
    TermRegularWith cfg s x₀ (.ifBool c t e) env envDen := by
  refine ⟨hc_reg, ?_⟩
  split_ifs <;> assumption

theorem termRegular_integral01_closed' {cfg : EvalConfig} (f : Term [] (.fn .real .real))
    (hf : TermRegular cfg [] f (fun _ => .nil))
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.integral01 f) (fun _ => .nil) :=
  termRegular_closed_of_with _
    (termRegularWith_integral01_nil f .nil (fun _ => .nil) (termRegularWith_closed_of_reg f hf) hcont)

theorem termRegular_forall01_closed' {cfg : EvalConfig} (p : Term [] (.fn .real .sbool))
    (hp : TermRegular cfg [] p (fun _ => .nil))
    (hcont : ContinuousOn (p.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.forall01 p) (fun _ => .nil) :=
  termRegular_closed_of_with _ ⟨termRegularWith_closed_of_reg p hp, hcont⟩

theorem termRegular_exists01_closed' {cfg : EvalConfig} (p : Term [] (.fn .real .sbool))
    (hp : TermRegular cfg [] p (fun _ => .nil))
    (hcont : ContinuousOn (p.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.exists01 p) (fun _ => .nil) :=
  termRegular_closed_of_with _ ⟨termRegularWith_closed_of_reg p hp, hcont⟩

theorem termRegular_max01_closed' {cfg : EvalConfig} (f : Term [] (.fn .real .real))
    (hf : TermRegular cfg [] f (fun _ => .nil))
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.max01 f) (fun _ => .nil) :=
  termRegular_closed_of_with _ ⟨termRegularWith_closed_of_reg f hf, hcont⟩

theorem termRegular_min01_closed' {cfg : EvalConfig} (f : Term [] (.fn .real .real))
    (hf : TermRegular cfg [] f (fun _ => .nil))
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.min01 f) (fun _ => .nil) :=
  termRegular_closed_of_with _ ⟨termRegularWith_closed_of_reg f hf, hcont⟩

theorem termRegular_argmax01_closed' {cfg : EvalConfig} (f : Term [] (.fn .real .real))
    (hf : TermRegular cfg [] f (fun _ => .nil))
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.argmax01 f) (fun _ => .nil) :=
  termRegular_closed_of_with _ ⟨termRegularWith_closed_of_reg f hf, hcont⟩

theorem termRegular_argmin01_closed' {cfg : EvalConfig} (f : Term [] (.fn .real .real))
    (hf : TermRegular cfg [] f (fun _ => .nil))
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.argmin01 f) (fun _ => .nil) :=
  termRegular_closed_of_with _ ⟨termRegularWith_closed_of_reg f hf, hcont⟩

end

end Helpers

/-! ### MetaM Proof Synthesis, Escalating Search, Tactics & Command -/

public meta section

open Lean Meta Elab Term Tactic Command
open Smooth Smooth.Lang Smooth.Cert
open FloatLib.Numerics.Interval

/-- Construct a `Rat` expression via `mkRat`. -/
def mkRatExpr (q : Rat) : Expr :=
  mkApp2 (mkConst ``mkRat) (toExpr q.num) (toExpr q.den)

private def mkNilSTy : Expr :=
  mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``STy)

private def mkNilShape : Expr :=
  mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)

private def mkDenoteEnvNil : Expr :=
  mkConst ``DenoteEnv.nil

private def mkRatDecideEq (q₁Expr q₂Expr : Expr) : MetaM Expr := do
  let eqExpr ← mkEq q₁Expr q₂Expr
  let inst ← synthInstance (mkApp (mkConst ``Decidable) eqExpr)
  let hTrue ← mkEqRefl (mkConst ``Bool.true)
  return mkAppN (mkConst ``of_decide_eq_true) #[eqExpr, inst, hTrue]

private def mkRatCastReal (qExpr : Expr) : MetaM Expr :=
  mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some qExpr]

private partial def evalNatLit? (e : Expr) : MetaM (Option Nat) := do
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

private def evalBoolLit? (e : Expr) : MetaM (Option Bool) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isConstOf ``Bool.true then return some true
  if e.isConstOf ``Bool.false then return some false
  let e' ← whnf e
  if e'.isConstOf ``Bool.true then return some true
  if e'.isConstOf ``Bool.false then return some false
  return none

private partial def evalIntLit? (e : Expr) : MetaM (Option Int) := do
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

private partial def evalRatLit? (e : Expr) : MetaM (Option Rat) := do
  let e := (← instantiateMVars e).consumeMData
  match_expr e with
  | Zero.zero _ _ => return some 0
  | One.one _ _ => return some 1
  | OfNat.ofNat _ n _ => return (← evalNatLit? n).map (fun k => (k : Rat))
  | NatCast.natCast _ _ n => return (← evalNatLit? n).map (fun k => (k : Rat))
  | Nat.cast _ _ n => return (← evalNatLit? n).map (fun k => (k : Rat))
  | IntCast.intCast _ _ z => return (← evalIntLit? z).map (fun k => (k : Rat))
  | Int.cast _ _ z => return (← evalIntLit? z).map (fun k => (k : Rat))
  | OfScientific.ofScientific _ _ m s exp =>
      let some mv ← evalNatLit? m | return none
      let some sv ← evalBoolLit? s | return none
      let some ev ← evalNatLit? exp | return none
      return some (OfScientific.ofScientific mv sv ev)
  | mkRat num den =>
      let some nv ← evalIntLit? num | return none
      let some dv ← evalNatLit? den | return none
      return some (mkRat nv dv)
  | Neg.neg _ _ a => return (← evalRatLit? a).map (-·)
  | Inv.inv _ _ a => return (← evalRatLit? a).map (·⁻¹)
  | HAdd.hAdd _ _ _ _ a b =>
      let some va ← evalRatLit? a | return none
      let some vb ← evalRatLit? b | return none
      return some (va + vb)
  | HSub.hSub _ _ _ _ a b =>
      let some va ← evalRatLit? a | return none
      let some vb ← evalRatLit? b | return none
      return some (va - vb)
  | HMul.hMul _ _ _ _ a b =>
      let some va ← evalRatLit? a | return none
      let some vb ← evalRatLit? b | return none
      return some (va * vb)
  | HDiv.hDiv _ _ _ _ a b =>
      let some va ← evalRatLit? a | return none
      let some vb ← evalRatLit? b | return none
      return some (va / vb)
  | HPow.hPow _ _ _ _ a b =>
      let some va ← evalRatLit? a | return none
      if let some n ← evalNatLit? b then
        return some (va ^ n)
      if let some z ← evalIntLit? b then
        return some (va ^ z)
      return none
  | Pow.pow _ _ _ a b =>
      let some va ← evalRatLit? a | return none
      if let some n ← evalNatLit? b then
        return some (va ^ n)
      if let some z ← evalIntLit? b then
        return some (va ^ z)
      return none
  | _ => return none

private def checkRatCastProof (q : Rat) (e hCast : Expr) : MetaM (Option (Rat × Expr)) := do
  if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal (mkRatExpr q)) e) then
    return some (q, hCast)
  return none

/-- Extract a rational literal `q : Rat` together with a proof `((q : Rat) : ℝ) = e` from a
    Mathlib `ℝ` expression (supporting numerals, casts, scientific decimals, `-`, `⁻¹`, `+`,
    `-`, `*`, `/`, and integer/natural powers). -/
partial def extractRatExpr (e : Expr) : MetaM (Option (Rat × Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isFVar then
    let lctx ← getLCtx
    if let some ldecl := lctx.find? e.fvarId! then
      if ldecl.isLet then
        return ← extractRatExpr ldecl.value
    return none
  if let .letE _ _ val body _ := e then
    return ← extractRatExpr (body.instantiate1 val)
  match_expr e with
  | Zero.zero α _ =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let instDR ← synthInstance (mkApp (mkConst ``DivisionRing [Level.zero]) (mkConst ``Real))
      let hCast := mkApp2 (mkConst ``Rat.cast_zero [Level.zero]) (mkConst ``Real) instDR
      checkRatCastProof 0 e hCast
  | One.one α _ =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let instDR ← synthInstance (mkApp (mkConst ``DivisionRing [Level.zero]) (mkConst ``Real))
      let hCast := mkApp2 (mkConst ``Rat.cast_one [Level.zero]) (mkConst ``Real) instDR
      checkRatCastProof 1 e hCast
  | OfNat.ofNat α nExpr _ =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some n ← evalNatLit? nExpr | return none
      let q : Rat := (n : Rat)
      if n == 0 then
        let hCast ← mkAppOptM ``Rat.cast_zero #[some (mkConst ``Real), none]
        checkRatCastProof q e hCast
      else if n == 1 then
        let hCast ← mkAppOptM ``Rat.cast_one #[some (mkConst ``Real), none]
        checkRatCastProof q e hCast
      else
        let nLit := mkNatLit n
        let instAtLeastTwo ← synthInstance (mkApp (mkConst ``Nat.AtLeastTwo) nLit)
        let hCast := mkApp2 (mkConst ``ratCast_mkRat_ofNat) nLit instAtLeastTwo
        checkRatCastProof q e hCast
  | NatCast.natCast α _ nExpr =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some n ← evalNatLit? nExpr | return none
      let nLit := mkNatLit n
      if ← isDefEq nLit nExpr then
        checkRatCastProof (n : Rat) e (mkApp (mkConst ``ratCast_natLit) nLit)
      else return none
  | Nat.cast α _ nExpr =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some n ← evalNatLit? nExpr | return none
      let nLit := mkNatLit n
      if ← isDefEq nLit nExpr then
        checkRatCastProof (n : Rat) e (mkApp (mkConst ``ratCast_natLit) nLit)
      else return none
  | IntCast.intCast α _ zExpr =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some z ← evalIntLit? zExpr | return none
      let zLit := toExpr z
      if ← isDefEq zLit zExpr then
        checkRatCastProof (z : Rat) e (mkApp (mkConst ``ratCast_intLit) zLit)
      else return none
  | Int.cast α _ zExpr =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some z ← evalIntLit? zExpr | return none
      let zLit := toExpr z
      if ← isDefEq zLit zExpr then
        checkRatCastProof (z : Rat) e (mkApp (mkConst ``ratCast_intLit) zLit)
      else return none
  | RatCast.ratCast α _ qArg =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some q ← evalRatLit? qArg | return none
      let qExpr := mkRatExpr q
      let hq ← mkRatDecideEq qExpr qArg
      let instRC ← synthInstance (mkApp (mkConst ``RatCast [Level.zero]) (mkConst ``Real))
      let ratCastFn := mkApp2 (mkConst ``Rat.cast [Level.zero]) (mkConst ``Real) instRC
      let hCast ← mkCongrArg ratCastFn hq
      checkRatCastProof q e hCast
  | Rat.cast α _ qArg =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some q ← evalRatLit? qArg | return none
      let qExpr := mkRatExpr q
      let hq ← mkRatDecideEq qExpr qArg
      let instRC ← synthInstance (mkApp (mkConst ``RatCast [Level.zero]) (mkConst ``Real))
      let ratCastFn := mkApp2 (mkConst ``Rat.cast [Level.zero]) (mkConst ``Real) instRC
      let hCast ← mkCongrArg ratCastFn hq
      checkRatCastProof q e hCast
  | OfScientific.ofScientific α _ mExpr sExpr expExpr =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some m ← evalNatLit? mExpr | return none
      let some s ← evalBoolLit? sExpr | return none
      let some exp ← evalNatLit? expExpr | return none
      let q : Rat := OfScientific.ofScientific m s exp
      let qExpr := mkRatExpr q
      let mLit := mkNatLit m
      let sLit := toExpr s
      let expLit := mkNatLit exp
      let qSci ← mkAppOptM ``OfScientific.ofScientific #[some (mkConst ``Rat), none, some mLit, some sLit, some expLit]
      let hq ← mkRatDecideEq qExpr qSci
      let hSci ← mkAppOptM ``Rat.cast_ofScientific #[some (mkConst ``Real), none, some mLit, some sLit, some expLit]
      let rSci ← mkAppOptM ``OfScientific.ofScientific #[some (mkConst ``Real), none, some mLit, some sLit, some expLit]
      let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qSci, hq, rSci, hSci]
      checkRatCastProof q e hCast
  | Neg.neg α _ a =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some (qa, ha) ← extractRatExpr a | return none
      let q := -qa
      let qExpr := mkRatExpr q
      let qNeg ← mkAppM ``Neg.neg #[mkRatExpr qa]
      let hq ← mkRatDecideEq qExpr qNeg
      let hNeg := mkApp3 (mkConst ``ratCast_neg) (mkRatExpr qa) a ha
      let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qNeg, hq, ← mkAppM ``Neg.neg #[a], hNeg]
      checkRatCastProof q e hCast
  | Inv.inv α _ a =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let some (qa, ha) ← extractRatExpr a | return none
      let q := qa⁻¹
      let qExpr := mkRatExpr q
      let qInv ← mkAppM ``Inv.inv #[mkRatExpr qa]
      let hq ← mkRatDecideEq qExpr qInv
      let hInv := mkApp3 (mkConst ``ratCast_inv) (mkRatExpr qa) a ha
      let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qInv, hq, ← mkAppM ``Inv.inv #[a], hInv]
      checkRatCastProof q e hCast
  | HAdd.hAdd α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      extractRatBin (· + ·) ``HAdd.hAdd ``ratCast_add e a b
  | Add.add α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      extractRatBin (· + ·) ``Add.add ``ratCast_add e a b
  | HSub.hSub α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      extractRatBin (· - ·) ``HSub.hSub ``ratCast_sub e a b
  | Sub.sub α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      extractRatBin (· - ·) ``Sub.sub ``ratCast_sub e a b
  | HMul.hMul α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      extractRatBin (· * ·) ``HMul.hMul ``ratCast_mul e a b
  | Mul.mul α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      extractRatBin (· * ·) ``Mul.mul ``ratCast_mul e a b
  | HDiv.hDiv α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      extractRatBin (· / ·) ``HDiv.hDiv ``ratCast_div e a b
  | Div.div α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      extractRatBin (· / ·) ``Div.div ``ratCast_div e a b
  | HPow.hPow α _ γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then return none
      extractRatPow e a b
  | Pow.pow α _ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      extractRatPow e a b
  | _ =>
      let eBeta := e.headBeta
      if eBeta != e then
        return ← extractRatExpr eBeta
      let eCore ← whnfCore e
      if eCore != e then
        return ← extractRatExpr eCore
      return none
where
  extractRatBin (op : Rat → Rat → Rat) (realOpName lemmaName : Name) (e a b : Expr) :
      MetaM (Option (Rat × Expr)) := do
    let some (qa, ha) ← extractRatExpr a | return none
    let some (qb, hb) ← extractRatExpr b | return none
    let q := op qa qb
    let qExpr := mkRatExpr q
    let qApp ← mkAppM (match lemmaName with
      | ``ratCast_add => ``HAdd.hAdd
      | ``ratCast_sub => ``HSub.hSub
      | ``ratCast_mul => ``HMul.hMul
      | _ => ``HDiv.hDiv) #[mkRatExpr qa, mkRatExpr qb]
    let hq ← mkRatDecideEq qExpr qApp
    let hBin := mkAppN (mkConst lemmaName) #[mkRatExpr qa, mkRatExpr qb, a, b, ha, hb]
    let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qApp, hq, ← mkAppM realOpName #[a, b], hBin]
    checkRatCastProof q e hCast
  extractRatPow (e a b : Expr) : MetaM (Option (Rat × Expr)) := do
    let bTy ← whnf (← inferType b)
    if bTy.isConstOf ``Nat then
      let some (qa, ha) ← extractRatExpr a | return none
      let some n ← evalNatLit? b | return none
      let nLit := mkNatLit n
      if ← isDefEq nLit b then
        let q := qa ^ n
        let qExpr := mkRatExpr q
        let qPow ← mkAppM ``HPow.hPow #[mkRatExpr qa, nLit]
        let hq ← mkRatDecideEq qExpr qPow
        let hPow := mkApp4 (mkConst ``ratCast_pow) (mkRatExpr qa) a nLit ha
        let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qPow, hq, ← mkAppM ``HPow.hPow #[a, nLit], hPow]
        checkRatCastProof q e hCast
      else return none
    else if bTy.isConstOf ``Int then
      let some (qa, ha) ← extractRatExpr a | return none
      let some z ← evalIntLit? b | return none
      let zLit := toExpr z
      if ← isDefEq zLit b then
        let q := qa ^ z
        let qExpr := mkRatExpr q
        let qPow ← mkAppM ``HPow.hPow #[mkRatExpr qa, zLit]
        let hq ← mkRatDecideEq qExpr qPow
        let hPow := mkApp4 (mkConst ``ratCast_zpow) (mkRatExpr qa) a zLit ha
        let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qPow, hq, ← mkAppM ``HPow.hPow #[a, zLit], hPow]
        checkRatCastProof q e hCast
      else return none
    else
      return none

/-- Construct an `Expr` representing an `EvalConfig`. -/
def mkEvalConfigExpr (cfg : EvalConfig) : Expr :=
  mkAppN (mkConst ``EvalConfig.mk) #[
    mkNatLit cfg.prec,
    mkNatLit cfg.quadDepth,
    mkNatLit cfg.optSteps,
    mkNatLit cfg.rootSteps,
    mkNatLit cfg.gaussOrder,
    mkNatLit cfg.gaussRadius,
    mkNatLit cfg.gaussDepth,
    mkNatLit cfg.poissonTerms,
    mkNatLit cfg.gammaRadius,
    mkNatLit cfg.gammaDepth
  ]

/-- Evaluate a `Bool`-typed closed `Expr` in compiled `MetaM`. -/
def evalBoolExpr (e : Expr) : MetaM Bool :=
  unsafe evalExpr Bool (mkConst ``Bool) e

/-- Evaluate an `SInterval`-typed closed `Expr` in compiled `MetaM`. -/
def evalSIntervalExpr (e : Expr) : MetaM SInterval :=
  unsafe evalExpr SInterval (mkConst ``SInterval) e

/-- Evaluate an `EvalConfig`-typed closed `Expr` in compiled `MetaM`. -/
def evalConfigExpr (e : Expr) : MetaM EvalConfig :=
  unsafe evalExpr EvalConfig (mkConst ``EvalConfig) e

private partial def isPureTermFast? (tExpr : Expr) : MetaM Bool := do
  let t ← whnf tExpr
  if t.isAppOf ``Term.var || t.isAppOf ``Term.unitLit || t.isAppOf ``Term.ratLit ||
      t.isAppOf ``Term.pi || t.isAppOf ``Term.intLit || t.isAppOf ``Term.boolLit ||
      t.isAppOf ``Term.sboolLit then
    return true
  if t.isAppOf ``Term.integral01 || t.isAppOf ``Term.max01 || t.isAppOf ``Term.min01 ||
      t.isAppOf ``Term.argmax01 || t.isAppOf ``Term.argmin01 || t.isAppOf ``Term.forall01 ||
      t.isAppOf ``Term.exists01 || t.isAppOf ``Term.cutRoot || t.isAppOf ``Term.firstRoot then
    return false
  let fn := t.getAppFn
  let args := t.getAppArgs
  match fn.constName? with
  | some ``Term.lam => isPureTermFast? args[3]!
  | some ``Term.app => pure (← isPureTermFast? args[3]!) <&&> isPureTermFast? args[4]!
  | some ``Term.letE => pure (← isPureTermFast? args[3]!) <&&> isPureTermFast? args[4]!
  | some ``Term.pair => pure (← isPureTermFast? args[3]!) <&&> isPureTermFast? args[4]!
  | some ``Term.fst => isPureTermFast? args[3]!
  | some ``Term.snd => isPureTermFast? args[3]!
  | some ``Term.intToReal => isPureTermFast? args[1]!
  | some ``Term.intAdd | some ``Term.intSub | some ``Term.intMul
  | some ``Term.intLe | some ``Term.intEq =>
      pure (← isPureTermFast? args[1]!) <&&> isPureTermFast? args[2]!
  | some ``Term.ifBool =>
      pure (← isPureTermFast? args[2]!) <&&> pure (← isPureTermFast? args[3]!) <&&>
        isPureTermFast? args[4]!
  | some ``Term.natRec => pure (← isPureTermFast? args[3]!) <&&> isPureTermFast? args[4]!
  | some ``Term.unaryOp => isPureTermFast? args[2]!
  | some ``Term.binaryOp => pure (← isPureTermFast? args[2]!) <&&> isPureTermFast? args[3]!
  | some ``Term.powNat => isPureTermFast? args[2]!
  | some ``Term.ltReal | some ``Term.gtReal | some ``Term.sAnd | some ``Term.sOr =>
      pure (← isPureTermFast? args[1]!) <&&> isPureTermFast? args[2]!
  | some ``Term.sNot => isPureTermFast? args[1]!
  | some ``Term.deriv => pure (← isPureTermFast? args[1]!) <&&> isPureTermFast? args[2]!
  | some ``Term.nthDeriv => pure (← isPureTermFast? args[2]!) <&&> isPureTermFast? args[3]!
  | some ``Term.gaussianIntegral => isPureTermFast? args[1]!
  | some ``Term.gammaExpectation | some ``Term.poissonExpectation =>
      pure (← isPureTermFast? args[1]!) <&&> isPureTermFast? args[2]!
  | _ => return false

private def runTacticSyntaxOnMVar (mvar : MVarId) (tac : Syntax) : MetaM (List MVarId) :=
  Term.TermElabM.run' <| Term.withoutErrToSorry <|
    Lean.Elab.Tactic.run mvar (Lean.Elab.Tactic.evalTactic tac)

private def tryEvalTacticOnMVar (mvar : MVarId) (tac : Syntax) : MetaM Bool := do
  let saved ← saveState
  let oldMsgs ← Core.getMessageLog
  Core.setMessageLog {}
  try
    let goals ← runTacticSyntaxOnMVar mvar tac
    let newMsgs ← Core.getMessageLog
    if goals.isEmpty && !newMsgs.hasErrors then
      Core.setMessageLog (oldMsgs ++ newMsgs)
      return true
    restoreState saved
    Core.setMessageLog oldMsgs
    return false
  catch _ =>
    restoreState saved
    Core.setMessageLog oldMsgs
    return false

private partial def dischargeContinuousOnGoal (mvar : MVarId) : MetaM Unit := do
  let tac ← `(tactic|
      (try simp only [
        Smooth.Lang.Term.denote,
        Smooth.Lang.UnaryOp.denote,
        Smooth.Lang.BinaryOp.denote,
        Smooth.Lang.DenoteEnv.lookup,
        Smooth.Lang.denote_wk,
        Smooth.Lang.DenoteEnv.wk,
        Smooth.Lang.denote_wkClosed,
        Function.comp_apply
      ]);
      first
      | fun_prop
      | fun_prop (disch := (try intro _ hx; try simp only [Set.mem_Icc] at hx); (try norm_num at *); first | positivity | linarith | nlinarith)
      | fun_prop [Smooth.Tactic.continuousOn_erf_denote]
      | continuity)
  if ← tryEvalTacticOnMVar mvar tac.raw then
    return
  -- Parametric nested fallback: apply continuousOn_{sInf01,sSup01,integral01}_param
  let saved ← saveState
  try
    let simpTac ← `(tactic|
      simp only [
        Smooth.Lang.Term.denote,
        Smooth.Lang.UnaryOp.denote,
        Smooth.Lang.BinaryOp.denote,
        Smooth.Lang.DenoteEnv.lookup,
        Smooth.Lang.denote_wk,
        Smooth.Lang.DenoteEnv.wk,
        Smooth.Lang.denote_wkClosed,
        Function.comp_apply
      ])
    let goals ← runTacticSyntaxOnMVar mvar simpTac.raw
    if goals.isEmpty then return
    let g := goals.head!
    for lemmaName in [``continuousOn_sInf01_param, ``continuousOn_sSup01_param, ``continuousOn_integral01_param] do
      let savedLoop ← saveState
      try
        let subgoals ← g.apply (mkConst lemmaName)
        let subTac ← `(tactic|
          (try dsimp only);
          first
          | fun_prop
          | fun_prop (disch := (try intro _ hx; try simp only [Set.mem_prod, Set.mem_Icc] at hx); (try norm_num at *); first | positivity | linarith | nlinarith)
          | continuity)
        for sg in subgoals do
          if ← tryEvalTacticOnMVar sg subTac.raw then
            continue
          else
            throwError "subgoal failed"
        return
      catch _ =>
        restoreState savedLoop
    restoreState saved
  catch _ =>
    restoreState saved
  throwError "proveTermRegular: failed to discharge ContinuousOn side condition:{indentExpr (← mvar.getType)}"

private def dischargeDifferentiableOnGoal (mvar : MVarId) : MetaM Unit := do
  let tac ← `(tactic|
      (try simp only [
        Smooth.Lang.Term.denote,
        Smooth.Lang.UnaryOp.denote,
        Smooth.Lang.BinaryOp.denote,
        Smooth.Lang.DenoteEnv.lookup,
        Smooth.Lang.denote_wk,
        Smooth.Lang.DenoteEnv.wk,
        Smooth.Lang.denote_wkClosed,
        Function.comp_apply
      ]);
      first
      | fun_prop
      | fun_prop (disch := (try intro _ hx; try simp only [Set.mem_Ioo] at hx); (try norm_num at *); first | positivity | linarith | nlinarith))
  if ← tryEvalTacticOnMVar mvar tac.raw then
    return
  throwError "proveTermRegular: failed to discharge DifferentiableOn side condition:{indentExpr (← mvar.getType)}"

private def dischargeMonoOrAntiOnGoal (mvar : MVarId) : MetaM Unit := do
  let tacMono ← `(tactic|
      (try simp only [
        Smooth.Lang.Term.denote,
        Smooth.Lang.UnaryOp.denote,
        Smooth.Lang.BinaryOp.denote,
        Smooth.Lang.DenoteEnv.lookup,
        Smooth.Lang.denote_wk,
        Smooth.Lang.DenoteEnv.wk,
        Smooth.Lang.denote_wkClosed,
        Function.comp_apply
      ]);
      left;
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) <;>
        first
        | fun_prop
        | fun_prop (disch := (try intro _ hx; try simp only [Set.mem_Icc, interior_Icc, Set.mem_Ioo] at hx); (try norm_num at *); first | positivity | linarith | nlinarith)
        | (intro x hx; simp only [interior_Icc, Set.mem_Ioo] at hx; (try rw [deriv_sub] <;> try fun_prop); (try simp); (try norm_num at *); first | positivity | linarith [Real.neg_one_le_sin x, Real.sin_le_one x, Real.neg_one_le_cos x, Real.cos_le_one x]))
  if ← tryEvalTacticOnMVar mvar tacMono.raw then
    return
  let tacAnti ← `(tactic|
      (try simp only [
        Smooth.Lang.Term.denote,
        Smooth.Lang.UnaryOp.denote,
        Smooth.Lang.BinaryOp.denote,
        Smooth.Lang.DenoteEnv.lookup,
        Smooth.Lang.denote_wk,
        Smooth.Lang.DenoteEnv.wk,
        Smooth.Lang.denote_wkClosed,
        Function.comp_apply
      ]);
      right;
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) <;>
        first
        | fun_prop
        | fun_prop (disch := (try intro _ hx; try simp only [Set.mem_Icc, interior_Icc, Set.mem_Ioo] at hx); (try norm_num at *); first | positivity | linarith | nlinarith)
        | (intro x hx; simp only [interior_Icc, Set.mem_Ioo] at hx; (try rw [deriv_sub] <;> try fun_prop); (try simp); (try norm_num at *); linarith [Real.neg_one_le_sin x, Real.sin_le_one x, Real.neg_one_le_cos x, Real.cos_le_one x]))
  if ← tryEvalTacticOnMVar mvar tacAnti.raw then
    return
  throwError "proveTermRegular: failed to discharge MonotoneOn/AntitoneOn side condition:{indentExpr (← mvar.getType)}"

private def dischargeRootExistsGoal (mvar : MVarId) : MetaM Unit := do
  let tac ← `(tactic|
      (try simp only [
        Smooth.Lang.Term.denote,
        Smooth.Lang.UnaryOp.denote,
        Smooth.Lang.BinaryOp.denote,
        Smooth.Lang.DenoteEnv.lookup,
        Smooth.Lang.denote_wk,
        Smooth.Lang.DenoteEnv.wk,
        Smooth.Lang.denote_wkClosed,
        Function.comp_apply
      ]);
      first
      | exact ⟨1, ⟨zero_le_one, le_rfl⟩, by
          (try simp only [sub_nonpos, Real.cos_zero, Real.sin_zero, Real.exp_zero, Real.log_one]);
          (try norm_num);
          first
          | positivity
          | exact Real.cos_le_one 1
          | linarith [Real.cos_le_one 1, Real.neg_one_le_cos 1, Real.sin_le_one 1, Real.neg_one_le_sin 1]
          | linarith [Real.exp_one_lt_d9]
          | nlinarith⟩
      | exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
          (try simp only [sub_nonpos, Real.cos_zero, Real.sin_zero, Real.exp_zero, Real.log_one]);
          (try norm_num);
          first
          | positivity
          | exact Real.cos_le_one 0
          | linarith [Real.cos_le_one 0, Real.neg_one_le_cos 0, Real.sin_le_one 0, Real.neg_one_le_sin 0]
          | nlinarith⟩
      | exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
          (try simp only [sub_nonpos]);
          (try norm_num);
          first
          | positivity
          | linarith [Real.cos_le_one (1 / 2), Real.neg_one_le_cos (1 / 2), Real.sin_le_one (1 / 2), Real.neg_one_le_sin (1 / 2)]
          | nlinarith⟩)
  if ← tryEvalTacticOnMVar mvar tac.raw then
    return
  throwError "proveTermRegular: failed to discharge root existence side condition:{indentExpr (← mvar.getType)}"

private partial def proveTermRegularWithMVar (cfgExpr tExpr : Expr) (mvar : MVarId) : MetaM Unit := do
  let tExpr := (← instantiateMVars tExpr).consumeMData
  if ← isPureTermFast? tExpr then
    let tac ← `(tactic| exact Smooth.Lang.termRegularWith_of_isPureTerm _ (by decide) _ _ _ _)
    if ← tryEvalTacticOnMVar mvar tac.raw then
      return
  let tReduced ← do
    let fn := tExpr.getAppFn
    if fn.isConstOf ``Term.wk || !fn.isConst then whnf tExpr else pure tExpr
  let fn := tReduced.getAppFn
  let args := tReduced.getAppArgs
  match fn.constName? with
  | some ``Term.var | some ``Term.unitLit | some ``Term.ratLit | some ``Term.pi
  | some ``Term.intLit | some ``Term.boolLit | some ``Term.sboolLit =>
      mvar.assign (mkConst ``True.intro)
  | some ``Term.lam =>
      let (_, bodyMVar) ← mvar.introN 6
      proveTermRegularWithMVar cfgExpr args[3]! bodyMVar
  | some ``Term.app =>
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for app"
      proveTermRegularWithMVar cfgExpr args[3]! g1
      proveTermRegularWithMVar cfgExpr args[4]! g2
  | some ``Term.letE =>
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for letE"
      proveTermRegularWithMVar cfgExpr args[3]! g1
      proveTermRegularWithMVar cfgExpr args[4]! g2
  | some ``Term.pair =>
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for pair"
      proveTermRegularWithMVar cfgExpr args[3]! g1
      proveTermRegularWithMVar cfgExpr args[4]! g2
  | some ``Term.fst => proveTermRegularWithMVar cfgExpr args[3]! mvar
  | some ``Term.snd => proveTermRegularWithMVar cfgExpr args[3]! mvar
  | some ``Term.intToReal => proveTermRegularWithMVar cfgExpr args[1]! mvar
  | some ``Term.intAdd | some ``Term.intSub | some ``Term.intMul
  | some ``Term.intLe | some ``Term.intEq =>
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for int binop"
      proveTermRegularWithMVar cfgExpr args[1]! g1
      proveTermRegularWithMVar cfgExpr args[2]! g2
  | some ``Term.ifBool =>
      let [gc, gt, ge] ← mvar.apply (mkConst ``termRegularWith_ifBool_both)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for ifBool"
      proveTermRegularWithMVar cfgExpr args[2]! gc
      proveTermRegularWithMVar cfgExpr args[3]! gt
      proveTermRegularWithMVar cfgExpr args[4]! ge
  | some ``Term.natRec =>
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for natRec"
      proveTermRegularWithMVar cfgExpr args[3]! g1
      proveTermRegularWithMVar cfgExpr args[4]! g2
  | some ``Term.unaryOp => proveTermRegularWithMVar cfgExpr args[2]! mvar
  | some ``Term.binaryOp =>
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for binaryOp"
      proveTermRegularWithMVar cfgExpr args[2]! g1
      proveTermRegularWithMVar cfgExpr args[3]! g2
  | some ``Term.powNat => proveTermRegularWithMVar cfgExpr args[2]! mvar
  | some ``Term.ltReal | some ``Term.gtReal | some ``Term.sAnd | some ``Term.sOr =>
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for sbool binop"
      proveTermRegularWithMVar cfgExpr args[1]! g1
      proveTermRegularWithMVar cfgExpr args[2]! g2
  | some ``Term.sNot => proveTermRegularWithMVar cfgExpr args[1]! mvar
  | some ``Term.deriv =>
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for deriv"
      proveTermRegularWithMVar cfgExpr args[1]! g1
      proveTermRegularWithMVar cfgExpr args[2]! g2
  | some ``Term.nthDeriv =>
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for nthDeriv"
      proveTermRegularWithMVar cfgExpr args[2]! g1
      proveTermRegularWithMVar cfgExpr args[3]! g2
  | some ``Term.gaussianIntegral => proveTermRegularWithMVar cfgExpr args[1]! mvar
  | some ``Term.gammaExpectation | some ``Term.poissonExpectation =>
      let [g1, g2] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for expectation"
      proveTermRegularWithMVar cfgExpr args[1]! g1
      proveTermRegularWithMVar cfgExpr args[2]! g2
  | some ``Term.integral01 =>
      let [gf, gc] ← mvar.apply (mkConst ``termRegularWith_integral01_nil)
        | throwError "proveTermRegularWithMVar: integral01 only supported at top-level shape []"
      proveTermRegularWithMVar cfgExpr args[1]! gf
      dischargeContinuousOnGoal gc
  | some ``Term.max01 | some ``Term.min01 | some ``Term.argmax01
  | some ``Term.argmin01 | some ``Term.forall01 | some ``Term.exists01 =>
      let [gf, gc] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for compact op"
      proveTermRegularWithMVar cfgExpr args[1]! gf
      dischargeContinuousOnGoal gc
  | some ``Term.cutRoot =>
      let [gf, rest1] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for cutRoot"
      proveTermRegularWithMVar cfgExpr args[1]! gf
      let [gc, rest2] ← rest1.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for cutRoot (2)"
      dischargeContinuousOnGoal gc
      let [gd, rest3] ← rest2.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for cutRoot (3)"
      dischargeDifferentiableOnGoal gd
      let [gm, gr] ← rest3.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for cutRoot (4)"
      dischargeMonoOrAntiOnGoal gm
      dischargeRootExistsGoal gr
  | some ``Term.firstRoot =>
      let [gf, rest1] ← mvar.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for firstRoot"
      proveTermRegularWithMVar cfgExpr args[1]! gf
      let [gc, rest2] ← rest1.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for firstRoot (2)"
      dischargeContinuousOnGoal gc
      let [gd, gr] ← rest2.apply (mkConst ``And.intro)
        | throwError "proveTermRegularWithMVar: unexpected subgoals for firstRoot (3)"
      dischargeDifferentiableOnGoal gd
      dischargeRootExistsGoal gr
  | _ =>
      throwError "proveTermRegular: unsupported term constructor{indentExpr tReduced}"

/-- Automatically synthesize a proof of `TermRegular cfg [] t (fun _ => .nil)` for a closed
    `t : Term [] τ`. Uses the instant `termRegular_of_isPureTerm` fast path when `IsPureTerm t = true`,
    and structural decomposition + `fun_prop` / `continuity` otherwise. -/
def proveTermRegular (cfgExpr tExpr : Expr) : MetaM Expr := do
  let tType ← whnf (← inferType tExpr)
  let some τExpr := tType.getAppArgs[1]?
    | throwError "proveTermRegular: expected Term [] τ, got {tType}"
  let denNil := mkLambda `y .default (mkApp (mkConst ``DomPoint) mkNilShape) mkDenoteEnvNil
  if ← isPureTermFast? tExpr then
    let isPureApp := mkApp3 (mkConst ``IsPureTerm) mkNilSTy τExpr tExpr
    if ← isDefEq isPureApp (mkConst ``Bool.true) then
      let hPure ← mkEqRefl (mkConst ``Bool.true)
      return mkAppN (mkConst ``termRegular_of_isPureTerm)
        #[cfgExpr, mkNilShape, mkNilSTy, τExpr, tExpr, hPure, denNil]
  let goalTy := mkAppN (mkConst ``TermRegular) #[cfgExpr, mkNilShape, mkNilSTy, τExpr, tExpr, denNil]
  let mvar ← mkFreshExprMVar goalTy
  let [withMVar] ← mvar.mvarId!.apply (mkAppN (mkConst ``termRegular_closed_of_with) #[cfgExpr, τExpr, tExpr])
    | throwError "proveTermRegular: internal error applying termRegular_closed_of_with"
  proveTermRegularWithMVar cfgExpr tExpr withMVar
  instantiateMVars mvar

/-! ### Pretty Printing for `SInterval` -/

private def stripTrailingZeros (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (· == '0')).reverse

private def padLeftZeros (n : Nat) (s : String) : String :=
  if s.length >= n then s
  else String.ofList (List.replicate (n - s.length) '0') ++ s

private def ratToDecimalOutward (q : Rat) (roundUp : Bool) (digits : Nat := 10) : String :=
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

private def ratToDecimalString (q : Rat) (digits : Nat := 10) : String :=
  ratToDecimalOutward q false digits

private def formatEBound (p : Nat) (isUpper : Bool) : EBound → String
  | .negInf => "-∞"
  | .posInf => "+∞"
  | .finite z => ratToDecimalOutward (BinaryGrid.toRat p z) isUpper

/-- Pretty-print an `SInterval` at precision `p` using outward-rounded decimals. -/
def formatSInterval (p : Nat) (I : SInterval) : String :=
  if I.isEmpty then "∅ (empty)"
  else s!"[{formatEBound p false I.lo}, {formatEBound p true I.hi}]"

/-! ### Escalating Config Search & Verification -/

/-- Default sequence of escalating `EvalConfig`s tested in `MetaM` before running the kernel. -/
def defaultEscalationConfigs (includeHuge : Bool := false) : List EvalConfig :=
  let base : List EvalConfig :=
    [ { prec := 16, quadDepth := 3, optSteps := 16, rootSteps := 16 }
    , { prec := 20, quadDepth := 3, optSteps := 16, rootSteps := 24 }
    , { prec := 24, quadDepth := 4, optSteps := 32, rootSteps := 32 }
    , { prec := 28, quadDepth := 4, optSteps := 32, rootSteps := 32 }
    , { prec := 32, quadDepth := 5, optSteps := 48, rootSteps := 48,
        gaussOrder := 6, gaussDepth := 5, poissonTerms := 48 }
    , { prec := 36, quadDepth := 5, optSteps := 64, rootSteps := 64,
        gaussOrder := 6, gaussDepth := 5, poissonTerms := 64 }
    , { prec := 48, quadDepth := 6, optSteps := 96, rootSteps := 96,
        gaussOrder := 8, gaussDepth := 6, poissonTerms := 96 }
    ]
  if includeHuge then
    base ++ [{ prec := 64, quadDepth := 7, optSteps := 128, rootSteps := 128,
               gaussOrder := 8, gaussRadius := 8, gaussDepth := 6,
               poissonTerms := 128, gammaRadius := 24, gammaDepth := 5 }]
  else base

private def findPassingConfig (configs : List EvalConfig) (mkCheck : Expr → Expr) :
    MetaM (Option (EvalConfig × Expr × Expr)) := do
  for cfg in configs do
    let cfgExpr := mkEvalConfigExpr cfg
    let chkExpr := mkCheck cfgExpr
    if ← evalBoolExpr chkExpr then
      return some (cfg, cfgExpr, chkExpr)
  return none

private def mkBoolTrueProof (native : Bool) (chkExpr : Expr) : MetaM Expr := do
  if native then
    match ← nativeEqTrue `smooth_decide chkExpr (axiomDeclRange? := (← getRef)) with
    | .success proof => return proof
    | .notTrue => throwError "smooth_decide!: native evaluation returned false on {chkExpr}"
  else
    let expectedType ← mkEq chkExpr (mkConst ``Bool.true)
    let lemmaLevels := (collectLevelParams {} expectedType).params.toList
    let hRefl ← mkEqRefl (mkConst ``Bool.true)
    let lemmaName ← withOptions (Elab.async.set · false) do
      mkAuxLemma lemmaLevels expectedType hRefl
    return mkConst lemmaName (lemmaLevels.map .param)

private def diagnoseInterval (cfg : EvalConfig) (termExpr : Expr) (isSBool : Bool) : MetaM String := do
  let cfgExpr := mkEvalConfigExpr cfg
  let evalApp := mkApp2 (mkConst (if isSBool then ``evalClosedSBool else ``evalClosed)) cfgExpr termExpr
  let iv ← evalSIntervalExpr evalApp
  return formatSInterval cfg.prec iv

/-! ### Core Tactic Solvers -/

private def solveClosedBound (configs : List EvalConfig) (native : Bool)
    (tx _hx : Expr) (qLo qHi : Rat) (mkTargetProof : Expr → Expr → Expr) : MetaM Expr := do
  let qLoExpr := mkRatExpr qLo
  let qHiExpr := mkRatExpr qHi
  let mkCheck (cfgExpr : Expr) : Expr :=
    mkAppN (mkConst ``checkClosedBound) #[cfgExpr, tx, qLoExpr, qHiExpr]
  let some (_, cfgExpr, chkExpr) ← findPassingConfig configs mkCheck
    | let lastCfg := configs.getLastD {}
      let ivStr ← diagnoseInterval lastCfg tx false
      throwError "smooth_decide failed to certify bound [{ratToDecimalString qLo}, {ratToDecimalString qHi}]; computed enclosure at prec {lastCfg.prec}: {ivStr}"
  let hreg ← proveTermRegular cfgExpr tx
  let hchk ← mkBoolTrueProof native chkExpr
  let hmem := mkAppN (mkConst ``mem_Icc_of_checkClosedBound) #[cfgExpr, tx, qLoExpr, qHiExpr, hreg, hchk]
  let hlo := mkProj ``And 0 hmem
  let hhi := mkProj ``And 1 hmem
  return mkTargetProof hlo hhi

private def solveClosedLower (configs : List EvalConfig) (native : Bool)
    (tx hx lo : Expr) (qLo : Rat) (hLoEq : Expr) : MetaM Expr := do
  let qLoExpr := mkRatExpr qLo
  let mkCheck (cfgExpr : Expr) : Expr :=
    mkApp3 (mkConst ``checkClosedLower) cfgExpr tx qLoExpr
  let some (_, cfgExpr, chkExpr) ← findPassingConfig configs mkCheck
    | let lastCfg := configs.getLastD {}
      let ivStr ← diagnoseInterval lastCfg tx false
      throwError "smooth_decide failed to certify lower bound {ratToDecimalString qLo} ≤ ...; computed enclosure at prec {lastCfg.prec}: {ivStr}"
  let hreg ← proveTermRegular cfgExpr tx
  let hchk ← mkBoolTrueProof native chkExpr
  let hle := mkAppN (mkConst ``le_of_checkClosedLower) #[cfgExpr, tx, qLoExpr, hreg, hchk]
  let x := (← inferType hx).appArg!
  return mkAppN (mkConst ``reify_lower_rat_of_bound) #[tx, qLoExpr, lo, x, hLoEq, hx, hle]

private def solveClosedUpper (configs : List EvalConfig) (native : Bool)
    (tx hx hi : Expr) (qHi : Rat) (hHiEq : Expr) : MetaM Expr := do
  let qHiExpr := mkRatExpr qHi
  let mkCheck (cfgExpr : Expr) : Expr :=
    mkApp3 (mkConst ``checkClosedUpper) cfgExpr tx qHiExpr
  let some (_, cfgExpr, chkExpr) ← findPassingConfig configs mkCheck
    | let lastCfg := configs.getLastD {}
      let ivStr ← diagnoseInterval lastCfg tx false
      throwError "smooth_decide failed to certify upper bound ... ≤ {ratToDecimalString qHi}; computed enclosure at prec {lastCfg.prec}: {ivStr}"
  let hreg ← proveTermRegular cfgExpr tx
  let hchk ← mkBoolTrueProof native chkExpr
  let hle := mkAppN (mkConst ``le_of_checkClosedUpper) #[cfgExpr, tx, qHiExpr, hreg, hchk]
  let x := (← inferType hx).appArg!
  return mkAppN (mkConst ``reify_upper_rat_of_bound) #[tx, qHiExpr, x, hi, hHiEq, hx, hle]

private def solveClosedSBoolPos (configs : List EvalConfig) (native : Bool)
    (term proof : Expr) : MetaM Expr := do
  let mkCheck (cfgExpr : Expr) : Expr :=
    mkApp2 (mkConst ``checkClosedSBoolPos) cfgExpr term
  let some (_, cfgExpr, chkExpr) ← findPassingConfig configs mkCheck
    | let lastCfg := configs.getLastD {}
      let ivStr ← diagnoseInterval lastCfg term true
      throwError "smooth_decide failed to certify positivity of smooth boolean; computed enclosure at prec {lastCfg.prec}: {ivStr}"
  let hreg ← proveTermRegular cfgExpr term
  let hchk ← mkBoolTrueProof native chkExpr
  let hpos := mkAppN (mkConst ``pos_of_checkClosedSBoolPos) #[cfgExpr, term, hreg, hchk]
  return mkApp proof hpos

private def tryMatchSingleSideLe? (P : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr P with
  | LE.le α _ a b =>
      if ← isDefEq α (mkConst ``Real) then return some (a, b) else return none
  | GE.ge α _ a b =>
      if ← isDefEq α (mkConst ``Real) then return some (b, a) else return none
  | _ => return none

private def trySolveSpecialProp? (configs : List EvalConfig) (native : Bool) (P : Expr) :
    MetaM (Option Expr) := do
  match_expr P with
  | Membership.mem _ _ _ s x =>
      match_expr s with
      | Set.Ioo _ _ lo hi =>
          let (tlo, hlo) ← reifyRealExpr [] mkDenoteEnvNil lo
          let (tx, hx) ← reifyRealExpr [] mkDenoteEnvNil x
          let (thi, hhi) ← reifyRealExpr [] mkDenoteEnvNil hi
          let lt1 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tlo tx
          let lt2 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tx thi
          let term := mkApp3 (mkConst ``Term.sAnd) mkNilSTy lt1 lt2
          let pf := mkAppN (mkConst ``reify_mem_Ioo_of_pos)
            #[mkNilSTy, mkDenoteEnvNil, tlo, tx, thi, lo, x, hi, hlo, hx, hhi]
          return some (← solveClosedSBoolPos configs native term pf)
      | Set.Ioc _ _ lo hi =>
          let (tlo, hlo) ← reifyRealExpr [] mkDenoteEnvNil lo
          let (tx, hx) ← reifyRealExpr [] mkDenoteEnvNil x
          let (thi, hhi) ← reifyRealExpr [] mkDenoteEnvNil hi
          let lt1 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tlo tx
          let lt2 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tx thi
          let term := mkApp3 (mkConst ``Term.sAnd) mkNilSTy lt1 lt2
          let pf := mkAppN (mkConst ``reify_mem_Ioc_of_pos)
            #[mkNilSTy, mkDenoteEnvNil, tlo, tx, thi, lo, x, hi, hlo, hx, hhi]
          return some (← solveClosedSBoolPos configs native term pf)
      | Set.Ico _ _ lo hi =>
          let (tlo, hlo) ← reifyRealExpr [] mkDenoteEnvNil lo
          let (tx, hx) ← reifyRealExpr [] mkDenoteEnvNil x
          let (thi, hhi) ← reifyRealExpr [] mkDenoteEnvNil hi
          let lt1 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tlo tx
          let lt2 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tx thi
          let term := mkApp3 (mkConst ``Term.sAnd) mkNilSTy lt1 lt2
          let pf := mkAppN (mkConst ``reify_mem_Ico_of_pos)
            #[mkNilSTy, mkDenoteEnvNil, tlo, tx, thi, lo, x, hi, hlo, hx, hhi]
          return some (← solveClosedSBoolPos configs native term pf)
      | _ => return none
  | Ne α a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let (ta, ha) ← reifyRealExpr [] mkDenoteEnvNil a
      let (tb, hb) ← reifyRealExpr [] mkDenoteEnvNil b
      let lt1 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy ta tb
      let lt2 := mkApp3 (mkConst ``Term.ltReal) mkNilSTy tb ta
      let term := mkApp3 (mkConst ``Term.sOr) mkNilSTy lt1 lt2
      let pf := mkAppN (mkConst ``reify_ne_of_pos) #[mkNilSTy, mkDenoteEnvNil, ta, tb, a, b, ha, hb]
      return some (← solveClosedSBoolPos configs native term pf)
  | _ => return none

/-- Solve a bound goal (`x ∈ Set.Icc lo hi`, `lo ≤ x ∧ x ≤ hi`, `lo ≤ x`, `x ≤ hi`, etc.). -/
def smoothBoundCore (configs : List EvalConfig) (native : Bool) (P : Expr) : MetaM Expr := do
  let P := (← instantiateMVars P).consumeMData
  -- 1. One-sided bounds: `lo ≤ x` or `x ≤ hi` (or `≥`)
  if let some (a, b) ← tryMatchSingleSideLe? P then
    if let some (qLo, hLoEq) ← extractRatExpr a then
      if (← extractRatExpr b).isNone then
        let (tb, hb) ← reifyRealExpr [] mkDenoteEnvNil b
        return ← solveClosedLower configs native tb hb a qLo hLoEq
    if let some (qHi, hHiEq) ← extractRatExpr b then
      let (ta, ha) ← reifyRealExpr [] mkDenoteEnvNil a
      return ← solveClosedUpper configs native ta ha b qHi hHiEq
    if let some (qLo, hLoEq) ← extractRatExpr a then
      let (tb, hb) ← reifyRealExpr [] mkDenoteEnvNil b
      return ← solveClosedLower configs native tb hb a qLo hLoEq
    let res ← reifySBoolExpr [] mkDenoteEnvNil P
    return ← solveClosedSBoolPos configs native res.term res.proof
  -- 2. Two-sided `Set.Icc` / `lo ≤ x ∧ x ≤ hi`
  let gr ← reifyPropGoal P
  if gr.kind == .realIcc then
    if let (some qLo, some qHi) := (gr.loRat?, gr.hiRat?) then
      return ← solveClosedBound configs native gr.term gr.proof qLo qHi
        (fun hlo hhi => mkApp2 gr.proof hlo hhi)
    if let (some loExpr, some hiExpr) := (gr.lo?, gr.hi?) then
      if let (some (qLo, hLoEq), some (qHi, hHiEq)) ←
          pure (← extractRatExpr loExpr, ← extractRatExpr hiExpr) then
        return ← solveClosedBound configs native gr.term gr.proof qLo qHi fun hlo hhi =>
          let val := mkApp4 (mkConst ``Term.denote) mkNilSTy (mkConst ``STy.real) gr.term mkDenoteEnvNil
          let hlo' := mkAppN (mkConst ``reify_rat_le_of_eq) #[mkRatExpr qLo, loExpr, val, hLoEq, hlo]
          let hhi' := mkAppN (mkConst ``reify_le_rat_of_eq) #[mkRatExpr qHi, hiExpr, val, hHiEq, hhi]
          mkApp2 gr.proof hlo' hhi'
    let res ← reifySBoolExpr [] mkDenoteEnvNil P
    return ← solveClosedSBoolPos configs native res.term res.proof
  -- 3. Swapped conjunction `x ≤ hi ∧ lo ≤ x`
  match_expr P with
  | And p1 p2 =>
      if let (some (x1, hi), some (lo, x2)) := (← tryMatchSingleSideLe? p1, ← tryMatchSingleSideLe? p2) then
        if ← isDefEq x1 x2 then
          let (tx, hx) ← reifyRealExpr [] mkDenoteEnvNil x1
          if let (some (qLo, hLoEq), some (qHi, hHiEq)) := (← extractRatExpr lo, ← extractRatExpr hi) then
            return ← solveClosedBound configs native tx hx qLo qHi fun hlo hhi =>
              let hp1 := mkAppN (mkConst ``reify_upper_rat_of_bound) #[tx, mkRatExpr qHi, x1, hi, hHiEq, hx, hhi]
              let hp2 := mkAppN (mkConst ``reify_lower_rat_of_bound) #[tx, mkRatExpr qLo, lo, x1, hLoEq, hx, hlo]
              mkAppN (mkConst ``And.intro) #[p1, p2, hp1, hp2]
          let res ← reifySBoolExpr [] mkDenoteEnvNil P
          return ← solveClosedSBoolPos configs native res.term res.proof
  | _ => pure Unit.unit
  throwError "smooth_bound: expected a bound goal (x ∈ Set.Icc lo hi, lo ≤ x ∧ x ≤ hi, lo ≤ x, or x ≤ hi), got{indentExpr P}"

/-- Main solver for `smooth_decide` and `smooth_decide!`. -/
def smoothDecideCore (configs : List EvalConfig) (native : Bool) (P : Expr) : MetaM Expr := do
  let P := (← instantiateMVars P).consumeMData
  -- 1. Check one-sided bounds first (allows boundary equality via checkLowerRat / checkUpperRat)
  if let some (a, b) ← tryMatchSingleSideLe? P then
    if let some (qLo, hLoEq) ← extractRatExpr a then
      if (← extractRatExpr b).isNone then
        let (tb, hb) ← reifyRealExpr [] mkDenoteEnvNil b
        return ← solveClosedLower configs native tb hb a qLo hLoEq
    if let some (qHi, hHiEq) ← extractRatExpr b then
      let (ta, ha) ← reifyRealExpr [] mkDenoteEnvNil a
      return ← solveClosedUpper configs native ta ha b qHi hHiEq
    if let some (qLo, hLoEq) ← extractRatExpr a then
      let (tb, hb) ← reifyRealExpr [] mkDenoteEnvNil b
      return ← solveClosedLower configs native tb hb a qLo hLoEq
  -- 2. Check open/half-open intervals and `≠`
  if let some pf ← trySolveSpecialProp? configs native P then
    return pf
  -- 3. General reification via `reifyPropGoal`
  let gr ← reifyPropGoal P
  match gr.kind with
  | .realIcc =>
      if let (some qLo, some qHi) := (gr.loRat?, gr.hiRat?) then
        return ← solveClosedBound configs native gr.term gr.proof qLo qHi
          (fun hlo hhi => mkApp2 gr.proof hlo hhi)
      if let (some loExpr, some hiExpr) := (gr.lo?, gr.hi?) then
        if let (some (qLo, hLoEq), some (qHi, hHiEq)) ←
            pure (← extractRatExpr loExpr, ← extractRatExpr hiExpr) then
          return ← solveClosedBound configs native gr.term gr.proof qLo qHi fun hlo hhi =>
            let val := mkApp4 (mkConst ``Term.denote) mkNilSTy (mkConst ``STy.real) gr.term mkDenoteEnvNil
            let hlo' := mkAppN (mkConst ``reify_rat_le_of_eq) #[mkRatExpr qLo, loExpr, val, hLoEq, hlo]
            let hhi' := mkAppN (mkConst ``reify_le_rat_of_eq) #[mkRatExpr qHi, hiExpr, val, hHiEq, hhi]
            mkApp2 gr.proof hlo' hhi'
      let res ← reifySBoolExpr [] mkDenoteEnvNil P
      return ← solveClosedSBoolPos configs native res.term res.proof
  | _ =>
      return ← solveClosedSBoolPos configs native gr.term gr.proof

/-! ### User-Facing Tactics & Command -/

declare_config_elab elabEvalConfig Smooth.Lang.EvalConfig

private def elabEvalConfigInTerm (cfgStx : TSyntax ``Lean.Parser.Tactic.optConfig) :
    TermElabM EvalConfig := do
  let ref ← IO.mkRef ({} : EvalConfig)
  let dummyMVar ← mkFreshExprMVar none
  discard <| Lean.Elab.Tactic.run dummyMVar.mvarId! do
    ref.set (← elabEvalConfig cfgStx)
  ref.get

private def resolveConfigs (cfgStx : TSyntax ``Lean.Parser.Tactic.optConfig)
    (includeHuge : Bool := false) : TacticM (List EvalConfig) := do
  let hasUserArgs := !cfgStx.raw.getArgs.all (·.getArgs.isEmpty)
  if hasUserArgs then
    let cfg ← elabEvalConfig cfgStx
    return [cfg]
  else
    return defaultEscalationConfigs includeHuge

/-- Prove real-analysis inequalities, interval bounds, calculus/integral enclosures, and
    compact quantified propositions by kernel-checked interval/Taylor-jet reflection.

    Supports optional configuration overrides such as
    `smooth_decide (prec := 32) (quadDepth := 5) (optSteps := 64)`. -/
syntax (name := smoothDecideTactic) "smooth_decide" Lean.Parser.Tactic.optConfig : tactic

/-- Native-compiled variant of `smooth_decide` using `native_decide` (`Lean.ofReduceBool`) for
    heavy numerical workloads. -/
syntax (name := smoothDecideBangTactic) "smooth_decide!" Lean.Parser.Tactic.optConfig : tactic

/-- Specialized tactic for proving real interval bounds (`x ∈ Set.Icc lo hi`, `lo ≤ x ∧ x ≤ hi`,
    `lo ≤ x`, `x ≤ hi`) by kernel-checked interval reflection. -/
syntax (name := smoothBoundTactic) "smooth_bound" Lean.Parser.Tactic.optConfig : tactic

/-- Evaluate a closed `Smooth.Lang.Term [] .real` or `Term [] .sbool` (for instance
    `#smooth_eval smooth[ sqrt 2 ]`) and log its verified `SInterval` enclosure. -/
syntax (name := smoothEvalCmd) "#smooth_eval " Lean.Parser.Tactic.optConfig term : command

elab_rules : tactic
  | `(tactic| smooth_decide $cfgStx:optConfig) => withMainContext do
      let configs ← resolveConfigs cfgStx (includeHuge := false)
      closeMainGoalUsing `smooth_decide fun goal _ => smoothDecideCore configs false goal

elab_rules : tactic
  | `(tactic| smooth_decide! $cfgStx:optConfig) => withMainContext do
      let configs ← resolveConfigs cfgStx (includeHuge := true)
      closeMainGoalUsing `smooth_decide! fun goal _ => smoothDecideCore configs true goal

elab_rules : tactic
  | `(tactic| smooth_bound $cfgStx:optConfig) => withMainContext do
      let configs ← resolveConfigs cfgStx (includeHuge := false)
      closeMainGoalUsing `smooth_bound fun goal _ => smoothBoundCore configs false goal

elab_rules : command
  | `(command| #smooth_eval $cfgStx:optConfig $tStx:term) => liftTermElabM do
      let hasUserArgs := !cfgStx.raw.getArgs.all (·.getArgs.isEmpty)
      let cfg : EvalConfig ← if hasUserArgs then elabEvalConfigInTerm cfgStx else pure {}
      let tm ← Term.elabTerm tStx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let tm ← instantiateMVars tm
      let tmTy ← whnf (← inferType tm)
      let realTermTy := mkApp2 (mkConst ``Smooth.Lang.Term) mkNilSTy (mkConst ``STy.real)
      let sboolTermTy := mkApp2 (mkConst ``Smooth.Lang.Term) mkNilSTy (mkConst ``STy.sbool)
      let cfgExpr := mkEvalConfigExpr cfg
      if ← isDefEq tmTy realTermTy then
        let iv ← evalSIntervalExpr (mkApp2 (mkConst ``evalClosed) cfgExpr tm)
        logInfo m!"#smooth_eval (prec := {cfg.prec}): {formatSInterval cfg.prec iv}"
      else if ← isDefEq tmTy sboolTermTy then
        let iv ← evalSIntervalExpr (mkApp2 (mkConst ``evalClosedSBool) cfgExpr tm)
        let status :=
          if iv.isEmpty then "empty"
          else if iv.isPos then "true (> 0)"
          else if iv.isNeg then "false (< 0)"
          else "undetermined (straddles 0)"
        logInfo m!"#smooth_eval (prec := {cfg.prec}): {formatSInterval cfg.prec iv} [sbool: {status}]"
      else
        throwError "#smooth_eval: expected a closed `Term [] .real` or `Term [] .sbool`, got{indentExpr tmTy}"

end

/-! ### Smoke Tests & Axiom Hygiene Checks -/

section Tests

open Smooth.Lang

theorem smoke_sqrt2_mem_Icc :
    Real.sqrt 2 ∈ Set.Icc (1414213 / 1000000 : ℝ) (1414214 / 1000000) := by
  smooth_bound

theorem smoke_forall_exp_sub_id :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.exp x - x := by
  smooth_decide

theorem smoke_iteratedDeriv3_sin_exp :
    iteratedDeriv 3 (fun x => Real.sin (Real.exp x)) 0 ∈
      Set.Icc (-2525 / 1000 : ℝ) (-2524 / 1000) := by
  smooth_decide

theorem smoke_integral01_exp_neg_sq :
    (∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2))) ∈ Set.Icc (70 / 100 : ℝ) (79 / 100) := by
  smooth_decide

theorem smoke_config_override :
    Real.sqrt 2 ∈ Set.Icc (14142135 / 10000000 : ℝ) (14142136 / 10000000) := by
  smooth_decide (prec := 32) (quadDepth := 5) (optSteps := 64)

theorem smoke_one_sided_bound :
    (1414213 / 1000000 : ℝ) ≤ Real.sqrt 2 := by
  smooth_bound

theorem smoke_one_sided_upper :
    Real.cos 1 ≤ (0.6 : ℝ) := by
  smooth_bound

theorem smoke_arith_endpoints :
    Real.exp 1 ∈ Set.Icc (2 + 7 / 10 : ℝ) (2 + 8 / 10) := by
  smooth_bound

theorem smoke_and_bounds :
    (-((2525 : ℝ) / 1000)) ≤ iteratedDeriv 3 (fun x => Real.sin (Real.exp x)) 0 ∧
      iteratedDeriv 3 (fun x => Real.sin (Real.exp x)) 0 ≤ (-2524 / 1000 : ℝ) := by
  smooth_bound

theorem smoke_integral_Iab :
    (∫ x in (0 : ℝ)..2, Real.exp (-(x ^ 2))) ∈ Set.Icc (80 / 100 : ℝ) (96 / 100) := by
  smooth_decide

theorem smoke_forall_Iab_log :
    ∀ x ∈ Set.Icc (1 : ℝ) 2, 0 < Real.log x + 1 := by
  smooth_decide

theorem smoke_forall_nested_2d :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (x * y < 2) ∧ (x + y ∈ Set.Icc (-1 : ℝ) 3) := by
  smooth_decide

theorem smoke_exists_Icc01 :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, Real.cos x < x := by
  smooth_decide

theorem smoke_compound_sAnd :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.exp x - x) ∧
      ((∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2))) < 0.8) := by
  smooth_decide

theorem smoke_deriv_log :
    _root_.deriv (fun x => Real.log (x ^ 2 + 1)) 1 ∈ Set.Icc (99 / 100 : ℝ) (101 / 100) := by
  smooth_decide

theorem smoke_pi_bound :
    Real.pi ∈ Set.Icc (314159 / 100000 : ℝ) (314160 / 100000) := by
  smooth_bound

theorem smoke_open_interval_and_ne :
    Real.sqrt 2 ∈ Set.Ioo (1.4 : ℝ) 1.5 ∧ Real.exp 1 ≠ 2.7 := by
  constructor
  · smooth_decide
  · smooth_decide

theorem smoke_arctan_and_gamma :
    Real.arctan 1 ∈ Set.Icc (78 / 100 : ℝ) (79 / 100) ∧
      Real.Gamma (3 / 2 : ℝ) ∈ Set.Icc (88 / 100 : ℝ) (89 / 100) := by
  constructor
  · smooth_bound
  · smooth_bound

theorem smoke_swapped_and_ge_bounds :
    Real.sqrt 2 ≤ (1414214 / 1000000 : ℝ) ∧ (1414213 / 1000000 : ℝ) ≤ Real.sqrt 2 := by
  smooth_bound

theorem smoke_ge_bound :
    Real.sqrt 2 ≥ (1.4 : ℝ) := by
  smooth_bound

theorem smoke_compound_sOr :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, Real.exp x < 0) ∨
      ((∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2))) < 0.8) := by
  smooth_decide

theorem smoke_native_mode :
    Real.sqrt 2 ∈ Set.Icc (1414213 / 1000000 : ℝ) (1414214 / 1000000) := by
  smooth_decide!

theorem smoke_native_high_prec :
    Real.sqrt 2 ∈ Set.Icc (1414213562 / 1000000000 : ℝ) (1414213563 / 1000000000) := by
  smooth_decide!

#smooth_eval smooth[ sqrt 2 ]
#smooth_eval smooth[ forall01 (fun x => x < exp x) ]
#smooth_eval (prec := 32) smooth[ integral01 (fun x => exp (-(x ^ 2))) ]
#smooth_eval smooth[ deriv (fun x => sin (exp x)) 0 ]

private meta def assertExtractRat (stx : Lean.TSyntax `term) (expected : Rat) :
    Lean.Elab.Command.CommandElabM Unit :=
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm stx (some (Lean.mkConst ``Real))
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    let some (q, pf) ← Smooth.Tactic.extractRatExpr e
      | throwError "assertExtractRat failed on {e}"
    if q != expected then
      throwError "assertExtractRat: expected {expected}, got {q}"
    Lean.Meta.check pf
    let qExpr := Smooth.Tactic.mkRatExpr q
    let castExpr ← Lean.Meta.mkAppOptM ``Rat.cast #[some (Lean.mkConst ``Real), none, some qExpr]
    let expTy ← Lean.Meta.mkEq castExpr e
    let actTy ← Lean.Meta.inferType pf
    if !(← Lean.Meta.isDefEq actTy expTy) then
      throwError "assertExtractRat: proof type mismatch"

private meta def assertProveTermRegular (stx : Lean.TSyntax `term) :
    Lean.Elab.Command.CommandElabM Unit :=
  Lean.Elab.Command.liftTermElabM do
    let tm ← Lean.Elab.Term.elabTerm stx none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let tm ← Lean.instantiateMVars tm
    let cfgExpr := Smooth.Tactic.mkEvalConfigExpr {}
    let pf ← Smooth.Tactic.proveTermRegular cfgExpr tm
    Lean.Meta.check pf

local elab "#test_extract_rat_suite" : command => do
  assertExtractRat (← `((1414213 / 1000000 : ℝ))) (1414213 / 1000000)
  assertExtractRat (← `((-248 / 100 : ℝ))) (-248 / 100)
  assertExtractRat (← `((0.5 : ℝ))) (1 / 2)
  assertExtractRat (← `((3 : ℝ))) 3
  assertExtractRat (← `(-((2525 : ℝ) / 1000))) (-2525 / 1000)
  assertExtractRat (← `((2 : ℝ) ^ (-2 : ℤ) + (1 / 4 : ℝ))) (1 / 2)

#test_extract_rat_suite

local elab "#test_prove_regular " stx:term : command =>
  assertProveTermRegular stx

#test_prove_regular smooth[ max01 (fun x => sin x - x ^ 2) ]
#test_prove_regular smooth[ min01 (fun x => exp x + cos x) ]
#test_prove_regular smooth[ argmax01 (fun x => x - x ^ 2) ]
#test_prove_regular smooth[ argmin01 (fun x => (x - 0.5) ^ 2) ]
#test_prove_regular smooth[ cutRoot (fun x => cos x - x) ]
#test_prove_regular smooth[ firstRoot (fun x => cos x - x) ]
#test_prove_regular smooth[
  let p := (integral01 (fun x => x ^ 2), max01 (fun x => x));
  let s := p.1 + p.2;
  integral01 (fun t => s + t) ]
#test_prove_regular smooth[
  !(forall01 (fun x => x < exp x)) || (gtReal (integral01 (fun x => exp (-x))) 0) ]

private meta def assertStandardAxioms (thmNames : List Lean.Name) :
    Lean.Elab.Command.CommandElabM Unit := do
  for nm in thmNames do
    let axs ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms nm)
    for ax in axs do
      if ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
        throwError "theorem '{nm}' depends on non-standard axiom '{ax}'"

local elab "#check_smooth_decide_axioms" : command =>
  assertStandardAxioms [
    ``Smooth.Tactic.smoke_sqrt2_mem_Icc,
    ``Smooth.Tactic.smoke_forall_exp_sub_id,
    ``Smooth.Tactic.smoke_iteratedDeriv3_sin_exp,
    ``Smooth.Tactic.smoke_integral01_exp_neg_sq,
    ``Smooth.Tactic.smoke_config_override,
    ``Smooth.Tactic.smoke_one_sided_bound,
    ``Smooth.Tactic.smoke_one_sided_upper,
    ``Smooth.Tactic.smoke_arith_endpoints,
    ``Smooth.Tactic.smoke_and_bounds,
    ``Smooth.Tactic.smoke_integral_Iab,
    ``Smooth.Tactic.smoke_forall_Iab_log,
    ``Smooth.Tactic.smoke_forall_nested_2d,
    ``Smooth.Tactic.smoke_exists_Icc01,
    ``Smooth.Tactic.smoke_compound_sAnd,
    ``Smooth.Tactic.smoke_deriv_log,
    ``Smooth.Tactic.smoke_pi_bound,
    ``Smooth.Tactic.smoke_open_interval_and_ne,
    ``Smooth.Tactic.smoke_arctan_and_gamma,
    ``Smooth.Tactic.smoke_swapped_and_ge_bounds,
    ``Smooth.Tactic.smoke_ge_bound,
    ``Smooth.Tactic.smoke_compound_sOr
  ]

#check_smooth_decide_axioms

end Tests

end Smooth.Tactic
