module

public import Smooth.Lang.Eval
public import Smooth.Cert.Basic
public import Smooth.Cert.Generate
public import Smooth.Cert.Probability
public import Smooth.Tactic.Reify

/-!
# Reflection Checkers & Term Normalizer (`Smooth.Tactic.Reflect`)

Provides non-`meta` reflection checkers, dynamic certificate checkers (`checkMax01InIcc`,
`checkUniqueRootInIcc`, `checkFirstRootInIcc`), computable β-ζ-ι `Term` normalizer (`betaNorm`,
`betaNormSigma`), and parametric integral smoothness helpers imported both normally and at `meta`
phase by `Smooth.Tactic.SmoothDecide`.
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

theorem ratCast_mkRat (n : Int) (d : Nat) :
    ((mkRat n d : Rat) : ℝ) = (n : ℝ) / (d : ℝ) := by
  by_cases hd : d = 0
  · simp [hd]
  · exact Rat.cast_mkRat_of_ne_zero n (Nat.cast_ne_zero.mpr hd)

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
  ⟨.of_with hf, hcont, fun _ => by simpa [Smooth.Integral.ParamSmoothOn] using hcont⟩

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

/-! ### Dynamic Certificate Verification Helpers (`MetaM`-synthesized certs) -/

/-- Canonical interval enclosure function `SInterval → SInterval` induced by `tf`. -/
def termFunI (p : Nat) (tf : Term [] (.fn .real .real)) (I : SInterval) : SInterval :=
  Carrier.valInterval [] ((eval { prec := p } [] tf .nil) [] I)

/-- Canonical 1-derivative carrier enclosure induced by `tf`. -/
def termJet1 (p : Nat) (tf : Term [] (.fn .real .real)) (I : SInterval) : Carrier [1] :=
  (eval { prec := p } [] tf .nil) [1] (Carrier.varBox p 1 I)

/-- Canonical derivative interval enclosure `SInterval → SInterval` induced by `tf`. -/
def termDerivI (p : Nat) (tf : Term [] (.fn .real .real)) (I : SInterval) : SInterval :=
  Carrier.extractDeriv p 1 (termJet1 p tf I)

theorem mem_termFunI {p : Nat} {tf : Term [] (.fn .real .real)}
    (hreg : TermRegular { prec := p } [] tf (fun _ => .nil)) :
    ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SInterval.mem p (tf.denote .nil x) (termFunI p tf I) := by
  intro I x hx
  have hf := eval_sound { prec := p } [] tf Unit.unit .nil (fun _ => .nil) (EnvSound.nil _) hreg
  have harg : SInterval.mem p x I := hx
  exact (hf [] Unit.unit I (fun _ => x) rfl harg).soundAt_real

theorem soundAt_termJet1 {p : Nat} {tf : Term [] (.fn .real .real)}
    (hreg : TermRegular { prec := p } [] tf (fun _ => .nil)) :
    ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p [1] (termJet1 p tf I) (x, Unit.unit) (fun q => tf.denote .nil q.1) := by
  intro I x hx
  have hf := eval_sound { prec := p } [] tf Unit.unit .nil (fun _ => .nil) (EnvSound.nil _) hreg
  have harg : ValSound { prec := p } p [1] .real (x, Unit.unit) (Carrier.varBox p 1 I)
      (fun (t, _) => t) := by
    refine ⟨Carrier.soundAt_varBox 1 hx, fun _ => ⟨Set.univ, Filter.univ_mem, ?_⟩⟩
    exact contDiff_fst.contDiffOn
  exact (hf [1] (x, Unit.unit) (Carrier.varBox p 1 I) (fun (t, _) => t) rfl harg).1

theorem mem_termDerivI {p : Nat} {tf : Term [] (.fn .real .real)}
    (hreg : TermRegular { prec := p } [] tf (fun _ => .nil)) :
    ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SInterval.mem p (_root_.deriv (tf.denote .nil) x) (termDerivI p tf I) := by
  intro I x hx
  have hex := Carrier.soundAt_extractDeriv (soundAt_termJet1 hreg I x hx)
  simpa [termDerivI, SoundAt, iteratedDeriv_one] using hex

/-! ### Reflective Regularity from Jet Covers -/

/-- First-order jet of a closed smooth-Boolean function on an input box. -/
def termBoolJet1 (p : Nat) (tp : Term [] (.fn .real .sbool)) (I : SInterval) : Carrier [1] :=
  (eval { prec := p } [] tp .nil) [1] (Carrier.varBox p 1 I)

theorem soundAt_termBoolJet1 {p : Nat} {tp : Term [] (.fn .real .sbool)}
    (hreg : TermRegular { prec := p } [] tp (fun _ => .nil)) :
    ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p [1] (termBoolJet1 p tp I) (x, Unit.unit) (fun q => tp.denote .nil q.1) := by
  intro I x hx
  have hf := eval_sound { prec := p } [] tp Unit.unit .nil (fun _ => .nil) (EnvSound.nil _) hreg
  have harg : ValSound { prec := p } p [1] .real (x, Unit.unit) (Carrier.varBox p 1 I)
      (fun (t, _) => t) := by
    refine ⟨Carrier.soundAt_varBox 1 hx, fun _ => ⟨Set.univ, Filter.univ_mem, ?_⟩⟩
    exact contDiff_fst.contDiffOn
  exact (hf [1] (x, Unit.unit) (Carrier.varBox p 1 I) (fun (t, _) => t) rfl harg).1

/-- A closed grid cell as an interval. -/
def coverCell (c : Int × Int) : SInterval := ⟨.finite c.1, .finite c.2⟩

theorem mem_coverCell {p : Nat} {c : Int × Int} {x : ℝ}
    (h : x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2)) :
    SInterval.mem p x (coverCell c) :=
  ⟨by simpa only [coverCell, EBound.toEReal_finite, EReal.coe_le_coe_iff] using h.1,
   by simpa only [coverCell, EBound.toEReal_finite, EReal.coe_le_coe_iff] using h.2⟩

/-- Bisect a grid cell until `pred` holds on each leaf. Fuel `p` reaches unit grid cells from
    `[0, 2^p]`, so a failed leaf at that depth ends the search. -/
def genCoverFrom (pred : SInterval → Bool) : Nat → Int → Int → Option (List (Int × Int))
  | 0, lo, hi => if pred (coverCell (lo, hi)) then some [(lo, hi)] else none
  | n + 1, lo, hi =>
      if pred (coverCell (lo, hi)) then some [(lo, hi)]
      else
        let mid := (lo + hi) / 2
        if mid ≤ lo || hi ≤ mid then none
        else do
          let left ← genCoverFrom pred n lo mid
          let right ← genCoverFrom pred n mid hi
          pure (left ++ right)

def genCover01 (p : Nat) (pred : SInterval → Bool) : Option (List (Int × Int)) :=
  genCoverFrom pred p 0 (BinaryGrid.scale p)

def jetIsSmooth (p : Nat) (f : Term [] (.fn .real .real)) (I : SInterval) : Bool :=
  Carrier.isSmooth [1] (termJet1 p f I)

def boolJetIsSmooth (p : Nat) (f : Term [] (.fn .real .sbool)) (I : SInterval) : Bool :=
  Carrier.isSmooth [1] (termBoolJet1 p f I)

def derivIsNonneg (p : Nat) (f : Term [] (.fn .real .real)) (I : SInterval) : Bool :=
  (termDerivI p f I).lo.isNonneg

def derivIsNonpos (p : Nat) (f : Term [] (.fn .real .real)) (I : SInterval) : Bool :=
  Smooth.Root.isNonposInterval (termDerivI p f I)

def coverSmooth (p : Nat) (cells : List (Int × Int)) (f : Term [] (.fn .real .real)) : Bool :=
  Smooth.Optimize.isValidCover01 p cells && cells.all fun c => jetIsSmooth p f (coverCell c)

def coverSmoothSBool (p : Nat) (cells : List (Int × Int))
    (f : Term [] (.fn .real .sbool)) : Bool :=
  Smooth.Optimize.isValidCover01 p cells && cells.all fun c => boolJetIsSmooth p f (coverCell c)

/-- Smooth jets and a nonnegative derivative enclosure on every cell. -/
def coverMonotone (p : Nat) (cells : List (Int × Int)) (f : Term [] (.fn .real .real)) : Bool :=
  Smooth.Optimize.isValidCover01 p cells &&
    cells.all fun c => jetIsSmooth p f (coverCell c) && derivIsNonneg p f (coverCell c)

/-- Smooth jets and a nonpositive derivative enclosure on every cell. -/
def coverAntitone (p : Nat) (cells : List (Int × Int)) (f : Term [] (.fn .real .real)) : Bool :=
  Smooth.Optimize.isValidCover01 p cells &&
    cells.all fun c => jetIsSmooth p f (coverCell c) && derivIsNonpos p f (coverCell c)

def genCoverSmooth (p : Nat) (f : Term [] (.fn .real .real)) : Option (List (Int × Int)) :=
  genCover01 p (jetIsSmooth p f)

def genCoverSmoothSBool (p : Nat) (f : Term [] (.fn .real .sbool)) : Option (List (Int × Int)) :=
  genCover01 p (boolJetIsSmooth p f)

def genCoverMonotone (p : Nat) (f : Term [] (.fn .real .real)) : Option (List (Int × Int)) :=
  genCover01 p fun I => jetIsSmooth p f I && derivIsNonneg p f I

def genCoverAntitone (p : Nat) (f : Term [] (.fn .real .real)) : Option (List (Int × Int)) :=
  genCover01 p fun I => jetIsSmooth p f I && derivIsNonpos p f I

theorem contDiffAt_of_coverSmooth {p : Nat} {cells : List (Int × Int)}
    {f : Term [] (.fn .real .real)} (hpure : IsPureTerm f = true)
    (h : coverSmooth p cells f = true) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffAt ℝ 1 (f.denote .nil) x := by
  rcases Bool.and_eq_true_iff.1 h with ⟨hcov, hall⟩
  obtain ⟨c, hc, _, hcx⟩ := Smooth.Optimize.isValidCover01_sound hcov hx.1 hx.2
  have hs := soundAt_termJet1 (termRegular_of_isPureTerm f hpure _) (coverCell c) x
    (mem_coverCell hcx)
  exact (hs.2 (List.all_eq_true.mp hall c hc)).2.1.self_of_nhds

theorem continuousOn_of_coverSmooth {p : Nat} {cells : List (Int × Int)}
    {f : Term [] (.fn .real .real)} (hpure : IsPureTerm f = true)
    (h : coverSmooth p cells f = true) :
    ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1) :=
  fun _ hx => (contDiffAt_of_coverSmooth hpure h hx).continuousAt.continuousWithinAt

theorem differentiableOn_of_coverSmooth {p : Nat} {cells : List (Int × Int)}
    {f : Term [] (.fn .real .real)} (hpure : IsPureTerm f = true)
    (h : coverSmooth p cells f = true) :
    DifferentiableOn ℝ (f.denote .nil) (Set.Ioo (0 : ℝ) 1) :=
  fun _ hx => ((contDiffAt_of_coverSmooth hpure h (Set.Ioo_subset_Icc_self hx)).differentiableAt
    (by simp)).differentiableWithinAt

theorem continuousOn_of_coverSmoothSBool {p : Nat} {cells : List (Int × Int)}
    {f : Term [] (.fn .real .sbool)} (hpure : IsPureTerm f = true)
    (h : coverSmoothSBool p cells f = true) :
    ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  rcases Bool.and_eq_true_iff.1 h with ⟨hcov, hall⟩
  obtain ⟨c, hc, _, hcx⟩ := Smooth.Optimize.isValidCover01_sound hcov hx.1 hx.2
  have hs := soundAt_termBoolJet1 (termRegular_of_isPureTerm f hpure _) (coverCell c) x
    (mem_coverCell hcx)
  have hcd : ContDiffAt ℝ 1 (f.denote .nil) x :=
    (hs.2 (List.all_eq_true.mp hall c hc)).2.1.self_of_nhds
  exact hcd.continuousAt.continuousWithinAt

private theorem coverSmooth_of_coverSign {p : Nat} {cells : List (Int × Int)}
    {f : Term [] (.fn .real .real)} {q : SInterval → Bool}
    (hcov : Smooth.Optimize.isValidCover01 p cells = true)
    (hall : (cells.all fun c => jetIsSmooth p f (coverCell c) && q (coverCell c)) = true) :
    coverSmooth p cells f = true := by
  refine Bool.and_eq_true_iff.2 ⟨hcov, List.all_eq_true.2 fun c hc => ?_⟩
  exact (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hall c hc)).1

private theorem nonneg_of_lo_isNonneg' {p : Nat} {x : ℝ} {I : SInterval}
    (hn : I.lo.isNonneg = true) (hx : SInterval.mem p x I) : 0 ≤ x := by
  rcases hx with ⟨hlo, _⟩
  cases h : I.lo with
  | negInf => simp [h, EBound.isNonneg] at hn
  | posInf => simp [h] at hlo
  | finite a =>
      simp [h, EBound.isNonneg] at hn
      simp [h] at hlo
      have h0 : 0 ≤ BinaryGrid.value p a := by
        simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 a).2 hn
      exact h0.trans hlo

theorem monotoneOr_of_coverMonotone {p : Nat} {cells : List (Int × Int)}
    {f : Term [] (.fn .real .real)} (hpure : IsPureTerm f = true)
    (h : coverMonotone p cells f = true) :
    MonotoneOn (f.denote .nil) (Set.Icc (0 : ℝ) 1) ∨
      AntitoneOn (f.denote .nil) (Set.Icc (0 : ℝ) 1) := by
  rcases Bool.and_eq_true_iff.1 h with ⟨hcov, hall⟩
  have hs := coverSmooth_of_coverSign hcov hall
  refine Or.inl (monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (continuousOn_of_coverSmooth hpure hs) ?_ ?_)
  · simpa [interior_Icc] using differentiableOn_of_coverSmooth hpure hs
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨c, hc, _, hcx⟩ := Smooth.Optimize.isValidCover01_sound hcov hx.1.le hx.2.le
    exact nonneg_of_lo_isNonneg' (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hall c hc)).2
      (mem_termDerivI (termRegular_of_isPureTerm f hpure _) (coverCell c) x (mem_coverCell hcx))

theorem antitoneOr_of_coverAntitone {p : Nat} {cells : List (Int × Int)}
    {f : Term [] (.fn .real .real)} (hpure : IsPureTerm f = true)
    (h : coverAntitone p cells f = true) :
    MonotoneOn (f.denote .nil) (Set.Icc (0 : ℝ) 1) ∨
      AntitoneOn (f.denote .nil) (Set.Icc (0 : ℝ) 1) := by
  rcases Bool.and_eq_true_iff.1 h with ⟨hcov, hall⟩
  have hs := coverSmooth_of_coverSign hcov hall
  refine Or.inr (antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (continuousOn_of_coverSmooth hpure hs) ?_ ?_)
  · simpa [interior_Icc] using differentiableOn_of_coverSmooth hpure hs
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨c, hc, _, hcx⟩ := Smooth.Optimize.isValidCover01_sound hcov hx.1.le hx.2.le
    exact Smooth.Root.nonpos_of_isNonposInterval
      (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hall c hc)).2
      (mem_termDerivI (termRegular_of_isPureTerm f hpure _) (coverCell c) x (mem_coverCell hcx))

/-- Check that grid point `z ∈ [0, 1]` has a nonpositive function enclosure. -/
def rootWitness (p : Nat) (z : Int) (f : Term [] (.fn .real .real)) : Bool :=
  decide (0 ≤ z) && decide (z ≤ BinaryGrid.scale p) &&
    Smooth.Root.isNonposInterval (termFunI p f (SInterval.point z))

/-- Depth-first witness search that prunes cells whose enclosure is strictly positive. -/
def findRootWitnessLoop (p : Nat) (f : Term [] (.fn .real .real)) :
    Nat → List (Int × Int) → Option Int
  | 0, _ => none
  | _, [] => none
  | n + 1, (lo, hi) :: rest =>
      if (termFunI p f (coverCell (lo, hi))).isPos then findRootWitnessLoop p f n rest
      else
        let mid := (lo + hi) / 2
        if rootWitness p mid f then some mid
        else if mid ≤ lo || hi ≤ mid then findRootWitnessLoop p f n rest
        else findRootWitnessLoop p f n ((lo, mid) :: (mid, hi) :: rest)

def genRootWitness (p : Nat) (f : Term [] (.fn .real .real)) : Option Int :=
  if rootWitness p 0 f then some 0
  else if rootWitness p (BinaryGrid.scale p) f then some (BinaryGrid.scale p)
  else findRootWitnessLoop p f ((p + 1) ^ 2) [(0, BinaryGrid.scale p)]

theorem exists_nonpos_of_rootWitness {p : Nat} {z : Int} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true) (h : rootWitness p z f = true) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, f.denote .nil t ≤ 0 := by
  simp only [rootWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨h0, h1⟩, hn⟩
  refine ⟨BinaryGrid.value p z, ⟨?_, ?_⟩, ?_⟩
  · simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 z).2 h0
  · simpa [BinaryGrid.value_scale] using
      (BinaryGrid.value_le_value_iff p z (BinaryGrid.scale p)).2 h1
  · exact Smooth.Root.nonpos_of_isNonposInterval hn
      (mem_termFunI (termRegular_of_isPureTerm f hpure _) _ _
        ((SInterval.mem_point_iff p _ z).2 rfl))

/-- Combined kernel check for unique root in `[qLo, qHi]`:
    verifies tight root existence + monotonicity across enclosing grid `[uLo, uHi] ⊇ [qLo, qHi]`. -/
def checkUniqueRootInIcc (cert : Smooth.Cert.Root01Cert) (tf : Term [] (.fn .real .real))
    (qLo qHi : Rat) (uLo uHi : Int) : Bool :=
  let p := cert.p
  let fI := termFunI p tf
  let dfI := termDerivI p tf
  Smooth.Cert.checkCutRootCert cert fI dfI &&
    Smooth.Cert.checkLowerRat p (SInterval.point cert.bracket.1) qLo &&
    Smooth.Cert.checkUpperRat p (SInterval.point cert.bracket.2) qHi &&
    Smooth.Cert.checkUpperRat p (SInterval.point uLo) qLo &&
    Smooth.Cert.checkLowerRat p (SInterval.point uHi) qHi &&
    (Smooth.Root.isStrictPos (dfI ⟨.finite uLo, .finite uHi⟩) ||
     Smooth.Root.isStrictNeg (dfI ⟨.finite uLo, .finite uHi⟩))

theorem uniqueRoot_of_checkUniqueRootInIcc {cert : Smooth.Cert.Root01Cert}
    {tf : Term [] (.fn .real .real)} {qLo qHi : Rat} {uLo uHi : Int}
    (hreg : TermRegular { prec := cert.p } [] tf (fun _ => .nil))
    (hcont : ContinuousOn (tf.denote .nil) (Set.Icc (qLo : ℝ) (qHi : ℝ)))
    (hdiff : DifferentiableOn ℝ (tf.denote .nil) (Set.Ioo (qLo : ℝ) (qHi : ℝ)))
    (hchk : checkUniqueRootInIcc cert tf qLo qHi uLo uHi = true) :
    ∃! r, r ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) ∧ tf.denote .nil r = 0 := by
  simp only [checkUniqueRootInIcc, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hcut, hqLo⟩, hqHi⟩, huLo⟩, huHi⟩, hderivB⟩
  have hlo_r : (qLo : ℝ) ≤ BinaryGrid.value cert.p cert.bracket.1 :=
    Smooth.Cert.le_of_checkLowerRat hqLo
      ((SInterval.mem_point_iff cert.p (BinaryGrid.value cert.p cert.bracket.1) cert.bracket.1).2 rfl)
  have hhi_r : BinaryGrid.value cert.p cert.bracket.2 ≤ (qHi : ℝ) :=
    Smooth.Cert.le_of_checkUpperRat hqHi
      ((SInterval.mem_point_iff cert.p (BinaryGrid.value cert.p cert.bracket.2) cert.bracket.2).2 rfl)
  have huLo_r : BinaryGrid.value cert.p uLo ≤ (qLo : ℝ) :=
    Smooth.Cert.le_of_checkUpperRat huLo
      ((SInterval.mem_point_iff cert.p (BinaryGrid.value cert.p uLo) uLo).2 rfl)
  have huHi_r : (qHi : ℝ) ≤ BinaryGrid.value cert.p uHi :=
    Smooth.Cert.le_of_checkLowerRat huHi
      ((SInterval.mem_point_iff cert.p (BinaryGrid.value cert.p uHi) uHi).2 rfl)
  have hsub_br : Set.Icc (BinaryGrid.value cert.p cert.bracket.1)
      (BinaryGrid.value cert.p cert.bracket.2) ⊆ Set.Icc (qLo : ℝ) (qHi : ℝ) :=
    Set.Icc_subset_Icc hlo_r hhi_r
  have hsub_ioo : Set.Ioo (BinaryGrid.value cert.p cert.bracket.1)
      (BinaryGrid.value cert.p cert.bracket.2) ⊆ Set.Ioo (qLo : ℝ) (qHi : ℝ) :=
    Set.Ioo_subset_Ioo hlo_r hhi_r
  obtain ⟨r, ⟨hr_br, hr0⟩, _⟩ := Smooth.Cert.checkCutRootCert_sound
    (mem_termFunI hreg) (mem_termDerivI hreg)
    (hcont.mono hsub_br) (hdiff.mono hsub_ioo) hcut
  have hr_mem : r ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) := hsub_br hr_br
  have hdf_nz : ∀ c ∈ Set.Ioo (qLo : ℝ) (qHi : ℝ), _root_.deriv (tf.denote .nil) c ≠ 0 := by
    intro c hc
    have hc_u : SInterval.mem cert.p c ⟨.finite uLo, .finite uHi⟩ :=
      ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using huLo_r.trans hc.1.le,
       by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hc.2.le.trans huHi_r⟩
    have hc_df := mem_termDerivI hreg ⟨.finite uLo, .finite uHi⟩ c hc_u
    rcases Bool.or_eq_true_iff.1 hderivB with hpos | hneg
    · exact (Smooth.Root.pos_of_isStrictPos hpos hc_df).ne'
    · exact (Smooth.Root.neg_of_isStrictNeg hneg hc_df).ne
  refine ⟨r, ⟨hr_mem, hr0⟩, ?_⟩
  intro y ⟨hy_mem, hy0⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hsub1 : Set.Icc y r ⊆ Set.Icc (qLo : ℝ) (qHi : ℝ) := Set.Icc_subset_Icc hy_mem.1 hr_mem.2
    have hsub2 : Set.Ioo y r ⊆ Set.Ioo (qLo : ℝ) (qHi : ℝ) := Set.Ioo_subset_Ioo hy_mem.1 hr_mem.2
    obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope (tf.denote .nil) hlt (hcont.mono hsub1) (hdiff.mono hsub2)
    rw [hr0, hy0, sub_self, zero_div] at hdc
    exact hdf_nz c (hsub2 hc) hdc
  · have hsub1 : Set.Icc r y ⊆ Set.Icc (qLo : ℝ) (qHi : ℝ) := Set.Icc_subset_Icc hr_mem.1 hy_mem.2
    have hsub2 : Set.Ioo r y ⊆ Set.Ioo (qLo : ℝ) (qHi : ℝ) := Set.Ioo_subset_Ioo hr_mem.1 hy_mem.2
    obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope (tf.denote .nil) hlt (hcont.mono hsub1) (hdiff.mono hsub2)
    rw [hy0, hr0, sub_self, zero_div] at hdc
    exact hdf_nz c (hsub2 hc) hdc

/-- Canonical enclosure of the `k`-th derivative induced by `tf`. -/
def termIteratedDerivI (p k : Nat) (tf : Term [] (.fn .real .real)) (I : SInterval) : SInterval :=
  Carrier.extractDeriv p k ((eval { prec := p } [] tf .nil) [k] (Carrier.varBox p k I))

theorem mem_termIteratedDerivI {p k : Nat} {tf : Term [] (.fn .real .real)}
    (hreg : TermRegular { prec := p } [] tf (fun _ => .nil)) :
    ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SInterval.mem p (iteratedDeriv k (tf.denote .nil) x) (termIteratedDerivI p k tf I) := by
  intro I x hx
  have hf := eval_sound { prec := p } [] tf Unit.unit .nil (fun _ => .nil) (EnvSound.nil _) hreg
  have harg : ValSound { prec := p } p [k] .real (x, Unit.unit) (Carrier.varBox p k I)
      (fun (t, _) => t) := by
    refine ⟨Carrier.soundAt_varBox k hx, fun _ => ⟨Set.univ, Filter.univ_mem, ?_⟩⟩
    exact contDiff_fst.contDiffOn
  have hjet := (hf [k] (x, Unit.unit) (Carrier.varBox p k I) (fun (t, _) => t) rfl harg).1
  simpa [termIteratedDerivI, SoundAt] using Carrier.soundAt_extractDeriv hjet

/-- Unique-root check for a monotone function whose first derivative may vanish.
    The grid bracket `[a, b] ⊆ [qLo, qHi]` has a weak sign change. `cert.prefixCells` covers
    `[uLo, uHi] ⊇ [qLo, qHi]` with cells on which `f'` has one weak sign, and the `k`-th
    derivative is strictly signed on `[uLo, uHi]`. The last condition rules out an interval on
    which the monotone function is identically zero. -/
def checkUniqueRootByOrderInIcc (cert : Smooth.Cert.Root01Cert) (k : Nat)
    (tf : Term [] (.fn .real .real)) (qLo qHi : Rat) (uLo uHi : Int) : Bool :=
  let p := cert.p
  let a := cert.bracket.1
  let b := cert.bracket.2
  let fI := termFunI p tf
  let dfCell (c : Int × Int) := termDerivI p tf (Smooth.Optimize.cellInterval c.1 c.2)
  let dk := termIteratedDerivI p k tf ⟨.finite uLo, .finite uHi⟩
  Int.ble' a b &&
    Smooth.Cert.hasWeakSignChange (fI (SInterval.point a)) (fI (SInterval.point b)) &&
    Smooth.Cert.checkLowerRat p (SInterval.point a) qLo &&
    Smooth.Cert.checkUpperRat p (SInterval.point b) qHi &&
    Smooth.Cert.checkUpperRat p (SInterval.point uLo) qLo &&
    Smooth.Cert.checkLowerRat p (SInterval.point uHi) qHi &&
    decide (uLo < uHi) &&
    Smooth.Optimize.isValidCoverFrom uLo uHi cert.prefixCells &&
    (cert.prefixCells.all (fun c => Smooth.Root.isNonnegInterval (dfCell c)) ||
     cert.prefixCells.all (fun c => Smooth.Root.isNonposInterval (dfCell c))) &&
    (Smooth.Root.isStrictPos dk || Smooth.Root.isStrictNeg dk)

/-- Synthesize the derivative-sign cover used by `checkUniqueRootByOrderInIcc`. -/
def genUniqueRootOrderCert (p steps : Nat) (tf : Term [] (.fn .real .real))
    (a b uLo uHi : Int) : Option Smooth.Cert.Root01Cert :=
  let cover (pred : SInterval → Bool) :=
    Smooth.Cert.adaptiveCoverBetween uLo uHi (Int.ofNat steps) (fun I => pred (termDerivI p tf I))
  let cells := match cover Smooth.Root.isNonnegInterval with
    | some cells => some cells
    | none => cover Smooth.Root.isNonposInterval
  cells.map fun cells => ⟨p, (a, b), cells⟩

private theorem iteratedDeriv_eq_zero_of_eqOn_Ioo {f : ℝ → ℝ} {y r c : ℝ} (k : Nat)
    (hzero : ∀ x ∈ Set.Ioo y r, f x = 0) (hc : c ∈ Set.Ioo y r) :
    iteratedDeriv k f c = 0 := by
  have hev : f =ᶠ[nhds c] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hc.1 hc.2) hzero
  have hconst : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
    induction k with
    | zero => simp [iteratedDeriv_zero]
    | succ n ih => rw [iteratedDeriv_succ, ih]; simp
  rw [hev.iteratedDeriv_eq k, hconst]

theorem uniqueRoot_of_checkUniqueRootByOrderInIcc {cert : Smooth.Cert.Root01Cert} {k : Nat}
    {tf : Term [] (.fn .real .real)} {qLo qHi : Rat} {uLo uHi : Int}
    (hreg : TermRegular { prec := cert.p } [] tf (fun _ => .nil))
    (hcont : ContinuousOn (tf.denote .nil) (Set.Icc (qLo : ℝ) (qHi : ℝ)))
    (hdiff : DifferentiableOn ℝ (tf.denote .nil) (Set.Ioo (qLo : ℝ) (qHi : ℝ)))
    (hchk : checkUniqueRootByOrderInIcc cert k tf qLo qHi uLo uHi = true) :
    ∃! r, r ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) ∧ tf.denote .nil r = 0 := by
  rcases cert with ⟨p, ⟨a, b⟩, cells⟩
  simp only [checkUniqueRootByOrderInIcc, Bool.and_eq_true, Int.ble'_eq_true,
    decide_eq_true_eq] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hsignB⟩, hqLo⟩, hqHi⟩, huLo⟩, huHi⟩, hult⟩, hcov⟩, hdfB⟩, hdkB⟩
  dsimp only at hreg hab hsignB hqLo hqHi huLo huHi hcov hdfB hdkB
  set f := tf.denote .nil with hf
  have hpt (z : Int) : SInterval.mem p (BinaryGrid.value p z) (SInterval.point z) :=
    (SInterval.mem_point_iff p (BinaryGrid.value p z) z).2 rfl
  have hlo_a : (qLo : ℝ) ≤ BinaryGrid.value p a := Smooth.Cert.le_of_checkLowerRat hqLo (hpt a)
  have hb_hi : BinaryGrid.value p b ≤ (qHi : ℝ) := Smooth.Cert.le_of_checkUpperRat hqHi (hpt b)
  have hu_lo : BinaryGrid.value p uLo ≤ (qLo : ℝ) := Smooth.Cert.le_of_checkUpperRat huLo (hpt uLo)
  have hhi_u : (qHi : ℝ) ≤ BinaryGrid.value p uHi := Smooth.Cert.le_of_checkLowerRat huHi (hpt uHi)
  have hle : BinaryGrid.value p a ≤ BinaryGrid.value p b :=
    (BinaryGrid.value_le_value_iff p a b).2 hab
  have hsub : Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) ⊆
      Set.Icc (qLo : ℝ) (qHi : ℝ) := Set.Icc_subset_Icc hlo_a hb_hi
  have hmemU {x : ℝ} (hx : x ∈ Set.Icc (qLo : ℝ) (qHi : ℝ)) :
      SInterval.mem p x ⟨.finite uLo, .finite uHi⟩ :=
    ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hu_lo.trans hx.1,
     by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.2.trans hhi_u⟩
  have hcell {x : ℝ} (hx : x ∈ Set.Icc (qLo : ℝ) (qHi : ℝ)) :
      ∃ c ∈ cells, SInterval.mem p x (Smooth.Optimize.cellInterval c.1 c.2) := by
    obtain ⟨c, hc, _, hcx⟩ := Smooth.Cert.mem_of_isValidCoverFrom hult hcov
      (hu_lo.trans hx.1) (hx.2.trans hhi_u)
    exact ⟨c, hc, (Smooth.Optimize.mem_cellInterval_iff p x c.1 c.2).2 hcx⟩
  have hsign := Smooth.Cert.weakSign_of_hasWeakSignChange hsignB
    (mem_termFunI hreg _ _ (hpt a)) (mem_termFunI hreg _ _ (hpt b))
  obtain ⟨r, hr_br, hr0⟩ : ∃ r ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b), f r = 0 := by
    rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc hle (hcont.mono hsub) ⟨ha, hb⟩
    · exact intermediate_value_Icc' hle (hcont.mono hsub) ⟨hb, ha⟩
  have hr_mem := hsub hr_br
  have hdiff' : DifferentiableOn ℝ f (interior (Set.Icc (qLo : ℝ) (qHi : ℝ))) := by
    simpa [interior_Icc] using hdiff
  have hflat : ∀ {u v : ℝ}, u ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) → v ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) →
      u < v → f u = 0 → f v = 0 → ∀ x ∈ Set.Ioo u v, f x = 0 := by
    intro u v hu hv huv hfu hfv x hx
    have hxI : x ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) := ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩
    rcases Bool.or_eq_true_iff.1 hdfB with hnn | hnp
    · have hmono : MonotoneOn f (Set.Icc (qLo : ℝ) (qHi : ℝ)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont hdiff' fun z hz => by
          obtain ⟨c, hc, hcz⟩ := hcell (interior_subset hz)
          exact Smooth.Root.nonneg_of_isNonnegInterval (List.all_eq_true.1 hnn c hc)
            (mem_termDerivI hreg _ z hcz)
      exact le_antisymm (by simpa [hfv] using hmono hxI hv hx.2.le)
        (by simpa [hfu] using hmono hu hxI hx.1.le)
    · have hanti : AntitoneOn f (Set.Icc (qLo : ℝ) (qHi : ℝ)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont hdiff' fun z hz => by
          obtain ⟨c, hc, hcz⟩ := hcell (interior_subset hz)
          exact Smooth.Root.nonpos_of_isNonposInterval (List.all_eq_true.1 hnp c hc)
            (mem_termDerivI hreg _ z hcz)
      exact le_antisymm (by simpa [hfu] using hanti hu hxI hx.1.le)
        (by simpa [hfv] using hanti hxI hv hx.2.le)
  have hno_pair : ∀ {u v : ℝ}, u ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) → v ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) →
      u < v → f u = 0 → f v = 0 → False := by
    intro u v hu hv huv hfu hfv
    obtain ⟨c, hc⟩ := exists_between huv
    have hcI : c ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) := ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩
    have hk0 := iteratedDeriv_eq_zero_of_eqOn_Ioo k (hflat hu hv huv hfu hfv) hc
    have hkMem := mem_termIteratedDerivI (k := k) hreg _ c (hmemU hcI)
    rcases Bool.or_eq_true_iff.1 hdkB with hpos | hneg
    · exact (Smooth.Root.pos_of_isStrictPos hpos hkMem).ne' hk0
    · exact (Smooth.Root.neg_of_isStrictNeg hneg hkMem).ne hk0
  refine ⟨r, ⟨hr_mem, hr0⟩, ?_⟩
  rintro y ⟨hy_mem, hy0⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hno_pair hy_mem hr_mem hlt hy0 hr0
  · exact hno_pair hr_mem hy_mem hlt hr0 hy0

theorem uniqueRoot_bounds_congr {f : ℝ → ℝ} {qLo qHi : Rat} {lo hi : ℝ}
    (hlo : (qLo : ℝ) = lo) (hhi : (qHi : ℝ) = hi)
    (h : ∃! r, r ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) ∧ f r = 0) :
    ∃! r, r ∈ Set.Icc lo hi ∧ f r = 0 := by
  rw [← hlo, ← hhi]
  exact h

theorem uniqueRoot_of_denote_eq {tf₁ tf₂ : Term [] (.fn .real .real)} {lo hi : ℝ}
    (hden : tf₁.denote .nil = tf₂.denote .nil)
    (h : ∃! r, r ∈ Set.Icc lo hi ∧ tf₁.denote .nil r = 0) :
    ∃! r, r ∈ Set.Icc lo hi ∧ tf₂.denote .nil r = 0 :=
  hden ▸ h

/-- Combined kernel check for `Max01Cert` against target rational interval `[qLo, qHi]`. -/
def checkMax01InIcc (cert : Smooth.Cert.Max01Cert) (tf : Term [] (.fn .real .real))
    (qLo qHi : Rat) : Bool :=
  Smooth.Cert.checkMax01Cert cert (termFunI cert.p tf) &&
    decide (qLo ≤ cert.lo) && decide (cert.hi ≤ qHi)

theorem mem_Icc_of_checkMax01InIcc {cert : Smooth.Cert.Max01Cert}
    {tf : Term [] (.fn .real .real)} {qLo qHi : Rat}
    (hreg : TermRegular { prec := cert.p } [] tf (fun _ => .nil))
    (hchk : checkMax01InIcc cert tf qLo qHi = true) :
    (Term.max01 tf).denote .nil ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) := by
  simp only [checkMax01InIcc, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hmax, hlo⟩, hhi⟩
  have hmem := Smooth.Cert.checkMax01Cert_sound (mem_termFunI hreg) hmax
  refine ⟨(by exact_mod_cast hlo : (qLo : ℝ) ≤ (cert.lo : ℝ)).trans hmem.1,
          hmem.2.trans (by exact_mod_cast hhi : (cert.hi : ℝ) ≤ (qHi : ℝ))⟩

/-- Negate a function term `tf : Term [] (.fn .real .real)` for `min01 = -max01 (-f)`. -/
def negRealFn (tf : Term [] (.fn .real .real)) : Term [] (.fn .real .real) :=
  .lam (.unaryOp .neg (.app (.wkClosed tf) (.var .here)))

theorem mem_Icc_of_checkMin01InIcc {cert : Smooth.Cert.Max01Cert}
    {tf : Term [] (.fn .real .real)} {qLo qHi : Rat}
    (hreg : TermRegular { prec := cert.p } [] (negRealFn tf) (fun _ => .nil))
    (hchk : checkMax01InIcc cert (negRealFn tf) (-qHi) (-qLo) = true) :
    (Term.min01 tf).denote .nil ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) := by
  simp only [checkMax01InIcc, Smooth.Cert.checkMax01Cert, Bool.and_eq_true, List.all_eq_true,
    Int.ble'_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hcov, hall⟩, hw0⟩, hw1⟩, hlow⟩, hqlo_c⟩, hchi_q⟩
  have hfI := mem_termFunI hreg
  have hden_neg : ∀ x : ℝ, (negRealFn tf).denote .nil x = -(tf.denote .nil x) := fun x => by
    simp [negRealFn, Term.denote, UnaryOp.denote, DenoteEnv.lookup, denote_wkClosed]
  have hlower : ∀ x ∈ Set.Icc (0 : ℝ) 1, (qLo : ℝ) ≤ tf.denote .nil x := by
    intro x hx
    obtain ⟨c, hc_mem, _, hcx⟩ := Smooth.Optimize.isValidCover01_sound hcov hx.1 hx.2
    have hmem := hfI (Smooth.Optimize.cellInterval c.1 c.2) x
      ((Smooth.Optimize.mem_cellInterval_iff cert.p x c.1 c.2).2 hcx)
    have hle := Smooth.Cert.le_of_checkUpperRat (hall c hc_mem) hmem
    rw [hden_neg x] at hle
    have hchi_r : (cert.hi : ℝ) ≤ ((-qLo : Rat) : ℝ) := by exact_mod_cast hchi_q
    push_cast at hchi_r
    linarith
  have hw_01 : BinaryGrid.value cert.p cert.witness ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff cert.p 0 cert.witness).2 hw0,
     by simpa [BinaryGrid.value_scale] using
       (BinaryGrid.value_le_value_iff cert.p cert.witness (BinaryGrid.scale cert.p)).2 hw1⟩
  have hfw_mem : SInterval.mem cert.p ((negRealFn tf).denote .nil (BinaryGrid.value cert.p cert.witness))
      (termFunI cert.p (negRealFn tf) (SInterval.point cert.witness)) :=
    hfI _ _ ((SInterval.mem_point_iff cert.p (BinaryGrid.value cert.p cert.witness) cert.witness).2 rfl)
  have hfw_le : tf.denote .nil (BinaryGrid.value cert.p cert.witness) ≤ (qHi : ℝ) := by
    have hle := Smooth.Cert.le_of_checkLowerRat hlow hfw_mem
    rw [hden_neg] at hle
    have hqlo_r : ((-qHi : Rat) : ℝ) ≤ (cert.lo : ℝ) := by exact_mod_cast hqlo_c
    push_cast at hqlo_r
    linarith
  have hne : ((tf.denote .nil) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨tf.denote .nil 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd : BddBelow ((tf.denote .nil) '' Set.Icc (0 : ℝ) 1) :=
    ⟨(qLo : ℝ), by rintro _ ⟨x, hx, rfl⟩; exact hlower x hx⟩
  change sInf ((tf.denote .nil) '' Set.Icc (0 : ℝ) 1) ∈ Set.Icc (qLo : ℝ) (qHi : ℝ)
  refine ⟨le_csInf hne ?_, (csInf_le hbdd ⟨_, hw_01, rfl⟩).trans hfw_le⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hlower x hx

/-- Combined kernel check for `firstRoot` certificate against target interval `[qLo, qHi]`. -/
def checkFirstRootInIcc (cert : Smooth.Cert.Root01Cert) (tf : Term [] (.fn .real .real))
    (qLo qHi : Rat) : Bool :=
  Smooth.Cert.checkFirstRootCert cert (termFunI cert.p tf) &&
    Smooth.Cert.checkRealBound cert.p ⟨.finite cert.bracket.1, .finite cert.bracket.2⟩ qLo qHi

theorem mem_Icc_of_checkFirstRootInIcc {cert : Smooth.Cert.Root01Cert}
    {tf : Term [] (.fn .real .real)} {qLo qHi : Rat}
    (hreg : TermRegular { prec := cert.p } [] tf (fun _ => .nil))
    (hcont : ContinuousOn (tf.denote .nil) (Set.Icc (0 : ℝ) 1))
    (hchk : checkFirstRootInIcc cert tf qLo qHi = true) :
    (Term.firstRoot tf).denote .nil ∈ Set.Icc (qLo : ℝ) (qHi : ℝ) := by
  simp only [checkFirstRootInIcc, Bool.and_eq_true] at hchk
  rcases hchk with ⟨hfr, hbound⟩
  have hres := Smooth.Cert.checkFirstRootCert_sound (mem_termFunI hreg) hcont hfr
  have hbr := hres.2.1
  have hmem : SInterval.mem cert.p (sInf { x ∈ Set.Icc (0 : ℝ) 1 | tf.denote .nil x ≤ 0 })
      ⟨.finite cert.bracket.1, .finite cert.bracket.2⟩ :=
    ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hbr.1,
     by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hbr.2⟩
  exact Smooth.Cert.mem_Icc_of_checkRealBound hbound hmem

theorem mem_Icc_of_denote_eq {t₁ t₂ : Term [] .real} {lo hi : ℝ}
    (hden : t₁.denote .nil = t₂.denote .nil)
    (h : t₁.denote .nil ∈ Set.Icc lo hi) :
    t₂.denote .nil ∈ Set.Icc lo hi :=
  hden ▸ h

theorem pos_of_denote_eq {t₁ t₂ : Term [] .sbool}
    (hden : t₁.denote .nil = t₂.denote .nil)
    (h : 0 < t₁.denote .nil) :
    0 < t₂.denote .nil :=
  hden ▸ h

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

/-! ### Parametric `IntegralSmoothCond` Helpers (`integral01` inside `deriv` / `nthDeriv`) -/

private theorem uniformPartition_ne_nil' (p depth : Nat) :
    Smooth.Integral.uniformPartition depth 0 (BinaryGrid.scale p) ≠ [] := by
  have hpart := Smooth.Integral.isValidPartition_uniformPartition depth (BinaryGrid.scale_pos p).le
  intro hemp
  rw [hemp] at hpart
  simp only [Smooth.Integral.isValidPartition, decide_eq_true_eq] at hpart
  have hpos := BinaryGrid.scale_pos p
  omega

private theorem foldl_add_smooth_false_of_acc' {d : Nat} {ds : Shape} {α : Type}
    (step : α → Carrier (d :: ds)) (xs : List α) {acc : Carrier (d :: ds)}
    (hacc : acc.smooth = false) :
    (xs.foldl (fun a x => Carrier.add (d :: ds) a (step x)) acc).smooth = false := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons _ _ ih =>
      simp only [List.foldl_cons]
      exact ih (by simp [Carrier.add, Jet.smooth_ofFn, hacc])

private theorem sumRiemannCellsCarrier_smooth_false' {p d : Nat} {ds : Shape}
    {f : SInterval → Carrier (d :: ds)} {cells : List (Int × Int)} (hne : cells ≠ [])
    (hns : ∀ c ∈ cells, (f ⟨.finite c.1, .finite c.2⟩).smooth = false) :
    (Smooth.Integral.sumRiemannCellsCarrier p (d :: ds) f cells).smooth = false := by
  cases cells with
  | nil => exact absurd rfl hne
  | cons c rest =>
      simp only [Smooth.Integral.sumRiemannCellsCarrier, List.foldl_cons]
      refine foldl_add_smooth_false_of_acc' _ rest ?_
      simp [Carrier.add, Smooth.Integral.riemannCellCarrier, Jet.smooth_ofFn, hns c (by simp)]

private theorem sumTaylorCellsCarrier_smooth_false' {p n d : Nat} {ds : Shape}
    {fMid : Int → Int → Carrier (n :: d :: ds)}
    {fCell : Int → Int → Carrier ((n + 1) :: d :: ds)}
    {cells : List (Int × Int)} (hne : cells ≠ [])
    (hns : ∀ c ∈ cells,
      (fMid c.1 c.2).smooth = false ∧
      (fCell c.1 c.2).smooth = false ∧
      ((fCell c.1 c.2).get ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth = false) :
    (Smooth.Integral.sumTaylorCellsCarrier p n (d :: ds) fMid fCell cells).smooth = false := by
  cases cells with
  | nil => exact absurd rfl hne
  | cons c rest =>
      simp only [Smooth.Integral.sumTaylorCellsCarrier, List.foldl_cons]
      refine foldl_add_smooth_false_of_acc' _ rest ?_
      obtain ⟨hmf, _, hc0f⟩ := hns c (by simp)
      have hjf : (Smooth.Integral.jetAndSubJetsSmooth (fMid c.1 c.2) &&
          Smooth.Integral.jetAndSubJetsSmooth (fCell c.1 c.2)) = false := by
        simp [Smooth.Integral.jetAndSubJetsSmooth, hmf]
      simp only [Carrier.add, Jet.smooth_ofFn, Smooth.Integral.taylorQuadCellCarrier, hjf,
        Bool.false_eq_true, ↓reduceIte, hc0f, Smooth.Integral.nonsmoothCarrier, Bool.and_false]

private theorem allUpTo_eq_true' (p : Nat → Bool) (n : Nat) :
    allUpTo p n = true ↔ ∀ k : Nat, k < n → p k = true := by
  induction n with
  | zero => simp [allUpTo]
  | succ n ih =>
      simp only [allUpTo, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hn, hk⟩ k h
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | rfl
        · exact hk k hlt
        · exact hn
      · intro h
        exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

private theorem isFullySmooth_iff' {d : Nat} {ds : Shape} (j : Carrier (d :: ds)) :
    Carrier.isFullySmooth (d :: ds) j = true ↔
      j.smooth = true ∧
      ∀ k : Fin (d + 1), Carrier.isFullySmooth ds (j.get k) = true := by
  simp only [Carrier.isFullySmooth, Bool.and_eq_true, allUpTo_eq_true']
  constructor
  · rintro ⟨hsm, hsub⟩
    exact ⟨hsm, fun k => by simpa [k.2] using hsub k.1 k.2⟩
  · rintro ⟨hsm, hsub⟩
    exact ⟨hsm, fun k hk => by simpa [hk] using hsub ⟨k, hk⟩⟩

private theorem isFullySmooth_liftPrefix' (ext s : Shape) (c : Carrier s)
    (h : Carrier.isFullySmooth (ext ++ s) (Carrier.liftPrefix ext s c) = true) :
    Carrier.isFullySmooth s c = true := by
  induction ext with
  | nil => exact h
  | cons d ds ih =>
      unfold Carrier.liftPrefix at h
      dsimp only at h
      by_cases hsm : Carrier.isSmooth (ds ++ s) (Carrier.liftPrefix ds s c) = true
      · simp only [hsm, ↓reduceIte] at h
        have h0 := ((isFullySmooth_iff' _).1 h).2 ⟨0, Nat.zero_lt_succ d⟩
        simp only [Carrier.lift, Jet.get_ofFn, ↓reduceIte] at h0
        exact ih h0
      · have hsm' : Carrier.isSmooth (ds ++ s) (Carrier.liftPrefix ds s c) = false :=
          Bool.eq_false_iff.mpr hsm
        simp only [hsm', Bool.false_eq_true, ↓reduceIte] at h
        have hs0 := Carrier.isSmooth_of_isFullySmooth h
        simp [Carrier.isSmooth, Jet.smooth_ofFn] at hs0

/-- De Bruijn numeric index of a variable `Member τ Γ`. -/
def memberToNat : {τ : STy} → {Γ : List STy} → Member τ Γ → Nat
  | _, _, .here => 0
  | _, _, .there m => memberToNat m + 1

theorem memberToNat_inj {Γ : List STy} {m m' : Member .real Γ}
    (h : memberToNat m = memberToNat m') : m' = m := by
  induction m with
  | here =>
      cases m' with
      | here => rfl
      | there _ => simp [memberToNat] at h
  | there m₁ ih =>
      cases m' with
      | here => simp [memberToNat] at h
      | there m'₁ =>
          simp only [memberToNat, Nat.add_right_cancel_iff] at h
          exact congrArg Member.there (ih h)

/-- Check variable identity against a target `.real` de Bruijn variable `m`. -/
def isSameRealVar {Γ : List STy} (m m' : Member .real Γ) : Bool :=
  memberToNat m == memberToNat m'

theorem isSameRealVar_eq {Γ : List STy} {m m' : Member .real Γ}
    (h : isSameRealVar m m' = true) : m' = m :=
  memberToNat_inj (beq_iff_eq.mp h)

/-- Boolean check whether `m : Member .real Γ` appears in a strict nonsmoothness-propagating
    subposition of `t : Term Γ .real`. -/
def usesVarStrictly : {Γ : List STy} → Member .real Γ → Term Γ .real → Bool
  | _, m, .var m' => isSameRealVar m m'
  | _, m, .letE _ body => usesVarStrictly (.there m) body
  | _, m, .unaryOp _ e => usesVarStrictly m e
  | _, m, .binaryOp op a b =>
      match op with
      | .max => false
      | .min => false
      | _ => usesVarStrictly m a || usesVarStrictly m b
  | _, m, .powNat n e =>
      match n with
      | 0 => false
      | _ + 1 => usesVarStrictly m e
  | _, _, _ => false

/-- Boolean check that top-level `t : Term Γ .real` wraps its strict variable use in a
    `nonsmoothValue`-returning operation (so `smooth = false` and `(get 0).smooth = false`). -/
def isNonVarStrict : {Γ : List STy} → Term Γ .real → Bool
  | _, .letE _ body => isNonVarStrict body
  | _, .unaryOp _ _ => true
  | _, .binaryOp op _ _ =>
      match op with
      | .max => false
      | .min => false
      | _ => true
  | _, .powNat n _ =>
      match n with
      | 0 => false
      | _ + 1 => true
  | _, _ => false

private theorem nonsmoothValue_isFullySmooth_false (d : Nat) (ds : Shape) (I : SInterval) :
    Carrier.isFullySmooth (d :: ds) (Smooth.Optimize.nonsmoothValue (d :: ds) I) = false := by
  simp [Carrier.isFullySmooth, Smooth.Optimize.nonsmoothValue, Jet.smooth_ofFn]

private theorem nonsmoothValue_smooth_false (d : Nat) (ds : Shape) (I : SInterval) :
    (Smooth.Optimize.nonsmoothValue (d :: ds) I).smooth = false := by
  simp [Smooth.Optimize.nonsmoothValue, Jet.smooth_ofFn]

private theorem nonsmoothValue_get0_smooth_false (m d : Nat) (ds : Shape) (I : SInterval) :
    ((Smooth.Optimize.nonsmoothValue (m :: d :: ds) I).get ⟨0, Nat.zero_lt_succ m⟩).smooth = false := by
  simp [Smooth.Optimize.nonsmoothValue, Jet.get_ofFn, Jet.smooth_ofFn]

theorem eval_isFullySmooth_false_of_usesVarStrictly {cfg : EvalConfig} :
    {Γ : List STy} → {d : Nat} → {ds : Shape} →
    (m : Member .real Γ) → (t : Term Γ .real) → (env : EvalEnv cfg (d :: ds) Γ) →
    Carrier.isFullySmooth (d :: ds) (env.lookup m) = false →
    usesVarStrictly m t = true →
    Carrier.isFullySmooth (d :: ds) (eval cfg (d :: ds) t env) = false
  | _, d, ds, m, .var m', env, hm, huse => by
      simp only [usesVarStrictly] at huse
      rw [isSameRealVar_eq huse]
      exact hm
  | _, d, ds, m, .letE e body, env, hm, huse => by
      simp only [usesVarStrictly] at huse
      exact eval_isFullySmooth_false_of_usesVarStrictly (.there m) body
        (.cons (eval cfg (d :: ds) e env) env) hm huse
  | _, d, ds, m, .unaryOp op e, env, hm, huse => by
      simp only [usesVarStrictly] at huse
      have he := eval_isFullySmooth_false_of_usesVarStrictly m e env hm huse
      simp only [eval, evalUnaryOp, he, Bool.false_eq_true, ↓reduceIte,
        nonsmoothValue_isFullySmooth_false]
  | _, d, ds, m, .binaryOp op a b, env, hm, huse => by
      cases op with
      | max => simp [usesVarStrictly] at huse
      | min => simp [usesVarStrictly] at huse
      | add | sub | mul | div | positivePow =>
          simp only [usesVarStrictly] at huse
          have hab : (Carrier.isFullySmooth (d :: ds) (eval cfg (d :: ds) a env) &&
              Carrier.isFullySmooth (d :: ds) (eval cfg (d :: ds) b env)) = false := by
            rcases Bool.or_eq_true_iff.1 huse with ha | hb
            · simp [eval_isFullySmooth_false_of_usesVarStrictly m a env hm ha]
            · simp [eval_isFullySmooth_false_of_usesVarStrictly m b env hm hb]
          simp only [eval, evalBinaryOp, hab, Bool.false_eq_true, ↓reduceIte,
            nonsmoothValue_isFullySmooth_false]
  | _, d, ds, m, .powNat n e, env, hm, huse => by
      cases n with
      | zero => simp [usesVarStrictly] at huse
      | succ n' =>
          simp only [usesVarStrictly] at huse
          have he := eval_isFullySmooth_false_of_usesVarStrictly m e env hm huse
          simp only [eval, evalPowNat, he, Bool.false_eq_true, ↓reduceIte,
            nonsmoothValue_isFullySmooth_false]
  | _, _, _, _, .app _ _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .fst _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .snd _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .ratLit _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .pi, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .intToReal _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .ifBool _ _ _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .natRec _ _ _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .deriv _ _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .nthDeriv _ _ _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .integral01 _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .max01 _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .min01 _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .argmax01 _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .argmin01 _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .cutRoot _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .firstRoot _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .gaussianIntegral _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .gammaExpectation _ _, _, _, huse => by simp [usesVarStrictly] at huse
  | _, _, _, _, .poissonExpectation _ _, _, _, huse => by simp [usesVarStrictly] at huse

theorem eval_nonsmooth_of_isNonVarStrict {cfg : EvalConfig} :
    {Γ : List STy} → {d : Nat} → {ds : Shape} →
    (m : Member .real Γ) → (t : Term Γ .real) → (env : EvalEnv cfg (d :: ds) Γ) →
    Carrier.isFullySmooth (d :: ds) (env.lookup m) = false →
    usesVarStrictly m t = true → isNonVarStrict t = true →
    (eval cfg (d :: ds) t env).smooth = false ∧
    (∀ d' ds' (h : ds = d' :: ds'),
      ((h ▸ eval cfg (d :: ds) t env).get ⟨0, Nat.zero_lt_succ d⟩).smooth = false)
  | _, d, ds, m, .letE e body, env, hm, huse, hnv => by
      simp only [usesVarStrictly] at huse
      simp only [isNonVarStrict] at hnv
      exact eval_nonsmooth_of_isNonVarStrict (.there m) body
        (.cons (eval cfg (d :: ds) e env) env) hm huse hnv
  | _, d, ds, m, .unaryOp op e, env, hm, huse, _ => by
      simp only [usesVarStrictly] at huse
      have he := eval_isFullySmooth_false_of_usesVarStrictly m e env hm huse
      simp only [eval, evalUnaryOp, he, Bool.false_eq_true, ↓reduceIte]
      refine ⟨nonsmoothValue_smooth_false d ds _, ?_⟩
      intro d' ds' h
      subst h
      exact nonsmoothValue_get0_smooth_false d d' ds' _
  | _, d, ds, m, .binaryOp op a b, env, hm, huse, hnv => by
      cases op with
      | max => simp [isNonVarStrict] at hnv
      | min => simp [isNonVarStrict] at hnv
      | add | sub | mul | div | positivePow =>
          simp only [usesVarStrictly] at huse
          have hab : (Carrier.isFullySmooth (d :: ds) (eval cfg (d :: ds) a env) &&
              Carrier.isFullySmooth (d :: ds) (eval cfg (d :: ds) b env)) = false := by
            rcases Bool.or_eq_true_iff.1 huse with ha | hb
            · simp [eval_isFullySmooth_false_of_usesVarStrictly m a env hm ha]
            · simp [eval_isFullySmooth_false_of_usesVarStrictly m b env hm hb]
          simp only [eval, evalBinaryOp, hab, Bool.false_eq_true, ↓reduceIte]
          refine ⟨nonsmoothValue_smooth_false d ds _, ?_⟩
          intro d' ds' h
          subst h
          exact nonsmoothValue_get0_smooth_false d d' ds' _
  | _, d, ds, m, .powNat n e, env, hm, huse, hnv => by
      cases n with
      | zero => simp [isNonVarStrict] at hnv
      | succ n' =>
          simp only [usesVarStrictly] at huse
          have he := eval_isFullySmooth_false_of_usesVarStrictly m e env hm huse
          simp only [eval, evalPowNat, he, Bool.false_eq_true, ↓reduceIte]
          refine ⟨nonsmoothValue_smooth_false d ds _, ?_⟩
          intro d' ds' h
          subst h
          exact nonsmoothValue_get0_smooth_false d d' ds' _
  | _, _, _, _, .var _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .app _ _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .fst _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .snd _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .ratLit _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .pi, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .intToReal _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .ifBool _ _ _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .natRec _ _ _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .deriv _ _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .nthDeriv _ _ _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .integral01 _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .max01 _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .min01 _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .argmax01 _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .argmin01 _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .cutRoot _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .firstRoot _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .gaussianIntegral _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .gammaExpectation _ _, _, _, _, hnv => by simp [isNonVarStrict] at hnv
  | _, _, _, _, .poissonExpectation _ _, _, _, _, hnv => by simp [isNonVarStrict] at hnv

private theorem valLiftPrefix_real {cfg : EvalConfig} (ext s : Shape) (c : Carrier s) :
    (Val.liftPrefix (cfg := cfg) (τ := .real) ext s c : Carrier (ext ++ s)) =
      Carrier.liftPrefix ext s c :=
  rfl

private theorem evalIntegral01Raw_zero' {cfg : EvalConfig} {s : Shape}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)}
    (h : cfg.quadOrder = 0) :
    evalIntegral01Raw cfg s vf =
      Smooth.Integral.integral01Carrier cfg.prec cfg.quadDepth s
        (fun I => vf [] (Carrier.ofSInterval s I)) := by
  rcases cfg with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  simp only at h
  subst h
  rfl

private theorem evalIntegral01Raw_succ' {cfg : EvalConfig} {s : Shape}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)} {m : Nat}
    (h : cfg.quadOrder = m + 1) :
    evalIntegral01Raw cfg s vf =
      Smooth.Integral.integral01TaylorCarrier cfg.prec (m + 1) cfg.quadDepth s
        (fun a b => vf [m + 1]
          (Carrier.varBox cfg.prec (m + 1) (Smooth.Integral.midInterval a b)))
        (fun a b => vf [m + 1 + 1]
          (Carrier.varBox cfg.prec (m + 1 + 1) ⟨.finite a, .finite b⟩)) := by
  rcases cfg with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  simp only at h
  subst h
  rfl

private theorem isFullySmooth_cons_liftPrefix {cfg : EvalConfig} {d : Nat} {ds : Shape} {ext : Shape}
    {Γ : List STy} {m : Member .real Γ} {env : EvalEnv cfg (d :: ds) Γ}
    {a : Val cfg (ext ++ (d :: ds)) .real}
    (hm : Carrier.isFullySmooth (d :: ds) (env.lookup m) = false) :
    Carrier.isFullySmooth (ext ++ (d :: ds))
      ((EvalEnv.cons a (env.liftPrefix ext (d :: ds))).lookup (.there m)) = false := by
  rw [EvalEnv.lookup, EvalEnv.lookup_liftPrefix, valLiftPrefix_real]
  by_contra hlt
  have htr := isFullySmooth_liftPrefix' ext (d :: ds) (env.lookup m) (Bool.eq_true_of_not_eq_false hlt)
  rw [hm] at htr
  exact Bool.noConfusion htr

theorem smooth_var_of_integral01Raw {cfg : EvalConfig} {d : Nat} {ds : Shape}
    {Γ : List STy} (body : Term (.real :: Γ) .real) (env : EvalEnv cfg (d :: ds) Γ)
    (m : Member .real Γ)
    (hsm : Carrier.isFullySmooth (d :: ds)
      (evalIntegral01Raw cfg (d :: ds) (eval cfg (d :: ds) (.lam body) env)) = true)
    (huse : usesVarStrictly (.there m) body = true)
    (hnv : isNonVarStrict body = true) :
    Carrier.isFullySmooth (d :: ds) (env.lookup m) = true := by
  by_contra hnot
  have hm : Carrier.isFullySmooth (d :: ds) (env.lookup m) = false := Bool.eq_false_iff.mpr hnot
  have hpart_ne := uniformPartition_ne_nil' cfg.prec cfg.quadDepth
  have hs0 := Carrier.isSmooth_of_isFullySmooth hsm
  have hres_sm : (evalIntegral01Raw cfg (d :: ds) (eval cfg (d :: ds) (.lam body) env)).smooth = false := by
    cases hqo : cfg.quadOrder with
    | zero =>
        rw [evalIntegral01Raw_zero' hqo]
        refine sumRiemannCellsCarrier_smooth_false' hpart_ne (fun c _ => ?_)
        have hm0 := isFullySmooth_cons_liftPrefix (ext := [])
          (a := (Carrier.ofSInterval (d :: ds) ⟨.finite c.1, .finite c.2⟩ : Val cfg ([] ++ (d :: ds)) .real)) hm
        exact (eval_nonsmooth_of_isNonVarStrict (.there m) body _ hm0 huse hnv).1
    | succ q =>
        rw [evalIntegral01Raw_succ' hqo]
        dsimp only [Smooth.Integral.integral01TaylorCarrier]
        refine @sumTaylorCellsCarrier_smooth_false' cfg.prec (q + 1) d ds _ _ _ hpart_ne
          (fun c _ => ?_)
        have hm1 := isFullySmooth_cons_liftPrefix (ext := [q + 1])
          (a := (Carrier.varBox cfg.prec (q + 1) (Smooth.Integral.midInterval c.1 c.2) :
            Val cfg ([q + 1] ++ (d :: ds)) .real)) hm
        have hm2 := isFullySmooth_cons_liftPrefix (ext := [q + 1 + 1])
          (a := (Carrier.varBox cfg.prec (q + 1 + 1) ⟨.finite c.1, .finite c.2⟩ :
            Val cfg ([q + 1 + 1] ++ (d :: ds)) .real)) hm
        have h1 := eval_nonsmooth_of_isNonVarStrict (.there m) body _ hm1 huse hnv
        have h2 := eval_nonsmooth_of_isNonVarStrict (.there m) body _ hm2 huse hnv
        exact ⟨h1.1, h2.1, h2.2 d ds rfl⟩
  simp only [Carrier.isSmooth] at hs0
  rw [hres_sm] at hs0
  exact Bool.noConfusion hs0

theorem termRegularWith_integral01_of_smoothCond {cfg : EvalConfig} :
    {s : Shape} → {x₀ : DomPoint s} → {Γ : List STy} →
    {f : Term Γ (.fn .real .real)} →
    {env : EvalEnv cfg s Γ} → {envDen : DomPoint s → DenoteEnv Γ} →
    TermRegularWith cfg s x₀ f env envDen →
    ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1) →
    ((d : Nat) → (ds : Shape) → (x₀' : DomPoint (d :: ds)) →
      (env' : EvalEnv cfg (d :: ds) Γ) → (envDen' : DomPoint (d :: ds) → DenoteEnv Γ) →
      EnvSound cfg cfg.prec (d :: ds) x₀' env' envDen' →
      Carrier.isFullySmooth (d :: ds) (evalIntegral01Raw cfg (d :: ds) (eval cfg (d :: ds) f env')) = true →
      IntegralSmoothCond (d :: ds)
        (fun q : ℝ × DomPoint (d :: ds) => (f.denote (envDen' q.2)) q.1)
        (Set.Icc (0 : ℝ) 1) x₀') →
    EnvSound cfg cfg.prec s x₀ env envDen →
    TermRegularWith cfg s x₀ (.integral01 f) env envDen
  | [], x₀, _, _, _, _, hf, hcont, _, _ => by
      cases x₀
      exact ⟨.of_with hf, hcont, fun _ => by simpa [IntegralSmoothCond] using hcont⟩
  | d :: ds, x₀, _, _, env, envDen, hf, hcont, hsmooth, henv =>
      ⟨.of_with hf, hcont, hsmooth d ds x₀ env envDen henv⟩

/-! ### Domain-Restricted Regularity for Nested Integrals -/

open scoped ContDiff

/-- An inner integrand with one captured outer variable. -/
abbrev NestedBody := Term [.real] (.fn .real .real)

/-- The inner integrand as a function of `(inner, outer)`. -/
noncomputable def nestedJoint (b : NestedBody) (q : ℝ × ℝ) : ℝ := b.denote (.cons q.2 .nil) q.1

/-- Smoothness on an open neighborhood of the square covered by the two binders. -/
def RegularOnSquare (b : NestedBody) : Prop :=
  ∃ W : Set (ℝ × ℝ), IsOpen W ∧ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ⊆ W ∧
    ContDiffOn ℝ ∞ (nestedJoint b) W

theorem continuousOn_nested_slice {b : NestedBody} (h : RegularOnSquare b) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (b.denote (.cons x .nil)) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨W, _, hsq, hcd⟩ := h
  have hmap : Set.MapsTo (fun t : ℝ => (t, x)) (Set.Icc 0 1) W := fun t ht => hsq ⟨ht, hx⟩
  exact hcd.continuousOn.comp (by fun_prop) hmap

theorem continuousOn_nested_outer {b : NestedBody} (h : RegularOnSquare b) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, b.denote (.cons x .nil) t) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨W, _, hsq, hcd⟩ := h
  refine continuousOn_integral01_param (F := fun x t => b.denote (.cons x .nil) t) ?_
  have hmap : Set.MapsTo (fun q : ℝ × ℝ => (q.2, q.1))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) W := fun q hq => hsq ⟨hq.2, hq.1⟩
  exact hcd.continuousOn.comp (by fun_prop) hmap

/-- The tube lemma turns smoothness near the square into the inner integral's parametric
    smoothness condition at any smooth outer argument with value in `[0, 1]`. -/
theorem integralSmoothCond_of_regularOnSquare {cfg : EvalConfig} {d : Nat} {ds : Shape}
    {b : NestedBody} (h : RegularOnSquare b) {y₀ : DomPoint (d :: ds)}
    {varg : Carrier (d :: ds)} {argDen : DomPoint (d :: ds) → ℝ}
    (hv : ValSound cfg cfg.prec (d :: ds) .real y₀ varg argDen)
    (hin : argDen y₀ ∈ Set.Icc (0 : ℝ) 1)
    (hsm : Carrier.isFullySmooth (d :: ds) varg = true) :
    IntegralSmoothCond (d :: ds)
      (fun q : ℝ × DomPoint (d :: ds) => b.denote (.cons (argDen q.2) .nil) q.1)
      (Set.Icc (0 : ℝ) 1) y₀ := by
  obtain ⟨W, hWo, hsq, hcd⟩ := h
  obtain ⟨u, v, hu, hvo, hKu, hxv, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := argDen y₀)) hWo
    (by
      rintro ⟨t, y⟩ ⟨ht, rfl⟩
      exact hsq ⟨ht, hin⟩)
  obtain ⟨U₀, hU₀, hcdA⟩ := hv.2 hsm
  have hcA : @ContinuousAt _ _ (instTopologicalSpaceDomPoint (d :: ds)) _ argDen y₀ := by
    rcases y₀ with ⟨t₀, z₀⟩
    exact (hv.1.2 (Carrier.isSmooth_of_isFullySmooth hsm)).1
  refine ⟨u, U₀ ∩ argDen ⁻¹' v, hu, hKu,
    Filter.inter_mem hU₀ (hcA.preimage_mem_nhds (hvo.mem_nhds (hxv rfl))), ?_⟩
  have hφ : ContDiffOn ℝ ∞ (fun q : ℝ × DomPoint (d :: ds) => ((q.1, argDen q.2) : ℝ × ℝ))
      (u ×ˢ (U₀ ∩ argDen ⁻¹' v)) :=
    contDiffOn_fst.prodMk (hcdA.comp contDiffOn_snd (fun q hq => hq.2.1))
  exact hcd.comp hφ (fun q hq => huv ⟨hq.1, hq.2.2⟩)

/-- Joint first-order jet of a captured-variable integrand on an `(outer, inner)` box. -/
def nestedJet2 (p : Nat) (b : NestedBody) (X T : SInterval) : Carrier [1, 1] :=
  (eval { prec := p } [1] b (.cons (Carrier.varBox p 1 X) .nil)) [1] (Carrier.varBox p 1 T)

def nestedSmooth2 (p : Nat) (b : NestedBody) (X T : SInterval) : Bool :=
  Carrier.isFullySmooth [1, 1] (nestedJet2 p b X T)

/-- For an outer cell `X`, generate and check an inner cover with fully smooth joint jets. -/
def nestedInnerCovered (p : Nat) (b : NestedBody) (X : SInterval) : Bool :=
  match genCover01 p (nestedSmooth2 p b X) with
  | some cells => Smooth.Optimize.isValidCover01 p cells &&
      cells.all fun c => nestedSmooth2 p b X (coverCell c)
  | none => false

def genSquareCover (p : Nat) (b : NestedBody) : Option (List (Int × Int)) :=
  genCover01 p (nestedInnerCovered p b)

def checkSquareCover (p : Nat) (cells : List (Int × Int)) (b : NestedBody) : Bool :=
  Smooth.Optimize.isValidCover01 p cells && cells.all fun c => nestedInnerCovered p b (coverCell c)

theorem exists_nestedSmooth_cell {p : Nat} {cells : List (Int × Int)} {b : NestedBody}
    (h : checkSquareCover p cells b = true) {t x : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ X T : SInterval, SInterval.mem p x X ∧ SInterval.mem p t T ∧
      nestedSmooth2 p b X T = true := by
  rcases Bool.and_eq_true_iff.1 h with ⟨hcov, hall⟩
  obtain ⟨c, hc, _, hcx⟩ := Smooth.Optimize.isValidCover01_sound hcov hx.1 hx.2
  have hin := List.all_eq_true.mp hall c hc
  unfold nestedInnerCovered at hin
  split at hin
  · rename_i inner _
    rcases Bool.and_eq_true_iff.1 hin with ⟨hcov', hall'⟩
    obtain ⟨d, hd, _, hdt⟩ := Smooth.Optimize.isValidCover01_sound hcov' ht.1 ht.2
    exact ⟨coverCell c, coverCell d, mem_coverCell hcx, mem_coverCell hdt,
      List.all_eq_true.mp hall' d hd⟩
  · simp at hin

private theorem valSound_varBox_fst {cfg : EvalConfig} {p d : Nat} {ds : Shape} {I : SInterval}
    {t₀ : ℝ} {y₀ : DomPoint ds} (ht : SInterval.mem p t₀ I) :
    ValSound cfg p (d :: ds) .real (t₀, y₀) (Carrier.varBox p d I) (fun y => y.1) :=
  ⟨Carrier.soundAt_varBox d ht, fun _ => ⟨Set.univ, Filter.univ_mem, contDiff_fst.contDiffOn⟩⟩

theorem regularOnSquare_of_check {p : Nat} {cells : List (Int × Int)} {b : NestedBody}
    (hpure : IsPureTerm b = true) (h : checkSquareCover p cells b = true) :
    RegularOnSquare b := by
  refine ⟨⋃₀ {V : Set (ℝ × ℝ) | IsOpen V ∧ ContDiffOn ℝ ∞ (nestedJoint b) V},
    isOpen_sUnion fun V hV => hV.1, ?_, ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨X, T, hX, hT, hs⟩ := exists_nestedSmooth_cell h ht hx
    have henv : EnvSound (Γ := [.real]) ({ prec := p } : EvalConfig) p [1]
        ((x, Unit.unit) : DomPoint [1])
        (.cons (Carrier.varBox p 1 X) .nil) (fun y : DomPoint [1] => .cons y.1 .nil) := by
      intro σ v
      cases v with
      | here => exact valSound_varBox_fst hX
      | there v' => exact nomatch v'
    have hb := eval_sound_pure { prec := p } [1] b hpure ((x, Unit.unit) : DomPoint [1]) _ _ henv
    have harg : ValSound ({ prec := p } : EvalConfig) p [1, 1] .real
        ((t, (x, Unit.unit)) : DomPoint [1, 1]) (Carrier.varBox p 1 T)
        (fun y : DomPoint [1, 1] => y.1) := valSound_varBox_fst hT
    have hj := hb [1] ((t, (x, Unit.unit)) : DomPoint [1, 1]) (Carrier.varBox p 1 T)
      (fun y : DomPoint [1, 1] => y.1) rfl harg
    obtain ⟨U, hU, hcd⟩ := hj.2 hs
    let ψ : ℝ × ℝ → DomPoint [1, 1] := fun q => (q.1, (q.2, Unit.unit))
    have hψc : @Continuous _ _ _ (instTopologicalSpaceDomPoint [1, 1]) ψ := by
      change @Continuous (ℝ × ℝ) (ℝ × (ℝ × Unit)) _ _ (fun q => (q.1, (q.2, Unit.unit)))
      fun_prop
    have hψd : ContDiff ℝ ∞ ψ :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    have hUq : ψ ⁻¹' U ∈ nhds (t, x) := hψc.continuousAt.preimage_mem_nhds hU
    refine ⟨interior (ψ ⁻¹' U), ⟨isOpen_interior, ?_⟩, mem_interior_iff_mem_nhds.2 hUq⟩
    have hmaps : Set.MapsTo ψ (interior (ψ ⁻¹' U)) U :=
      fun q hq => (interior_subset hq : q ∈ ψ ⁻¹' U)
    exact (hcd.comp hψd.contDiffOn hmaps).congr fun _ _ => rfl
  · intro q hq
    obtain ⟨V, ⟨hVo, hcd⟩, hqV⟩ := hq
    exact ((hcd q hqV).contDiffAt (hVo.mem_nhds hqV)).contDiffWithinAt

/-- Kernel-checkable regularity certificate for a closed two-level rectangular integral. -/
def checkNestedIntegral (p : Nat) (cells : List (Int × Int))
    (body : Term [.real, .real] .real) : Bool :=
  IsPureTerm (Term.lam body) && usesVarStrictly (.there .here) body && isNonVarStrict body &&
    checkSquareCover p cells (.lam body)

theorem termRegularWith_nested_of_check {cfg : EvalConfig} {p : Nat} {cells : List (Int × Int)}
    {body : Term [.real, .real] .real} (hchk : checkNestedIntegral p cells body = true) :
    TermRegularWith cfg [] Unit.unit (.integral01 (.lam (.integral01 (.lam body))))
      .nil (fun _ => .nil) := by
  simp only [checkNestedIntegral, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hpure, huse⟩, hnv⟩, hcover⟩
  have hsq := regularOnSquare_of_check hpure hcover
  have hout := continuousOn_nested_outer hsq
  refine ⟨?_, hout, fun _ => hout⟩
  intro ext y₀ varg argDen _ hv hin
  have hin' : argDen y₀ ∈ Set.Icc (0 : ℝ) 1 := hin
  refine ⟨.of_with (termRegularWith_of_isPureTerm _ hpure _ _ _ _),
    continuousOn_nested_slice hsq hin', ?_⟩
  cases ext with
  | nil =>
      intro _
      cases y₀
      exact continuousOn_nested_slice hsq hin'
  | cons d ds =>
      intro hsm
      let envInner : EvalEnv cfg (d :: (ds ++ [])) [.real] :=
        .cons varg (EvalEnv.liftPrefix (d :: ds) [] .nil)
      have hsm' : Carrier.isFullySmooth (d :: (ds ++ []))
          (evalIntegral01Raw cfg (d :: (ds ++ []))
            (eval cfg (d :: (ds ++ [])) (.lam body) envInner)) = true := hsm
      have hvsm :=
        smooth_var_of_integral01Raw (cfg := cfg) (d := d) (ds := ds ++ []) body envInner
          .here hsm' huse hnv
      exact integralSmoothCond_of_regularOnSquare hsq hv hin' hvsm

theorem localContDiff_snd_prod_univ {d : Nat} {ds : Shape}
    {U : Set (DomPoint (d :: ds))} {g : DomPoint (d :: ds) → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × DomPoint (d :: ds) => g q.2) (Set.univ ×ˢ U) :=
  hg.comp contDiffOn_snd (fun _ h => h.2)

end

end Helpers

end Smooth.Tactic
