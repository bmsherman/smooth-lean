module

public import Smooth.Lang.Syntax
public meta import Smooth.Lang.Syntax
public import Smooth.Lang.Denote
public meta import Smooth.Lang.Denote
public import Smooth.Lang.Elab
public meta import Lean

/-!
# Proof-Producing Reification for `Smooth` (`Smooth.Tactic.Reify`)

Reifies Lean `ℝ` expressions and `Prop` goals into `Smooth.Lang.Term` ASTs paired with
compact, kernel-checked proof terms linking `Term.denote` back to the original Lean syntax:

- **Equality-preserving combinators**: `reify_var`, `reify_lam`, `reify_let`, `reify_ratLit`,
  `reify_pi`, `reify_unary`, `reify_binary`, `reify_powNat`, `reify_deriv`,
  `reify_iteratedDeriv`, `reify_integral01`, `reify_integral_Iab`.
- **Prop-level soundness combinators**: `reify_lt_of_pos`, `reify_gt_of_pos`, `reify_and_of_pos`,
  `reify_or_of_pos`, `reify_forallIcc01_of_pos`, `reify_forallIcc_of_pos`,
  `reify_existsIcc01_of_pos`, `reify_mem_Icc_of_bounds`.
- **`MetaM` reifier**: `reifyRealExpr` and `reifyPropGoal` handling rational literals, `Real.pi`,
  free variables, arithmetic, powers, `max`/`min`/`abs`, Mathlib elementary/special functions,
  `deriv`, `iteratedDeriv`, `intervalIntegral` (including `[a, b]` affine rescaling), and
  bounded quantifiers/intervals.
-/

namespace Smooth.Tactic

section Helpers

@[expose] public section

open Smooth.Lang

/-! ### Rational Cast Helpers -/

theorem ratCast_congr {q₁ q₂ : ℚ} (hq : q₁ = q₂) {r : ℝ} (hr : (q₂ : ℝ) = r) :
    (q₁ : ℝ) = r := by
  rw [hq, hr]

theorem ratCast_of_eq {q₁ q₂ : ℚ} (hq : decide (q₁ = q₂) = true) {r : ℝ} (hr : (q₂ : ℝ) = r) :
    (q₁ : ℝ) = r := by
  rw [of_decide_eq_true hq, hr]

theorem ratCast_mkRat_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((mkRat (Int.ofNat n) 1 : ℚ) : ℝ) = OfNat.ofNat n := by
  simp [Rat.mkRat_one]
  rfl

theorem ratCast_natLit (n : ℕ) :
    ((mkRat (Int.ofNat n) 1 : ℚ) : ℝ) = (n : ℝ) := by
  simp [Rat.mkRat_one]

theorem ratCast_intLit (z : ℤ) :
    ((mkRat z 1 : ℚ) : ℝ) = (z : ℝ) := by
  rw [Rat.mkRat_one, Rat.cast_intCast]

theorem ratCast_neg {q : ℚ} {x : ℝ} (h : (q : ℝ) = x) :
    ((-q : ℚ) : ℝ) = -x := by
  rw [Rat.cast_neg, h]

theorem ratCast_inv {q : ℚ} {x : ℝ} (h : (q : ℝ) = x) :
    ((q⁻¹ : ℚ) : ℝ) = x⁻¹ := by
  rw [Rat.cast_inv, h]

theorem ratCast_div {q₁ q₂ : ℚ} {x₁ x₂ : ℝ} (h₁ : (q₁ : ℝ) = x₁) (h₂ : (q₂ : ℝ) = x₂) :
    ((q₁ / q₂ : ℚ) : ℝ) = x₁ / x₂ := by
  rw [Rat.cast_div, h₁, h₂]

theorem rat_le_of_eq_of_decide {qLo qHi : ℚ} {lo hi : ℝ}
    (hle : qLo ≤ qHi) (hlo : (qLo : ℝ) = lo) (hhi : (qHi : ℝ) = hi) :
    lo ≤ hi := by
  rw [← hlo, ← hhi]
  exact Rat.cast_le.mpr hle

/-! ### Equality-Preserving Combinators for `DenoteEnv` -/

theorem reify_var {Γ : List STy} {τ : STy} (env : DenoteEnv Γ) (m : Member τ Γ) :
    (Term.var m).denote env = env.lookup m :=
  rfl

theorem reify_var_eq {Γ : List STy} {τ : STy} (env : DenoteEnv Γ) (m : Member τ Γ)
    (v : τ.denote) (h : env.lookup m = v) :
    (Term.var m).denote env = v :=
  h

theorem reify_lam {Γ : List STy} {α β : STy} (env : DenoteEnv Γ)
    (body : Term (α :: Γ) β) (f : α.denote → β.denote)
    (h : ∀ x : α.denote, body.denote (.cons x env) = f x) :
    (Term.lam body).denote env = f :=
  funext h

theorem reify_let {Γ : List STy} {α β : STy} (env : DenoteEnv Γ)
    (e : Term Γ α) (v : α.denote) (body : Term (α :: Γ) β) (f : α.denote → β.denote)
    (he : e.denote env = v)
    (hb : ∀ x : α.denote, body.denote (.cons x env) = f x) :
    (Term.letE e body).denote env = f v := by
  simp only [Term.denote, he, hb]

theorem reify_ratLit {Γ : List STy} (env : DenoteEnv Γ) (q : Rat) (r : ℝ)
    (h : (q : ℝ) = r) :
    (Term.ratLit q).denote env = r :=
  h

theorem reify_pi {Γ : List STy} (env : DenoteEnv Γ) :
    (Term.pi (Γ := Γ)).denote env = Real.pi :=
  rfl

theorem reify_unary {Γ : List STy} (env : DenoteEnv Γ) (op : UnaryOp)
    (t : Term Γ .real) (x : ℝ) (hx : t.denote env = x) :
    (Term.unaryOp op t).denote env = op.denote x := by
  simp only [Term.denote, hx]

theorem reify_binary {Γ : List STy} (env : DenoteEnv Γ) (op : BinaryOp)
    (a b : Term Γ .real) (x y : ℝ) (hx : a.denote env = x) (hy : b.denote env = y) :
    (Term.binaryOp op a b).denote env = op.denote x y := by
  simp only [Term.denote, hx, hy]

theorem reify_powNat {Γ : List STy} (env : DenoteEnv Γ) (n : Nat)
    (t : Term Γ .real) (x : ℝ) (hx : t.denote env = x) :
    (Term.powNat n t).denote env = x ^ n := by
  simp only [Term.denote, hx]

theorem reify_zpow_nat {Γ : List STy} (env : DenoteEnv Γ) (n : Nat)
    (t : Term Γ .real) (x : ℝ) (hx : t.denote env = x) :
    (Term.powNat n t).denote env = x ^ (n : ℤ) := by
  simp only [Term.denote, hx, zpow_natCast]

theorem reify_zpow_neg {Γ : List STy} (env : DenoteEnv Γ) (n : Nat)
    (t : Term Γ .real) (x : ℝ) (hx : t.denote env = x) :
    (Term.unaryOp .recip (Term.powNat n t)).denote env = x ^ (-(n : ℤ)) := by
  simp only [Term.denote, UnaryOp.denote, hx, zpow_neg, zpow_natCast]

theorem reify_deriv {Γ : List STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ)
    (a : Term Γ .real) (x : ℝ)
    (hf : tf.denote env = f) (hx : a.denote env = x) :
    (Term.deriv tf a).denote env = _root_.deriv f x := by
  simp only [Term.denote, hf, hx]

theorem reify_iteratedDeriv {Γ : List STy} (env : DenoteEnv Γ) (n : Nat)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ)
    (a : Term Γ .real) (x : ℝ)
    (hf : tf.denote env = f) (hx : a.denote env = x) :
    (Term.nthDeriv n tf a).denote env = _root_.iteratedDeriv n f x := by
  simp only [Term.denote, hf, hx]

theorem reify_integral01 {Γ : List STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ)
    (hf : tf.denote env = f) :
    (Term.integral01 tf).denote env = ∫ x in (0 : ℝ)..1, f x := by
  simp only [Term.denote, hf]

theorem reify_integral01_eq {Γ : List STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ) (a b : ℝ)
    (hf : tf.denote env = f) (ha : ((0 : ℚ) : ℝ) = a) (hb : ((1 : ℚ) : ℝ) = b) :
    (Term.integral01 tf).denote env = ∫ x in a..b, f x := by
  rw [Rat.cast_zero] at ha
  rw [Rat.cast_one] at hb
  subst ha; subst hb
  simp only [Term.denote, hf]

theorem reify_integral_Iab {Γ : List STy} (env : DenoteEnv Γ)
    (ta tb : Term Γ .real) (tf : Term Γ (.fn .real .real))
    (a b : ℝ) (f : ℝ → ℝ)
    (ha : ta.denote env = a) (hb : tb.denote env = b) (hf : tf.denote env = f) :
    (Term.binaryOp .mul (Term.binaryOp .sub tb ta)
      (Term.integral01 (.lam
        (Term.app (tf.wk (.step .id))
          (Term.binaryOp .add (ta.wk (.step .id))
            (Term.binaryOp .mul (Term.binaryOp .sub (tb.wk (.step .id)) (ta.wk (.step .id)))
              (.var .here))))))).denote env =
      ∫ x in a..b, f x := by
  simp only [Term.denote, BinaryOp.denote, denote_wk, DenoteEnv.wk, DenoteEnv.lookup,
    ha, hb, hf]
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := (1 : ℝ)) f (b - a) a
  simp [smul_eq_mul, mul_zero, mul_one, add_zero, add_sub_cancel] at h ⊢

/-! ### Prop-Level Soundness Combinators -/

theorem reify_lt_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (ta tb : Term Γ .real) (a b : ℝ)
    (ha : ta.denote env = a) (hb : tb.denote env = b)
    (hpos : 0 < (Term.ltReal ta tb).denote env) : a < b := by
  rw [← ha, ← hb]
  exact (denote_ltReal_pos_iff ta tb env).1 hpos

theorem reify_gt_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (ta tb : Term Γ .real) (a b : ℝ)
    (ha : ta.denote env = a) (hb : tb.denote env = b)
    (hpos : 0 < (Term.gtReal ta tb).denote env) : a > b := by
  rw [← ha, ← hb]
  exact (denote_gtReal_pos_iff ta tb env).1 hpos

theorem reify_le_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (ta tb : Term Γ .real) (a b : ℝ)
    (ha : ta.denote env = a) (hb : tb.denote env = b)
    (hpos : 0 < (Term.ltReal ta tb).denote env) : a ≤ b :=
  le_of_lt (reify_lt_of_pos env ta tb a b ha hb hpos)

theorem reify_ge_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (ta tb : Term Γ .real) (a b : ℝ)
    (ha : ta.denote env = a) (hb : tb.denote env = b)
    (hpos : 0 < (Term.gtReal ta tb).denote env) : a ≥ b :=
  le_of_lt (reify_gt_of_pos env ta tb a b ha hb hpos)

theorem reify_sbool_true_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (_ : 0 < (Term.sboolLit (Γ := Γ) true).denote env) : True :=
  trivial

theorem reify_and_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (tp tq : Term Γ .sbool) {P Q : Prop}
    (hp : 0 < tp.denote env → P) (hq : 0 < tq.denote env → Q)
    (hpos : 0 < (Term.sAnd tp tq).denote env) : P ∧ Q := by
  have ⟨h1, h2⟩ := (denote_sAnd_pos_iff tp tq env).1 hpos
  exact ⟨hp h1, hq h2⟩

theorem reify_or_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (tp tq : Term Γ .sbool) {P Q : Prop}
    (hp : 0 < tp.denote env → P) (hq : 0 < tq.denote env → Q)
    (hpos : 0 < (Term.sOr tp tq).denote env) : P ∨ Q := by
  rcases (denote_sOr_pos_iff tp tq env).1 hpos with h1 | h2
  · exact Or.inl (hp h1)
  · exact Or.inr (hq h2)

theorem reify_forallIcc01_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (tp : Term (.real :: Γ) .sbool) {P : ℝ → Prop}
    (hp : ∀ x : ℝ, 0 < tp.denote (.cons x env) → P x)
    (hpos : 0 < (Term.forall01 (.lam tp)).denote env) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, P x := by
  intro x hx
  exact hp x (pos_of_denote_forall01_pos (.lam tp) env hpos x hx)

theorem reify_forallIcc01_eq_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (tp : Term (.real :: Γ) .sbool) (a b : ℝ) {P : ℝ → Prop}
    (ha : ((0 : ℚ) : ℝ) = a) (hb : ((1 : ℚ) : ℝ) = b)
    (hp : ∀ x : ℝ, 0 < tp.denote (.cons x env) → P x)
    (hpos : 0 < (Term.forall01 (.lam tp)).denote env) :
    ∀ x ∈ Set.Icc a b, P x := by
  rw [Rat.cast_zero] at ha
  rw [Rat.cast_one] at hb
  subst ha; subst hb
  exact reify_forallIcc01_of_pos env tp hp hpos

theorem reify_forallIcc_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (ta tb : Term Γ .real) (tp : Term (.real :: Γ) .sbool)
    (a b : ℝ) {P : ℝ → Prop}
    (ha : ta.denote env = a) (hb : tb.denote env = b)
    (hp : ∀ x : ℝ, 0 < tp.denote (.cons x env) → P x)
    (hpos : 0 < (Term.forall01 (.lam
      (Term.app ((Term.lam tp).wk (.step .id))
        (Term.binaryOp .add (ta.wk (.step .id))
          (Term.binaryOp .mul (Term.binaryOp .sub (tb.wk (.step .id)) (ta.wk (.step .id)))
            (.var .here)))))).denote env) :
    ∀ y ∈ Set.Icc a b, P y := by
  intro y hy
  have h01 := pos_of_denote_forall01_pos _ env hpos
  by_cases hab : a = b
  · subst hab
    have hy' : y = a := le_antisymm hy.2 hy.1
    subst hy'
    have h0 := h01 0 ⟨le_rfl, zero_le_one⟩
    simp only [Term.denote, BinaryOp.denote, DenoteEnv.lookup, denote_wk, DenoteEnv.wk,
      ha, hb, sub_self, mul_zero, add_zero] at h0
    exact hp y h0
  · have hlt : a < b := lt_of_le_of_ne (hy.1.trans hy.2) hab
    have hsub : 0 < b - a := sub_pos.mpr hlt
    let t : ℝ := (y - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) hsub.le
    have ht1 : t ≤ 1 := (div_le_one hsub).mpr (sub_le_sub_right hy.2 a)
    have ht := h01 t ⟨ht0, ht1⟩
    simp only [Term.denote, BinaryOp.denote, DenoteEnv.lookup, denote_wk, DenoteEnv.wk,
      ha, hb] at ht
    have hmul : a + (b - a) * t = y := by
      dsimp [t]
      rw [mul_div_cancel₀ _ hsub.ne']
      ring
    rw [hmul] at ht
    exact hp y ht

theorem reify_forallLe01_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (tp : Term (.real :: Γ) .sbool) (a b : ℝ) {P : ℝ → Prop}
    (ha : ((0 : ℚ) : ℝ) = a) (hb : ((1 : ℚ) : ℝ) = b)
    (hp : ∀ x : ℝ, 0 < tp.denote (.cons x env) → P x)
    (hpos : 0 < (Term.forall01 (.lam tp)).denote env) :
    ∀ x : ℝ, a ≤ x → x ≤ b → P x :=
  fun x hx1 hx2 => reify_forallIcc01_eq_of_pos env tp a b ha hb hp hpos x ⟨hx1, hx2⟩

theorem reify_forallLe_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (ta tb : Term Γ .real) (tp : Term (.real :: Γ) .sbool)
    (a b : ℝ) {P : ℝ → Prop}
    (ha : ta.denote env = a) (hb : tb.denote env = b)
    (hp : ∀ x : ℝ, 0 < tp.denote (.cons x env) → P x)
    (hpos : 0 < (Term.forall01 (.lam
      (Term.app ((Term.lam tp).wk (.step .id))
        (Term.binaryOp .add (ta.wk (.step .id))
          (Term.binaryOp .mul (Term.binaryOp .sub (tb.wk (.step .id)) (ta.wk (.step .id)))
            (.var .here)))))).denote env) :
    ∀ y : ℝ, a ≤ y → y ≤ b → P y :=
  fun y hy1 hy2 => reify_forallIcc_of_pos env ta tb tp a b ha hb hp hpos y ⟨hy1, hy2⟩

theorem reify_existsIcc01_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (tp : Term (.real :: Γ) .sbool) {P : ℝ → Prop}
    (hp : ∀ x : ℝ, 0 < tp.denote (.cons x env) → P x)
    (hpos : 0 < (Term.exists01 (.lam tp)).denote env) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, P x := by
  obtain ⟨x, hx, hxpos⟩ := exists_pos_of_denote_exists01_pos (.lam tp) env hpos
  exact ⟨x, hx, hp x hxpos⟩

theorem reify_existsIcc01_eq_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (tp : Term (.real :: Γ) .sbool) (a b : ℝ) {P : ℝ → Prop}
    (ha : ((0 : ℚ) : ℝ) = a) (hb : ((1 : ℚ) : ℝ) = b)
    (hp : ∀ x : ℝ, 0 < tp.denote (.cons x env) → P x)
    (hpos : 0 < (Term.exists01 (.lam tp)).denote env) :
    ∃ x ∈ Set.Icc a b, P x := by
  rw [Rat.cast_zero] at ha
  rw [Rat.cast_one] at hb
  subst ha; subst hb
  exact reify_existsIcc01_of_pos env tp hp hpos

theorem reify_existsIcc_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (ta tb : Term Γ .real) (tp : Term (.real :: Γ) .sbool)
    (a b : ℝ) {P : ℝ → Prop}
    (hab : a ≤ b) (ha : ta.denote env = a) (hb : tb.denote env = b)
    (hp : ∀ x : ℝ, 0 < tp.denote (.cons x env) → P x)
    (hpos : 0 < (Term.exists01 (.lam
      (Term.app ((Term.lam tp).wk (.step .id))
        (Term.binaryOp .add (ta.wk (.step .id))
          (Term.binaryOp .mul (Term.binaryOp .sub (tb.wk (.step .id)) (ta.wk (.step .id)))
            (.var .here)))))).denote env) :
    ∃ y ∈ Set.Icc a b, P y := by
  obtain ⟨t, ht, htpos⟩ := exists_pos_of_denote_exists01_pos _ env hpos
  simp only [Term.denote, BinaryOp.denote, DenoteEnv.lookup, denote_wk, DenoteEnv.wk,
    ha, hb] at htpos
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨a + (b - a) * t, ⟨?_, ?_⟩, hp _ htpos⟩
  · linarith [mul_nonneg hsub ht.1]
  · nlinarith [ht.2]

theorem reify_existsLe01_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (tp : Term (.real :: Γ) .sbool) (a b : ℝ) {P : ℝ → Prop}
    (ha : ((0 : ℚ) : ℝ) = a) (hb : ((1 : ℚ) : ℝ) = b)
    (hp : ∀ x : ℝ, 0 < tp.denote (.cons x env) → P x)
    (hpos : 0 < (Term.exists01 (.lam tp)).denote env) :
    ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧ P x := by
  obtain ⟨x, hx, hxP⟩ := reify_existsIcc01_eq_of_pos env tp a b ha hb hp hpos
  exact ⟨x, hx.1, hx.2, hxP⟩

theorem reify_existsLe_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (ta tb : Term Γ .real) (tp : Term (.real :: Γ) .sbool)
    (a b : ℝ) {P : ℝ → Prop}
    (hab : a ≤ b) (ha : ta.denote env = a) (hb : tb.denote env = b)
    (hp : ∀ x : ℝ, 0 < tp.denote (.cons x env) → P x)
    (hpos : 0 < (Term.exists01 (.lam
      (Term.app ((Term.lam tp).wk (.step .id))
        (Term.binaryOp .add (ta.wk (.step .id))
          (Term.binaryOp .mul (Term.binaryOp .sub (tb.wk (.step .id)) (ta.wk (.step .id)))
            (.var .here)))))).denote env) :
    ∃ y : ℝ, a ≤ y ∧ y ≤ b ∧ P y := by
  obtain ⟨y, hy, hyP⟩ := reify_existsIcc_of_pos env ta tb tp a b hab ha hb hp hpos
  exact ⟨y, hy.1, hy.2, hyP⟩

theorem reify_mem_Icc_of_bounds {Γ : List STy} (env : DenoteEnv Γ)
    (x : Term Γ .real) (lo hi e : ℝ) (hx : x.denote env = e)
    (hlo : lo ≤ x.denote env) (hhi : x.denote env ≤ hi) :
    e ∈ Set.Icc lo hi := by
  rw [← hx]
  exact ⟨hlo, hhi⟩

theorem reify_mem_Icc_rat_of_bounds {Γ : List STy} (env : DenoteEnv Γ)
    (x : Term Γ .real) (qLo qHi : Rat) (lo hi e : ℝ)
    (hlo_eq : (qLo : ℝ) = lo) (hhi_eq : (qHi : ℝ) = hi) (hx : x.denote env = e)
    (hlo : (qLo : ℝ) ≤ x.denote env) (hhi : x.denote env ≤ (qHi : ℝ)) :
    e ∈ Set.Icc lo hi := by
  rw [← hlo_eq, ← hhi_eq, ← hx]
  exact ⟨hlo, hhi⟩

theorem reify_mem_Icc_of_pos {Γ : List STy} (env : DenoteEnv Γ)
    (tlo tx thi : Term Γ .real) (lo x hi : ℝ)
    (hlo : tlo.denote env = lo) (hx : tx.denote env = x) (hhi : thi.denote env = hi)
    (hpos : 0 < (Term.sAnd (Term.ltReal tlo tx) (Term.ltReal tx thi)).denote env) :
    x ∈ Set.Icc lo hi := by
  have ⟨h1, h2⟩ := (denote_sAnd_pos_iff (Term.ltReal tlo tx) (Term.ltReal tx thi) env).1 hpos
  have h1' := reify_lt_of_pos env tlo tx lo x hlo hx h1
  have h2' := reify_lt_of_pos env tx thi x hi hx hhi h2
  exact ⟨le_of_lt h1', le_of_lt h2'⟩

end

end Helpers

/-! ### MetaM Reifier -/

public meta section

open Lean Meta
open Smooth.Lang

/-- Result of reifying a proposition or subexpression into a `Smooth.Lang.Term`. -/
structure ReifyResult where
  term  : Expr
  proof : Expr
  deriving Inhabited

/-- Classification of reified proposition goals. -/
inductive GoalKind where
  | realPos
  | realIcc
  | forall01
  | exists01
  | sboolConj
  | sboolDisj
  deriving Inhabited, BEq, Repr

/-- Result of reifying a top-level proposition `P : Prop`. -/
structure GoalReify where
  kind   : GoalKind
  term   : Expr
  proof  : Expr
  lo?    : Option Expr := none
  hi?    : Option Expr := none
  loRat? : Option Rat := none
  hiRat? : Option Rat := none
  deriving Inhabited

def GoalReify.toReifyResult (g : GoalReify) : ReifyResult :=
  ⟨g.term, g.proof⟩

private structure RealCoreRes where
  term  : Expr
  proof : Expr
  rat?  : Option (Rat × Expr) := none

private def mkSTyExpr : STy → Expr
  | .unit => mkConst ``STy.unit
  | .real => mkConst ``STy.real
  | .sbool => mkConst ``STy.sbool
  | .int => mkConst ``STy.int
  | .bool => mkConst ``STy.bool
  | .prod α β => mkApp2 (mkConst ``STy.prod) (mkSTyExpr α) (mkSTyExpr β)
  | .fn α β => mkApp2 (mkConst ``STy.fn) (mkSTyExpr α) (mkSTyExpr β)

private def mkNilSTy : Expr :=
  mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``STy)

private def mkSTyList (tys : List STy) : Expr :=
  tys.foldr (fun t acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) (mkSTyExpr t) acc)
    mkNilSTy

private def mkRatExpr (q : Rat) : Expr :=
  mkApp2 (mkConst ``mkRat) (toExpr q.num) (toExpr q.den)

private def mkDenoteEnvNil : Expr :=
  mkConst ``DenoteEnv.nil

private def mkDenoteEnvCons (τExpr γExpr valExpr envExpr : Expr) : Expr :=
  mkAppN (mkConst ``DenoteEnv.cons) #[τExpr, γExpr, valExpr, envExpr]

private def lookupCtx? (ctx : List (FVarId × STy)) (fid : FVarId) : Option (STy × Expr) :=
  match ctx with
  | [] => none
  | (x, τ) :: rest =>
      let restExpr := mkSTyList (rest.map (·.2))
      let τExpr := mkSTyExpr τ
      if x == fid then
        some (τ, mkApp2 (mkConst ``Member.here) τExpr restExpr)
      else
        match lookupCtx? rest fid with
        | none => none
        | some (σ, mem) =>
            some (σ, mkAppN (mkConst ``Member.there) #[mkSTyExpr σ, τExpr, restExpr, mem])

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
  | _ => return none

private def mkRatDecideEq (q₁Expr q₂Expr : Expr) : MetaM Expr := do
  let eqExpr ← mkEq q₁Expr q₂Expr
  let inst ← synthInstance (mkApp (mkConst ``Decidable) eqExpr)
  let hTrue ← mkEqRefl (mkConst ``Bool.true)
  return mkAppN (mkConst ``of_decide_eq_true) #[eqExpr, inst, hTrue]

private def mkRatCastReal (qExpr : Expr) : MetaM Expr :=
  mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some qExpr]

private def mkRatLitRes (γExpr envExpr : Expr) (q : Rat) (rExpr hCast : Expr) :
    MetaM RealCoreRes := do
  let qExpr := mkRatExpr q
  let t := mkApp2 (mkConst ``Term.ratLit) γExpr qExpr
  let pf := mkAppN (mkConst ``reify_ratLit) #[γExpr, envExpr, qExpr, rExpr, hCast]
  return ⟨t, pf, some (q, hCast)⟩

private def tryReifyNatCast (γExpr envExpr e nExpr : Expr) : MetaM (Option RealCoreRes) := do
  let some n ← evalNatLit? nExpr | return none
  let q : Rat := (n : Rat)
  let nLit := mkNatLit n
  if ← isDefEq nLit nExpr then
    let hCast := mkApp (mkConst ``ratCast_natLit) nLit
    if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal (mkRatExpr q)) e) then
      return some (← mkRatLitRes γExpr envExpr q e hCast)
  return none

private def tryReifyIntCast (γExpr envExpr e zExpr : Expr) : MetaM (Option RealCoreRes) := do
  let some z ← evalIntLit? zExpr | return none
  let q : Rat := (z : Rat)
  let zLit := toExpr z
  if ← isDefEq zLit zExpr then
    let hCast := mkApp (mkConst ``ratCast_intLit) zLit
    if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal (mkRatExpr q)) e) then
      return some (← mkRatLitRes γExpr envExpr q e hCast)
  return none

private def tryReifyRatCast (γExpr envExpr e qArg : Expr) : MetaM (Option RealCoreRes) := do
  let some q ← evalRatLit? qArg | return none
  let qExpr := mkRatExpr q
  let hq ← mkRatDecideEq qExpr qArg
  let instRC ← synthInstance (mkApp (mkConst ``RatCast [Level.zero]) (mkConst ``Real))
  let ratCastFn := mkApp2 (mkConst ``Rat.cast [Level.zero]) (mkConst ``Real) instRC
  let hCast ← mkCongrArg ratCastFn hq
  if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
    return some (← mkRatLitRes γExpr envExpr q e hCast)
  return none

private def tryReifyAtomicRat (γExpr envExpr e : Expr) : MetaM (Option RealCoreRes) := do
  let e := e.consumeMData
  match_expr e with
  | Zero.zero _ _ =>
      let instDR ← synthInstance (mkApp (mkConst ``DivisionRing [Level.zero]) (mkConst ``Real))
      let hCast := mkApp2 (mkConst ``Rat.cast_zero [Level.zero]) (mkConst ``Real) instDR
      if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal (mkRatExpr 0)) e) then
        return some (← mkRatLitRes γExpr envExpr 0 e hCast)
      return none
  | One.one _ _ =>
      let instDR ← synthInstance (mkApp (mkConst ``DivisionRing [Level.zero]) (mkConst ``Real))
      let hCast := mkApp2 (mkConst ``Rat.cast_one [Level.zero]) (mkConst ``Real) instDR
      if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal (mkRatExpr 1)) e) then
        return some (← mkRatLitRes γExpr envExpr 1 e hCast)
      return none
  | OfNat.ofNat _ nExpr _ =>
      let some n ← evalNatLit? nExpr | return none
      let q : Rat := (n : Rat)
      let qExpr := mkRatExpr q
      if n == 0 then
        let hCast ← mkAppOptM ``Rat.cast_zero #[some (mkConst ``Real), none]
        if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
          return some (← mkRatLitRes γExpr envExpr q e hCast)
      else if n == 1 then
        let hCast ← mkAppOptM ``Rat.cast_one #[some (mkConst ``Real), none]
        if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
          return some (← mkRatLitRes γExpr envExpr q e hCast)
      else
        let nLit := mkNatLit n
        let instAtLeastTwo ← synthInstance (mkApp (mkConst ``Nat.AtLeastTwo) nLit)
        let hCast := mkApp2 (mkConst ``ratCast_mkRat_ofNat) nLit instAtLeastTwo
        if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
          return some (← mkRatLitRes γExpr envExpr q e hCast)
      return none
  | NatCast.natCast _ _ nExpr => tryReifyNatCast γExpr envExpr e nExpr
  | Nat.cast _ _ nExpr => tryReifyNatCast γExpr envExpr e nExpr
  | IntCast.intCast _ _ zExpr => tryReifyIntCast γExpr envExpr e zExpr
  | Int.cast _ _ zExpr => tryReifyIntCast γExpr envExpr e zExpr
  | RatCast.ratCast _ _ qArg => tryReifyRatCast γExpr envExpr e qArg
  | Rat.cast _ _ qArg => tryReifyRatCast γExpr envExpr e qArg
  | OfScientific.ofScientific _ _ mExpr sExpr expExpr =>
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
      if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
        return some (← mkRatLitRes γExpr envExpr q e hCast)
      return none
  | _ => return none

private def unaryOpOfConst? (c : Name) : Option Name :=
  if c == ``Real.exp then some ``UnaryOp.exp
  else if c == ``Real.log then some ``UnaryOp.log
  else if c == ``Real.sqrt then some ``UnaryOp.sqrt
  else if c == ``Real.sin then some ``UnaryOp.sin
  else if c == ``Real.cos then some ``UnaryOp.cos
  else if c == ``Real.tan then some ``UnaryOp.tan
  else if c == ``Real.arctan then some ``UnaryOp.atan
  else if c == ``Real.arcsin then some ``UnaryOp.asin
  else if c == ``Real.arccos then some ``UnaryOp.acos
  else if c == ``Real.sinh then some ``UnaryOp.sinh
  else if c == ``Real.cosh then some ``UnaryOp.cosh
  else if c == ``Real.tanh then some ``UnaryOp.tanh
  else if c == ``Real.arsinh then some ``UnaryOp.asinh
  else if c == ``Real.arcosh then some ``UnaryOp.acosh
  else if c == ``Real.artanh then some ``UnaryOp.atanh
  else if c == ``Real.Gamma then some ``UnaryOp.gamma
  else none

private def mkUnaryRes (γExpr envExpr opConst tArg xArg hx : Expr) : RealCoreRes :=
  let t := mkApp3 (mkConst ``Term.unaryOp) γExpr opConst tArg
  let pf := mkAppN (mkConst ``reify_unary) #[γExpr, envExpr, opConst, tArg, xArg, hx]
  ⟨t, pf, none⟩

private def mkBinaryRes (γExpr envExpr opConst ta tb xa xb ha hb : Expr) : RealCoreRes :=
  let t := mkAppN (mkConst ``Term.binaryOp) #[γExpr, opConst, ta, tb]
  let pf := mkAppN (mkConst ``reify_binary) #[γExpr, envExpr, opConst, ta, tb, xa, xb, ha, hb]
  ⟨t, pf, none⟩

mutual

private partial def reifyBinaryOp (ctx : List (FVarId × STy)) (envExpr γExpr : Expr)
    (opName : Name) (a b : Expr) : MetaM RealCoreRes := do
  let aRes ← reifyRealCore ctx envExpr a
  let bRes ← reifyRealCore ctx envExpr b
  return mkBinaryRes γExpr envExpr (mkConst opName) aRes.term bRes.term a b aRes.proof bRes.proof

private partial def reifyDivOp (ctx : List (FVarId × STy)) (envExpr γExpr e a b : Expr)
    (divFnName : Name) : MetaM RealCoreRes := do
  let aRes ← reifyRealCore ctx envExpr a
  let bRes ← reifyRealCore ctx envExpr b
  if let (some (qa, ha), some (qb, hb)) := (aRes.rat?, bRes.rat?) then
    let q := qa / qb
    let qExpr := mkRatExpr q
    let qDiv ← mkAppM ``HDiv.hDiv #[mkRatExpr qa, mkRatExpr qb]
    let hq ← mkRatDecideEq qExpr qDiv
    let hDiv := mkAppN (mkConst ``ratCast_div) #[mkRatExpr qa, mkRatExpr qb, a, b, ha, hb]
    let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qDiv, hq, ← mkAppM divFnName #[a, b], hDiv]
    if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
      return ← mkRatLitRes γExpr envExpr q e hCast
  return mkBinaryRes γExpr envExpr (mkConst ``BinaryOp.div) aRes.term bRes.term a b aRes.proof bRes.proof

private partial def reifyPowOp (ctx : List (FVarId × STy)) (envExpr γExpr a b : Expr) :
    MetaM (Option RealCoreRes) := do
  let bTy ← whnf (← inferType b)
  if bTy.isConstOf ``Nat then
    let aRes ← reifyRealCore ctx envExpr a
    let nExpr ← match ← evalNatLit? b with
      | some n =>
          let lit := mkNatLit n
          if ← isDefEq lit b then pure lit else pure b
      | none => pure b
    let t := mkApp3 (mkConst ``Term.powNat) γExpr nExpr aRes.term
    let pf := mkAppN (mkConst ``reify_powNat) #[γExpr, envExpr, nExpr, aRes.term, a, aRes.proof]
    return some ⟨t, pf, none⟩
  else if bTy.isConstOf ``Real then
    return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.positivePow a b)
  else if bTy.isConstOf ``Int then
    if let some z ← evalIntLit? b then
      let aRes ← reifyRealCore ctx envExpr a
      if z ≥ 0 then
        let nLit := mkNatLit z.toNat
        if ← isDefEq (toExpr z) b then
          let t := mkApp3 (mkConst ``Term.powNat) γExpr nLit aRes.term
          let pf := mkAppN (mkConst ``reify_zpow_nat) #[γExpr, envExpr, nLit, aRes.term, a, aRes.proof]
          return some ⟨t, pf, none⟩
      else
        let nLit := mkNatLit z.natAbs
        if ← isDefEq (toExpr z) b then
          let t := mkApp3 (mkConst ``Term.unaryOp) γExpr (mkConst ``UnaryOp.recip)
            (mkApp3 (mkConst ``Term.powNat) γExpr nLit aRes.term)
          let pf := mkAppN (mkConst ``reify_zpow_neg) #[γExpr, envExpr, nLit, aRes.term, a, aRes.proof]
          return some ⟨t, pf, none⟩
  return none

private partial def reifyRealMatch? (ctx : List (FVarId × STy)) (envExpr γExpr e : Expr) :
    MetaM (Option RealCoreRes) := do
  match_expr e with
  | Neg.neg α _ a =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let aRes ← reifyRealCore ctx envExpr a
      if let some (qa, ha) := aRes.rat? then
        let q := -qa
        let qExpr := mkRatExpr q
        let qNeg ← mkAppM ``Neg.neg #[mkRatExpr qa]
        let hq ← mkRatDecideEq qExpr qNeg
        let hNeg := mkApp3 (mkConst ``ratCast_neg) (mkRatExpr qa) a ha
        let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qNeg, hq, ← mkAppM ``Neg.neg #[a], hNeg]
        if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
          return some (← mkRatLitRes γExpr envExpr q e hCast)
      return some (mkUnaryRes γExpr envExpr (mkConst ``UnaryOp.neg) aRes.term a aRes.proof)
  | Inv.inv α _ a =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let aRes ← reifyRealCore ctx envExpr a
      if let some (qa, ha) := aRes.rat? then
        let q := qa⁻¹
        let qExpr := mkRatExpr q
        let qInv ← mkAppM ``Inv.inv #[mkRatExpr qa]
        let hq ← mkRatDecideEq qExpr qInv
        let hInv := mkApp3 (mkConst ``ratCast_inv) (mkRatExpr qa) a ha
        let hCast := mkAppN (mkConst ``ratCast_congr) #[qExpr, qInv, hq, ← mkAppM ``Inv.inv #[a], hInv]
        if ← isDefEq (← inferType hCast) (← mkEq (← mkRatCastReal qExpr) e) then
          return some (← mkRatLitRes γExpr envExpr q e hCast)
      return some (mkUnaryRes γExpr envExpr (mkConst ``UnaryOp.recip) aRes.term a aRes.proof)
  | abs α _ _ a =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      let aRes ← reifyRealCore ctx envExpr a
      return some (mkUnaryRes γExpr envExpr (mkConst ``UnaryOp.abs) aRes.term a aRes.proof)
  | HAdd.hAdd α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.add a b)
  | Add.add α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.add a b)
  | HSub.hSub α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.sub a b)
  | Sub.sub α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.sub a b)
  | HMul.hMul α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.mul a b)
  | Mul.mul α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.mul a b)
  | HDiv.hDiv α β γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq β (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      return some (← reifyDivOp ctx envExpr γExpr e a b ``HDiv.hDiv)
  | Div.div α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      return some (← reifyDivOp ctx envExpr γExpr e a b ``Div.div)
  | Max.max α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.max a b)
  | Min.min α _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.min a b)
  | HPow.hPow α _ γ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) || !(← isDefEq γ (mkConst ``Real)) then
        return none
      reifyPowOp ctx envExpr γExpr a b
  | Pow.pow α _ _ a b =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      reifyPowOp ctx envExpr γExpr a b
  | Real.rpow a b =>
      return some (← reifyBinaryOp ctx envExpr γExpr ``BinaryOp.positivePow a b)
  | _root_.deriv _ _ _ _ _ _ f x =>
      let fRes ← reifyRealFn ctx envExpr f
      let xRes ← reifyRealCore ctx envExpr x
      let t := mkApp3 (mkConst ``Term.deriv) γExpr fRes.term xRes.term
      let pf := mkAppN (mkConst ``reify_deriv) #[γExpr, envExpr, fRes.term, f, xRes.term, x, fRes.proof, xRes.proof]
      return some ⟨t, pf, none⟩
  | _root_.iteratedDeriv _ _ _ _ _ n f x =>
      let nExpr ← match ← evalNatLit? n with
        | some nv =>
            let lit := mkNatLit nv
            if ← isDefEq lit n then pure lit else pure n
        | none => pure n
      let fRes ← reifyRealFn ctx envExpr f
      let xRes ← reifyRealCore ctx envExpr x
      let t := mkAppN (mkConst ``Term.nthDeriv) #[γExpr, nExpr, fRes.term, xRes.term]
      let pf := mkAppN (mkConst ``reify_iteratedDeriv) #[γExpr, envExpr, nExpr, fRes.term, f, xRes.term, x, fRes.proof, xRes.proof]
      return some ⟨t, pf, none⟩
  | intervalIntegral _ _ _ f a b μ =>
      let volReal ← mkAppOptM ``MeasureTheory.volume #[some (mkConst ``Real), none]
      if !(← isDefEq μ volReal) then
        throwError "reifyRealExpr: unsupported measure {μ} in intervalIntegral (expected volume)"
      let fRes ← reifyRealFn ctx envExpr f
      let aRes ← reifyRealCore ctx envExpr a
      let bRes ← reifyRealCore ctx envExpr b
      if let (some (0, ha0), some (1, hb1)) := (aRes.rat?, bRes.rat?) then
        let t := mkApp2 (mkConst ``Term.integral01) γExpr fRes.term
        let pf := mkAppN (mkConst ``reify_integral01_eq) #[γExpr, envExpr, fRes.term, f, a, b, fRes.proof, ha0, hb1]
        return some ⟨t, pf, none⟩
      else
        let γ1 := mkSTyList (.real :: ctx.map (·.2))
        let wkStep := mkAppN (mkConst ``Wk.step) #[γExpr, γExpr, mkConst ``STy.real, mkApp (mkConst ``Wk.id) γExpr]
        let fnRR := mkSTyExpr (.fn .real .real)
        let rTy := mkSTyExpr .real
        let tfWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, fnRR, wkStep, fRes.term]
        let taWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, rTy, wkStep, aRes.term]
        let tbWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, rTy, wkStep, bRes.term]
        let var0 := mkApp3 (mkConst ``Term.var) γ1 rTy (mkApp2 (mkConst ``Member.here) rTy γExpr)
        let diffBA := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.sub, tbWk, taWk]
        let scaled := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.mul, diffBA, var0]
        let arg := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.add, taWk, scaled]
        let appTerm := mkAppN (mkConst ``Term.app) #[γ1, rTy, rTy, tfWk, arg]
        let lamTerm := mkAppN (mkConst ``Term.lam) #[γExpr, rTy, rTy, appTerm]
        let intTerm := mkApp2 (mkConst ``Term.integral01) γExpr lamTerm
        let outerDiff := mkAppN (mkConst ``Term.binaryOp) #[γExpr, mkConst ``BinaryOp.sub, bRes.term, aRes.term]
        let t := mkAppN (mkConst ``Term.binaryOp) #[γExpr, mkConst ``BinaryOp.mul, outerDiff, intTerm]
        let pf := mkAppN (mkConst ``reify_integral_Iab)
          #[γExpr, envExpr, aRes.term, bRes.term, fRes.term, a, b, f, aRes.proof, bRes.proof, fRes.proof]
        return some ⟨t, pf, none⟩
  | _ => return none

private partial def reifyRealCore (ctx : List (FVarId × STy)) (envExpr : Expr) (e : Expr) :
    MetaM RealCoreRes := do
  let e := (← instantiateMVars e).consumeMData
  let γExpr := mkSTyList (ctx.map (·.2))
  -- 1. Free variable in `ctx` or local let-binding
  if e.isFVar then
    let fid := e.fvarId!
    if let some (τ, memExpr) := lookupCtx? ctx fid then
      if τ == .real then
        let lookupExpr := mkAppN (mkConst ``DenoteEnv.lookup) #[mkConst ``STy.real, γExpr, memExpr, envExpr]
        if ← isDefEq lookupExpr e then
          let t := mkApp3 (mkConst ``Term.var) γExpr (mkConst ``STy.real) memExpr
          let pf := mkAppN (mkConst ``reify_var_eq) #[γExpr, mkConst ``STy.real, envExpr, memExpr, e, ← mkEqRefl e]
          return ⟨t, pf, none⟩
        else
          throwError "reifyRealExpr: environment {envExpr} does not evaluate variable {e} to itself"
      else
        throwError "reifyRealExpr: variable {e} has smooth type {repr τ}, expected .real"
    else
      let lctx ← getLCtx
      if let some ldecl := lctx.find? fid then
        if ldecl.isLet then
          return ← reifyRealCore ctx envExpr ldecl.value
      throwError "reifyRealExpr: free variable {e} is not in reification context"
  -- 2. Local let-binding in expression
  if let .letE n ty val body _ := e then
    if ← isDefEq ty (mkConst ``Real) then
      let valRes ← reifyRealCore ctx envExpr val
      return ← withLocalDecl n .default ty fun xFVar => do
        let bodyInst := body.instantiate1 xFVar
        let newCtx := (xFVar.fvarId!, .real) :: ctx
        let newEnv := mkDenoteEnvCons (mkConst ``STy.real) γExpr xFVar envExpr
        let bodyRes ← reifyRealCore newCtx newEnv bodyInst
        let fLam ← mkLambdaFVars #[xFVar] bodyInst
        let hBodyLam ← mkLambdaFVars #[xFVar] bodyRes.proof
        let t := mkAppN (mkConst ``Term.letE) #[γExpr, mkConst ``STy.real, mkConst ``STy.real,
          valRes.term, bodyRes.term]
        let pf := mkAppN (mkConst ``reify_let) #[γExpr, mkConst ``STy.real, mkConst ``STy.real,
          envExpr, valRes.term, val, bodyRes.term, fLam, valRes.proof, hBodyLam]
        return ⟨t, pf, none⟩
    else
      return ← reifyRealCore ctx envExpr (body.instantiate1 val)
  -- 3. Atomic rational literals
  if let some ratRes ← tryReifyAtomicRat γExpr envExpr e then
    return ratRes
  -- 4. `Real.pi`
  if e.isConstOf ``Real.pi then
    return ⟨mkApp (mkConst ``Term.pi) γExpr, mkApp2 (mkConst ``reify_pi) γExpr envExpr, none⟩
  -- 5. Pattern match standard Mathlib & arithmetic forms
  if let some res ← reifyRealMatch? ctx envExpr γExpr e then
    return res
  -- 6. Unary Mathlib functions of arity 1
  if e.isApp then
    let fn := e.appFn!
    let arg := e.appArg!
    if let some fnName := fn.constName? then
      if let some opName := unaryOpOfConst? fnName then
        let argRes ← reifyRealCore ctx envExpr arg
        return mkUnaryRes γExpr envExpr (mkConst opName) argRes.term arg argRes.proof
  -- 7. Controlled beta / Function.comp / id / core reduction
  let eBeta := e.headBeta
  if eBeta != e then
    return ← reifyRealCore ctx envExpr eBeta
  if e.isAppOfArity ``Function.comp 6 || e.isAppOfArity ``id 2 then
    if let some eUnfolded ← unfoldDefinition? e then
      return ← reifyRealCore ctx envExpr eUnfolded
  let eCore ← whnfCore e
  if eCore != e then
    return ← reifyRealCore ctx envExpr eCore
  throwError "reifyRealExpr: unsupported real expression{indentExpr e}"

/-- Reify a function expression `f : ℝ → ℝ` into `(tf : Term Γ (.fn .real .real), pf : tf.denote env = f)`. -/
private partial def reifyRealFn (ctx : List (FVarId × STy)) (envExpr : Expr) (f : Expr) :
    MetaM ReifyResult := do
  let f := (← instantiateMVars f).consumeMData
  let γExpr := mkSTyList (ctx.map (·.2))
  let rTy := mkSTyExpr .real
  match f with
  | .lam xName xTy body bi =>
      if !(← isDefEq xTy (mkConst ``Real)) then
        throwError "reifyRealFn: expected ℝ domain, got {xTy}"
      withLocalDecl xName bi xTy fun xFVar => do
        let bodyInst := body.instantiate1 xFVar
        let newCtx := (xFVar.fvarId!, .real) :: ctx
        let newEnv := mkDenoteEnvCons rTy γExpr xFVar envExpr
        let bodyRes ← reifyRealCore newCtx newEnv bodyInst
        let hBodyLam ← mkLambdaFVars #[xFVar] bodyRes.proof
        let tLam := mkAppN (mkConst ``Term.lam) #[γExpr, rTy, rTy, bodyRes.term]
        let pf := mkAppN (mkConst ``reify_lam) #[γExpr, rTy, rTy, envExpr, bodyRes.term, f, hBodyLam]
        return ⟨tLam, pf⟩
  | _ =>
      withLocalDecl `x .default (mkConst ``Real) fun xFVar => do
        let bodyInst := (mkApp f xFVar).headBeta
        let newCtx := (xFVar.fvarId!, .real) :: ctx
        let newEnv := mkDenoteEnvCons rTy γExpr xFVar envExpr
        let bodyRes ← reifyRealCore newCtx newEnv bodyInst
        let hBodyLam ← mkLambdaFVars #[xFVar] bodyRes.proof
        let tLam := mkAppN (mkConst ``Term.lam) #[γExpr, rTy, rTy, bodyRes.term]
        let pf := mkAppN (mkConst ``reify_lam) #[γExpr, rTy, rTy, envExpr, bodyRes.term, f, hBodyLam]
        return ⟨tLam, pf⟩

end

/-- Reify a Lean real expression `e : ℝ` in context `ctx` under environment `envExpr`
    into `(term : Term Γ .real, proof : term.denote envExpr = e)`. -/
def reifyRealExpr (ctx : List (FVarId × STy)) (envExpr : Expr) (e : Expr) :
    MetaM (Expr × Expr) := do
  let res ← reifyRealCore ctx envExpr e
  return (res.term, res.proof)

private def isRealZero (e : Expr) : MetaM (Option Expr) := do
  let res ← tryReifyAtomicRat mkNilSTy mkDenoteEnvNil e
  match res with
  | some ⟨_, _, some (0, h0)⟩ => return some h0
  | _ => return none

private def isRealOne (e : Expr) : MetaM (Option Expr) := do
  let res ← tryReifyAtomicRat mkNilSTy mkDenoteEnvNil e
  match res with
  | some ⟨_, _, some (1, h1)⟩ => return some h1
  | _ => return none

private def matchRealIccMem? (P : Expr) : Option (Expr × Expr × Expr) :=
  match_expr P with
  | Membership.mem _ _ _ s x =>
      match_expr s with
      | Set.Icc _ _ lo hi => some (x, lo, hi)
      | _ => none
  | _ => none

private def matchRealLe? (P : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr P with
  | LE.le α _ a b =>
      if ← isDefEq α (mkConst ``Real) then return some (a, b) else return none
  | _ => return none

private def matchRealIccAnd? (P : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  match_expr P with
  | And p1 p2 =>
      let some (lo, x1) ← matchRealLe? p1 | return none
      let some (x2, hi) ← matchRealLe? p2 | return none
      if ← isDefEq x1 x2 then
        return some (x1, lo, hi)
      return none
  | _ => return none

private def matchForallIccStrict? (P : Expr) : MetaM (Option (Name × BinderInfo × Expr × Expr × Expr × Bool)) := do
  let P := P.consumeMData
  if let .forallE xName xTy inner bi := P then
    if ← isDefEq xTy (mkConst ``Real) then
      if let .forallE _ dom body _ := inner then
        if !body.hasLooseBVar 0 then
          if let some (xBVar, lo, hi) := matchRealIccMem? dom then
            if xBVar == mkBVar 0 then
              return some (xName, bi, lo, hi, body.lowerLooseBVars 1 1, true)
          else if let some (lo, xBVar) ← matchRealLe? dom then
            if xBVar == mkBVar 0 then
              if let .forallE _ dom2 body2 _ := body then
                if !body2.hasLooseBVar 0 then
                  if let some (xBVar2, hi) ← matchRealLe? dom2 then
                    if xBVar2 == mkBVar 1 then
                      return some (xName, bi, lo, hi, (body2.lowerLooseBVars 1 1).lowerLooseBVars 1 1, false)
  return none

private def matchExistsIcc? (P : Expr) :
    MetaM (Option (Name × BinderInfo × Expr × Expr × Expr × Bool)) := do
  match_expr P with
  | Exists α pred =>
      if !(← isDefEq α (mkConst ``Real)) then return none
      if let .lam xName _ body bi := pred.consumeMData then
        let matchAnd? : Option (Expr × Expr × Expr × Bool) := match_expr body with
          | And lhs rhs =>
              match matchRealIccMem? lhs with
              | some (xBVar, lo, hi) =>
                  if xBVar == mkBVar 0 then some (lo, hi, rhs, true) else none
              | none => none
          | _ => none
        if let some (lo, hi, rhs, isIcc) := matchAnd? then
          return some (xName, bi, lo, hi, rhs, isIcc)
        -- Also match `∃ x, lo ≤ x ∧ x ≤ hi ∧ P x` (right-associated `And`)
        let matchLeAnd? : Option (Expr × Expr × Expr) := match_expr body with
          | And p1 p23 =>
              match_expr p23 with
              | And p2 p3 =>
                  match_expr p1 with
                  | LE.le α1 _ lo x1 =>
                      match_expr p2 with
                      | LE.le α2 _ x2 hi =>
                          if x1 == mkBVar 0 && x2 == mkBVar 0 && α1.isConstOf ``Real && α2.isConstOf ``Real then
                            some (lo, hi, p3)
                          else none
                      | _ => none
                  | _ => none
              | _ => none
          | _ => none
        if let some (lo, hi, rhs) := matchLeAnd? then
          return some (xName, bi, lo, hi, rhs, false)
      return none
  | _ => return none

private def mkForallRescaledTerm (γExpr taExpr tbExpr tpTerm : Expr) : Expr :=
  let rTy := mkSTyExpr .real
  let sbTy := mkSTyExpr .sbool
  let fnRS := mkSTyExpr (.fn .real .sbool)
  let γ1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``STy) rTy γExpr
  let wkStep := mkAppN (mkConst ``Wk.step) #[γExpr, γExpr, rTy, mkApp (mkConst ``Wk.id) γExpr]
  let tLam := mkAppN (mkConst ``Term.lam) #[γExpr, rTy, sbTy, tpTerm]
  let tfWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, fnRS, wkStep, tLam]
  let taWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, rTy, wkStep, taExpr]
  let tbWk := mkAppN (mkConst ``Term.wk) #[γExpr, γ1, rTy, wkStep, tbExpr]
  let var0 := mkApp3 (mkConst ``Term.var) γ1 rTy (mkApp2 (mkConst ``Member.here) rTy γExpr)
  let diffBA := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.sub, tbWk, taWk]
  let scaled := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.mul, diffBA, var0]
  let arg := mkAppN (mkConst ``Term.binaryOp) #[γ1, mkConst ``BinaryOp.add, taWk, scaled]
  let appTerm := mkAppN (mkConst ``Term.app) #[γ1, rTy, sbTy, tfWk, arg]
  mkAppN (mkConst ``Term.lam) #[γExpr, rTy, sbTy, appTerm]

private def reifyRelReal (ctx : List (FVarId × STy)) (envExpr γExpr : Expr)
    (termCtor lemmaName : Name) (α a b : Expr) : MetaM (Option ReifyResult) := do
  if !(← isDefEq α (mkConst ``Real)) then
    return none
  let (ta, ha) ← reifyRealExpr ctx envExpr a
  let (tb, hb) ← reifyRealExpr ctx envExpr b
  let term := mkApp3 (mkConst termCtor) γExpr ta tb
  let pf := mkAppN (mkConst lemmaName) #[γExpr, envExpr, ta, tb, a, b, ha, hb]
  return some ⟨term, pf⟩

mutual

private partial def reifySBoolMatch? (ctx : List (FVarId × STy)) (envExpr γExpr P : Expr) :
    MetaM (Option ReifyResult) := do
  match_expr P with
  | And p1 p2 =>
      let r1 ← reifySBoolExpr ctx envExpr p1
      let r2 ← reifySBoolExpr ctx envExpr p2
      let term := mkApp3 (mkConst ``Term.sAnd) γExpr r1.term r2.term
      let pf := mkAppN (mkConst ``reify_and_of_pos)
        #[γExpr, envExpr, r1.term, r2.term, p1, p2, r1.proof, r2.proof]
      return some ⟨term, pf⟩
  | Or p1 p2 =>
      let r1 ← reifySBoolExpr ctx envExpr p1
      let r2 ← reifySBoolExpr ctx envExpr p2
      let term := mkApp3 (mkConst ``Term.sOr) γExpr r1.term r2.term
      let pf := mkAppN (mkConst ``reify_or_of_pos)
        #[γExpr, envExpr, r1.term, r2.term, p1, p2, r1.proof, r2.proof]
      return some ⟨term, pf⟩
  | LT.lt α _ a b => reifyRelReal ctx envExpr γExpr ``Term.ltReal ``reify_lt_of_pos α a b
  | GT.gt α _ a b => reifyRelReal ctx envExpr γExpr ``Term.gtReal ``reify_gt_of_pos α a b
  | LE.le α _ a b => reifyRelReal ctx envExpr γExpr ``Term.ltReal ``reify_le_of_pos α a b
  | GE.ge α _ a b => reifyRelReal ctx envExpr γExpr ``Term.gtReal ``reify_ge_of_pos α a b
  | _ => return none

private partial def reifyQuantBody (ctx : List (FVarId × STy)) (envExpr γExpr : Expr)
    (xName : Name) (bi : BinderInfo) (body : Expr) : MetaM (Expr × Expr × Expr) := do
  let rTy := mkSTyExpr .real
  withLocalDecl xName bi (mkConst ``Real) fun xFVar => do
    let bodyInst := body.instantiate1 xFVar
    let newCtx := (xFVar.fvarId!, .real) :: ctx
    let newEnv := mkDenoteEnvCons rTy γExpr xFVar envExpr
    let bRes ← reifySBoolExpr newCtx newEnv bodyInst
    let pPred ← mkLambdaFVars #[xFVar] bodyInst
    let hpLam ← mkLambdaFVars #[xFVar] bRes.proof
    return (bRes.term, pPred, hpLam)

/-- Reify a proposition `P : Prop` into `(term : Term Γ .sbool, proof : 0 < term.denote env → P)`. -/
partial def reifySBoolExpr (ctx : List (FVarId × STy)) (envExpr : Expr) (P : Expr) :
    MetaM ReifyResult := do
  let P := (← instantiateMVars P).consumeMData
  let γExpr := mkSTyList (ctx.map (·.2))
  let rTy := mkSTyExpr .real
  let sbTy := mkSTyExpr .sbool
  -- 1. Bounded universal quantification `∀ x ∈ Set.Icc a b, ...` or `∀ x, a ≤ x → x ≤ b → ...`
  if let some (xName, bi, lo, hi, body, isIcc) ← matchForallIccStrict? P then
    let (tpTerm, pPred, hpLam) ← reifyQuantBody ctx envExpr γExpr xName bi body
    let tLam := mkAppN (mkConst ``Term.lam) #[γExpr, rTy, sbTy, tpTerm]
    if let (some h0, some h1) := (← isRealZero lo, ← isRealOne hi) then
      let term := mkApp2 (mkConst ``Term.forall01) γExpr tLam
      let lemmaName := if isIcc then ``reify_forallIcc01_eq_of_pos else ``reify_forallLe01_of_pos
      let pf := mkAppN (mkConst lemmaName) #[γExpr, envExpr, tpTerm, lo, hi, pPred, h0, h1, hpLam]
      return ⟨term, pf⟩
    else
      let (ta, ha) ← reifyRealExpr ctx envExpr lo
      let (tb, hb) ← reifyRealExpr ctx envExpr hi
      let term := mkApp2 (mkConst ``Term.forall01) γExpr (mkForallRescaledTerm γExpr ta tb tpTerm)
      let lemmaName := if isIcc then ``reify_forallIcc_of_pos else ``reify_forallLe_of_pos
      let pf := mkAppN (mkConst lemmaName) #[γExpr, envExpr, ta, tb, tpTerm, lo, hi, pPred, ha, hb, hpLam]
      return ⟨term, pf⟩
  -- 2. Bounded existential quantification `∃ x ∈ Set.Icc a b, ...` or `∃ x, a ≤ x ∧ x ≤ b ∧ ...`
  if let some (xName, bi, lo, hi, body, isIcc) ← matchExistsIcc? P then
    let (tpTerm, pPred, hpLam) ← reifyQuantBody ctx envExpr γExpr xName bi body
    let tLam := mkAppN (mkConst ``Term.lam) #[γExpr, rTy, sbTy, tpTerm]
    if let (some h0, some h1) := (← isRealZero lo, ← isRealOne hi) then
      let term := mkApp2 (mkConst ``Term.exists01) γExpr tLam
      let lemmaName := if isIcc then ``reify_existsIcc01_eq_of_pos else ``reify_existsLe01_of_pos
      let pf := mkAppN (mkConst lemmaName) #[γExpr, envExpr, tpTerm, lo, hi, pPred, h0, h1, hpLam]
      return ⟨term, pf⟩
    else
      let loRes ← reifyRealCore ctx envExpr lo
      let hiRes ← reifyRealCore ctx envExpr hi
      if let (some (qLo, hLo), some (qHi, hHi)) := (loRes.rat?, hiRes.rat?) then
        if qLo ≤ qHi then
          let qLoExpr := mkRatExpr qLo
          let qHiExpr := mkRatExpr qHi
          let leExpr ← mkAppM ``LE.le #[qLoExpr, qHiExpr]
          let instDec ← synthInstance (mkApp (mkConst ``Decidable) leExpr)
          let hTrue ← mkEqRefl (mkConst ``Bool.true)
          let hDec := mkAppN (mkConst ``of_decide_eq_true) #[leExpr, instDec, hTrue]
          let habProof := mkAppN (mkConst ``rat_le_of_eq_of_decide)
            #[qLoExpr, qHiExpr, lo, hi, hDec, hLo, hHi]
          let term := mkApp2 (mkConst ``Term.exists01) γExpr
            (mkForallRescaledTerm γExpr loRes.term hiRes.term tpTerm)
          let lemmaName := if isIcc then ``reify_existsIcc_of_pos else ``reify_existsLe_of_pos
          let pf := mkAppN (mkConst lemmaName)
            #[γExpr, envExpr, loRes.term, hiRes.term, tpTerm, lo, hi, pPred, habProof,
              loRes.proof, hiRes.proof, hpLam]
          return ⟨term, pf⟩
      throwError "reifySBoolExpr: existential quantifier only supported on [0, 1] or rational [a, b] with a ≤ b:{indentExpr P}"
  -- 3. Interval membership `x ∈ Set.Icc lo hi` nested inside an `.sbool` formula
  if let some (x, lo, hi) := matchRealIccMem? P then
    let (tlo, hlo) ← reifyRealExpr ctx envExpr lo
    let (tx, hx) ← reifyRealExpr ctx envExpr x
    let (thi, hhi) ← reifyRealExpr ctx envExpr hi
    let lt1 := mkApp3 (mkConst ``Term.ltReal) γExpr tlo tx
    let lt2 := mkApp3 (mkConst ``Term.ltReal) γExpr tx thi
    let term := mkApp3 (mkConst ``Term.sAnd) γExpr lt1 lt2
    let pf := mkAppN (mkConst ``reify_mem_Icc_of_pos)
      #[γExpr, envExpr, tlo, tx, thi, lo, x, hi, hlo, hx, hhi]
    return ⟨term, pf⟩
  -- 4. Propositional connectives and real inequalities
  if P.isConstOf ``True then
    let term := mkApp2 (mkConst ``Term.sboolLit) γExpr (mkConst ``Bool.true)
    let pf := mkApp2 (mkConst ``reify_sbool_true_of_pos) γExpr envExpr
    return ⟨term, pf⟩
  if let some res ← reifySBoolMatch? ctx envExpr γExpr P then
    return res
  let P' ← whnfCore P
  if P' != P then
    return ← reifySBoolExpr ctx envExpr P'
  throwError "reifySBoolExpr: unsupported proposition{indentExpr P}"

end

/-- Classify and reify a closed proposition `P : Prop` into a closed `Term [] .sbool` or
    `Term [] .real` with a verified soundness implication proof. -/
partial def reifyPropGoal (P : Expr) : MetaM GoalReify := do
  let P := (← instantiateMVars P).consumeMData
  let γExpr := mkNilSTy
  let envExpr := mkDenoteEnvNil
  let reifyIcc (x lo hi : Expr) : MetaM GoalReify := do
    let (tx, hx) ← reifyRealExpr [] envExpr x
    let loCore ← reifyRealCore [] envExpr lo
    let hiCore ← reifyRealCore [] envExpr hi
    match loCore.rat?, hiCore.rat? with
    | some (qLo, hLoEq), some (qHi, hHiEq) =>
        let qLoExpr := mkRatExpr qLo
        let qHiExpr := mkRatExpr qHi
        let qLoReal ← mkRatCastReal qLoExpr
        let qHiReal ← mkRatCastReal qHiExpr
        let pf := mkAppN (mkConst ``reify_mem_Icc_rat_of_bounds)
          #[γExpr, envExpr, tx, qLoExpr, qHiExpr, lo, hi, x, hLoEq, hHiEq, hx]
        return {
          kind := .realIcc
          term := tx
          proof := pf
          lo? := some qLoReal
          hi? := some qHiReal
          loRat? := some qLo
          hiRat? := some qHi
        }
    | _, _ =>
        let pf := mkAppN (mkConst ``reify_mem_Icc_of_bounds) #[γExpr, envExpr, tx, lo, hi, x, hx]
        return {
          kind := .realIcc
          term := tx
          proof := pf
          lo? := some lo
          hi? := some hi
          loRat? := none
          hiRat? := none
        }
  -- 1. `x ∈ Set.Icc lo hi`
  if let some (x, lo, hi) := matchRealIccMem? P then
    return ← reifyIcc x lo hi
  -- 2. `lo ≤ x ∧ x ≤ hi`
  if let some (x, lo, hi) ← matchRealIccAnd? P then
    return ← reifyIcc x lo hi
  -- 3. `∀ x ∈ Set.Icc a b, ...` (or `∀ x, a ≤ x → x ≤ b → ...`)
  if let some _ ← matchForallIccStrict? P then
    let res ← reifySBoolExpr [] envExpr P
    return { kind := .forall01, term := res.term, proof := res.proof }
  -- 4. `∃ x ∈ Set.Icc a b, ...`
  if let some _ ← matchExistsIcc? P then
    let res ← reifySBoolExpr [] envExpr P
    return { kind := .exists01, term := res.term, proof := res.proof }
  -- 5. `P₁ ∧ P₂` / `P₁ ∨ P₂` / inequalities
  match_expr P with
  | And _ _ =>
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .sboolConj, term := res.term, proof := res.proof }
  | Or _ _ =>
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .sboolDisj, term := res.term, proof := res.proof }
  | LT.lt _ _ _ _ =>
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .realPos, term := res.term, proof := res.proof }
  | GT.gt _ _ _ _ =>
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .realPos, term := res.term, proof := res.proof }
  | LE.le _ _ _ _ =>
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .realPos, term := res.term, proof := res.proof }
  | GE.ge _ _ _ _ =>
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .realPos, term := res.term, proof := res.proof }
  | _ =>
      let P' ← whnfCore P
      if P' != P then
        return ← reifyPropGoal P'
      let res ← reifySBoolExpr [] envExpr P
      return { kind := .realPos, term := res.term, proof := res.proof }

end

/-! ### Compile-Time Reification & Kernel Typecheck Tests -/

section Tests

open Lean Elab Command Term Meta

private meta def assertReifyRealClosed (label : String) (stx : TSyntax `term) : CommandElabM Unit :=
  liftTermElabM do
    let e ← Elab.Term.elabTerm stx (some (mkConst ``Real))
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let (tm, pf) ← Smooth.Tactic.reifyRealExpr [] (mkConst ``Smooth.Lang.DenoteEnv.nil) e
    Meta.check tm
    Meta.check pf
    let expectedTy ← mkEq (← mkAppM ``Smooth.Lang.Term.denote #[tm, mkConst ``Smooth.Lang.DenoteEnv.nil]) e
    let actualTy ← inferType pf
    if !(← isDefEq actualTy expectedTy) then
      throwError "test '{label}' failed: proof type{indentExpr actualTy}\nis not defeq to{indentExpr expectedTy}"

private meta def assertReifyRealOpen1 (label : String) (stxFn : TSyntax `term) : CommandElabM Unit :=
  liftTermElabM do
    let fnTy := mkForall `x .default (mkConst ``Real) (mkConst ``Real)
    let fnE ← Elab.Term.elabTerm stxFn (some fnTy)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let fnE ← instantiateMVars fnE
    withLocalDecl `x .default (mkConst ``Real) fun xFVar => do
      let e := (mkApp fnE xFVar).headBeta
      let ctx := [(xFVar.fvarId!, Smooth.Lang.STy.real)]
      let envExpr := mkAppN (mkConst ``Smooth.Lang.DenoteEnv.cons)
        #[mkConst ``Smooth.Lang.STy.real,
          mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Smooth.Lang.STy),
          xFVar, mkConst ``Smooth.Lang.DenoteEnv.nil]
      let (tm, pf) ← Smooth.Tactic.reifyRealExpr ctx envExpr e
      Meta.check tm
      Meta.check pf
      let expectedTy ← mkEq (← mkAppM ``Smooth.Lang.Term.denote #[tm, envExpr]) e
      let actualTy ← inferType pf
      if !(← isDefEq actualTy expectedTy) then
        throwError "test '{label}' failed: proof type{indentExpr actualTy}\nis not defeq to{indentExpr expectedTy}"

private meta def assertReifyProp (label : String) (expectedKind : Smooth.Tactic.GoalKind)
    (stx : TSyntax `term) : CommandElabM Unit :=
  liftTermElabM do
    let P ← Elab.Term.elabTerm stx (some (mkSort Level.zero))
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let P ← instantiateMVars P
    let gr ← Smooth.Tactic.reifyPropGoal P
    if gr.kind != expectedKind then
      throwError "test '{label}' failed: expected kind {repr expectedKind}, got {repr gr.kind}"
    Meta.check gr.term
    Meta.check gr.proof
    let actualTy ← inferType gr.proof
    match gr.kind with
    | .realIcc =>
        let some lo := gr.lo? | throwError "test '{label}': missing lo?"
        let some hi := gr.hi? | throwError "test '{label}': missing hi?"
        let d ← mkAppM ``Smooth.Lang.Term.denote #[gr.term, mkConst ``Smooth.Lang.DenoteEnv.nil]
        let hlo ← mkAppM ``LE.le #[lo, d]
        let hhi ← mkAppM ``LE.le #[d, hi]
        let expectedTy := mkForall `hlo .default hlo (mkForall `hhi .default hhi P)
        if !(← isDefEq actualTy expectedTy) then
          throwError "test '{label}' failed: proof type{indentExpr actualTy}\nis not defeq to{indentExpr expectedTy}"
    | _ =>
        let d ← mkAppM ``Smooth.Lang.Term.denote #[gr.term, mkConst ``Smooth.Lang.DenoteEnv.nil]
        let zeroR := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Real) (mkNatLit 0)
          (← synthInstance (mkApp2 (mkConst ``OfNat [Level.zero]) (mkConst ``Real) (mkNatLit 0)))
        let hpos ← mkAppM ``LT.lt #[zeroR, d]
        let expectedTy := mkForall `hpos .default hpos P
        if !(← isDefEq actualTy expectedTy) then
          throwError "test '{label}' failed: proof type{indentExpr actualTy}\nis not defeq to{indentExpr expectedTy}"

private meta def assertStandardAxioms (thmNames : List Name) : CommandElabM Unit := do
  for nm in thmNames do
    let axs ← liftCoreM (Lean.collectAxioms nm)
    for ax in axs do
      if ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
        throwError "theorem '{nm}' depends on non-standard axiom '{ax}'"

local elab "#test_reify_suite" : command => do
  -- Real expressions
  assertReifyRealClosed "sqrt 2" (← `(Real.sqrt 2))
  assertReifyRealOpen1 "exp x - 1 - x" (← `(fun x : ℝ => Real.exp x - 1 - x))
  assertReifyRealClosed "iteratedDeriv 3"
    (← `(_root_.iteratedDeriv 3 (fun x : ℝ => Real.sin (Real.exp x)) 0))
  assertReifyRealClosed "deriv"
    (← `(_root_.deriv (fun x : ℝ => Real.log (x ^ 2 + 1)) 1))
  assertReifyRealClosed "deriv of under-integral"
    (← `(_root_.deriv (fun y : ℝ => ∫ x in (0 : ℝ)..1, Real.exp (-(y * x) ^ 2)) 1))
  assertReifyRealClosed "integral 0..1"
    (← `(∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2)))
  assertReifyRealClosed "integral a..b"
    (← `(∫ x in (1 : ℝ)..3, Real.sin x))
  assertReifyRealClosed "casts, inv, zpow, let, comp"
    (← `(let y : ℝ := ((4 : ℕ) : ℝ) + ((-3 : ℤ) : ℝ) + ((3 / 4 : ℚ) : ℝ) + (2 : ℝ)⁻¹ + (2 : ℝ) ^ (-2 : ℤ)
         ((Real.sin ∘ Real.exp) 0) + id y))
  assertReifyRealClosed "numerics & pi & ops"
    (← `(max (min (|(-3 / 4 : ℝ) + 0.5 - 1e-3 * Real.pi|) ((2 : ℝ) ^ (3 : ℕ))) ((2 : ℝ) ^ (0.5 : ℝ))))
  assertReifyRealClosed "all special functions"
    (← `(Real.tan (Real.arctan 0.5) + Real.arcsin 0.5 + Real.arccos 0.5 +
         Real.sinh 1 + Real.cosh 1 + Real.tanh 1 +
         Real.arsinh 1 + Real.arcosh 2 + Real.artanh 0.5 + Real.Gamma (2.5 : ℝ)))
  -- Proposition goals
  assertReifyProp "forall01" .forall01
    (← `(∀ x ∈ Set.Icc (0 : ℝ) 1, x < Real.exp x))
  assertReifyProp "forallLe01" .forall01
    (← `(∀ x : ℝ, 0 ≤ x → x ≤ 1 → x < Real.exp x))
  assertReifyProp "forallIab" .forall01
    (← `(∀ x ∈ Set.Icc (1 : ℝ) 2, 0 < Real.log x + 1))
  assertReifyProp "forallNested" .forall01
    (← `(∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, (x * y < 2) ∧ (x + y ∈ Set.Icc (-1 : ℝ) 3)))
  assertReifyProp "exists01" .exists01
    (← `(∃ x ∈ Set.Icc (0 : ℝ) 1, Real.cos x < x))
  assertReifyProp "existsIab" .exists01
    (← `(∃ x ∈ Set.Icc (1 : ℝ) 2, Real.log x > 0))
  assertReifyProp "existsLe01" .exists01
    (← `(∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ Real.cos x < x))
  assertReifyProp "realPos lt" .realPos
    (← `(Real.sqrt 2 < 1.5))
  assertReifyProp "realPos gt" .realPos
    (← `(Real.exp 1 > 2.7))
  assertReifyProp "realIcc mem" .realIcc
    (← `(Real.sqrt 2 ∈ Set.Icc (1414 / 1000 : ℝ) (1415 / 1000)))
  assertReifyProp "realIcc and" .realIcc
    (← `((1.414 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.415))
  assertReifyProp "sboolConj" .sboolConj
    (← `((0 < Real.exp 1) ∧ (Real.sin 1 < 1)))
  assertReifyProp "sboolDisj" .sboolDisj
    (← `((Real.cos 0 < 0) ∨ (0 < Real.exp 0)))
  -- Axiom cleanliness check across all exported helper theorems
  assertStandardAxioms [
    ``Smooth.Tactic.reify_var,
    ``Smooth.Tactic.reify_var_eq,
    ``Smooth.Tactic.reify_lam,
    ``Smooth.Tactic.reify_let,
    ``Smooth.Tactic.reify_ratLit,
    ``Smooth.Tactic.reify_pi,
    ``Smooth.Tactic.reify_unary,
    ``Smooth.Tactic.reify_binary,
    ``Smooth.Tactic.reify_powNat,
    ``Smooth.Tactic.reify_zpow_nat,
    ``Smooth.Tactic.reify_zpow_neg,
    ``Smooth.Tactic.reify_deriv,
    ``Smooth.Tactic.reify_iteratedDeriv,
    ``Smooth.Tactic.reify_integral01,
    ``Smooth.Tactic.reify_integral01_eq,
    ``Smooth.Tactic.reify_integral_Iab,
    ``Smooth.Tactic.reify_lt_of_pos,
    ``Smooth.Tactic.reify_gt_of_pos,
    ``Smooth.Tactic.reify_le_of_pos,
    ``Smooth.Tactic.reify_ge_of_pos,
    ``Smooth.Tactic.reify_sbool_true_of_pos,
    ``Smooth.Tactic.reify_and_of_pos,
    ``Smooth.Tactic.reify_or_of_pos,
    ``Smooth.Tactic.reify_forallIcc01_of_pos,
    ``Smooth.Tactic.reify_forallIcc01_eq_of_pos,
    ``Smooth.Tactic.reify_forallIcc_of_pos,
    ``Smooth.Tactic.reify_forallLe01_of_pos,
    ``Smooth.Tactic.reify_forallLe_of_pos,
    ``Smooth.Tactic.reify_existsIcc01_of_pos,
    ``Smooth.Tactic.reify_existsIcc01_eq_of_pos,
    ``Smooth.Tactic.reify_existsIcc_of_pos,
    ``Smooth.Tactic.reify_existsLe01_of_pos,
    ``Smooth.Tactic.reify_existsLe_of_pos,
    ``Smooth.Tactic.reify_mem_Icc_of_bounds,
    ``Smooth.Tactic.reify_mem_Icc_rat_of_bounds,
    ``Smooth.Tactic.reify_mem_Icc_of_pos
  ]

#test_reify_suite

end Tests

end Smooth.Tactic
