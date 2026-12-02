module

public import Smooth.Lang.Syntax
public import Smooth.Lang.Denote
public import Smooth.Lang.Elab

@[expose] public section

/-!
# Reification Soundness Combinators (`Smooth.Tactic.Reify.Lemmas`)

Rational cast helpers, equality-preserving `DenoteEnv` combinators, and Prop-level
soundness combinators used by the `MetaM` reifier.
-/

namespace Smooth.Tactic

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

theorem reify_rat_nonneg {q : ℚ} {a : ℝ}
    (hq : 0 ≤ q) (ha : (q : ℝ) = a) : 0 ≤ a := by
  rw [← ha]
  exact_mod_cast hq

theorem reify_zero_le_of_nonneg {z b : ℝ}
    (hz : ((0 : ℚ) : ℝ) = z) (hb : 0 ≤ b) : z ≤ b := by
  rw [← hz, Rat.cast_zero]
  exact hb

theorem reify_neg_le_zero_of_nonneg {a z : ℝ}
    (ha : 0 ≤ a) (hz : ((0 : ℚ) : ℝ) = z) : -a ≤ z := by
  rw [← hz, Rat.cast_zero]
  exact neg_nonpos.mpr ha

theorem reify_neg_le_of_nonneg {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : -a ≤ b :=
  (neg_nonpos.mpr ha).trans hb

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

theorem reify_app {Γ : List STy} {α β : STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn α β)) (ta : Term Γ α) (f : α.denote → β.denote) (a : α.denote)
    (hf : tf.denote env = f) (ha : ta.denote env = a) :
    (Term.app tf ta).denote env = f a := by
  simp only [Term.denote, hf, ha]

theorem reify_denote_closed (t : Term [] .real) (e : ℝ) (h : t.denote .nil = e) :
    t.denote .nil = e :=
  h

theorem reify_denote_wkClosed {Γ : List STy} (env : DenoteEnv Γ)
    (t : Term [] .real) (e : ℝ) (h : t.denote .nil = e) :
    (t.wkClosed).denote env = e :=
  (denote_wkClosed t env).trans h

theorem reify_denote_fn_closed (t : Term [] (.fn .real .real)) (f : ℝ → ℝ)
    (h : t.denote .nil = f) :
    t.denote .nil = f :=
  h

theorem reify_denote_fn_wkClosed {Γ : List STy} (env : DenoteEnv Γ)
    (t : Term [] (.fn .real .real)) (f : ℝ → ℝ) (h : t.denote .nil = f) :
    (t.wkClosed).denote env = f :=
  (denote_wkClosed t env).trans h

theorem image_affine_Icc01 {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (fun t => f (a + (b - a) * t)) '' Set.Icc (0 : ℝ) 1 = f '' Set.Icc a b := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
    refine ⟨a + (b - a) * t, ⟨?_, ?_⟩, rfl⟩
    · linarith [mul_nonneg hsub ht.1]
    · linarith [mul_le_of_le_one_right hsub ht.2]
  · rintro ⟨x, hx, rfl⟩
    by_cases heq : a = b
    · subst heq
      have hxa : x = a := le_antisymm hx.2 hx.1
      subst hxa
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hsub : 0 < b - a := sub_pos.mpr hlt
      refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hx.1) hsub.le,
        (div_le_one hsub).mpr (sub_le_sub_right hx.2 a)⟩, ?_⟩
      dsimp only
      congr 1
      rw [mul_div_cancel₀ _ hsub.ne']
      ring

theorem reify_max01 {Γ : List STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ)
    (hf : tf.denote env = f) :
    (Term.max01 tf).denote env = sSup (f '' Set.Icc (0 : ℝ) 1) := by
  simp only [Term.denote, hf]

theorem reify_max01_eq {Γ : List STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ) (a b : ℝ)
    (hf : tf.denote env = f) (ha : ((0 : ℚ) : ℝ) = a) (hb : ((1 : ℚ) : ℝ) = b) :
    (Term.max01 tf).denote env = sSup (f '' Set.Icc a b) := by
  rw [Rat.cast_zero] at ha
  rw [Rat.cast_one] at hb
  subst ha; subst hb
  simp only [Term.denote, hf]

theorem reify_max_Iab {Γ : List STy} (env : DenoteEnv Γ)
    (ta tb : Term Γ .real) (tf : Term Γ (.fn .real .real))
    (a b : ℝ) (f : ℝ → ℝ)
    (hab : a ≤ b) (ha : ta.denote env = a) (hb : tb.denote env = b) (hf : tf.denote env = f) :
    (Term.max01 (.lam
      (Term.app (tf.wk (.step .id))
        (Term.binaryOp .add (ta.wk (.step .id))
          (Term.binaryOp .mul (Term.binaryOp .sub (tb.wk (.step .id)) (ta.wk (.step .id)))
            (.var .here)))))).denote env =
      sSup (f '' Set.Icc a b) := by
  simp only [Term.denote, BinaryOp.denote, denote_wk, DenoteEnv.wk, DenoteEnv.lookup,
    ha, hb, hf]
  rw [image_affine_Icc01 hab f]

theorem reify_min01 {Γ : List STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ)
    (hf : tf.denote env = f) :
    (Term.min01 tf).denote env = sInf (f '' Set.Icc (0 : ℝ) 1) := by
  simp only [Term.denote, hf]

theorem reify_min01_eq {Γ : List STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ) (a b : ℝ)
    (hf : tf.denote env = f) (ha : ((0 : ℚ) : ℝ) = a) (hb : ((1 : ℚ) : ℝ) = b) :
    (Term.min01 tf).denote env = sInf (f '' Set.Icc a b) := by
  rw [Rat.cast_zero] at ha
  rw [Rat.cast_one] at hb
  subst ha; subst hb
  simp only [Term.denote, hf]

theorem reify_min_Iab {Γ : List STy} (env : DenoteEnv Γ)
    (ta tb : Term Γ .real) (tf : Term Γ (.fn .real .real))
    (a b : ℝ) (f : ℝ → ℝ)
    (hab : a ≤ b) (ha : ta.denote env = a) (hb : tb.denote env = b) (hf : tf.denote env = f) :
    (Term.min01 (.lam
      (Term.app (tf.wk (.step .id))
        (Term.binaryOp .add (ta.wk (.step .id))
          (Term.binaryOp .mul (Term.binaryOp .sub (tb.wk (.step .id)) (ta.wk (.step .id)))
            (.var .here)))))).denote env =
      sInf (f '' Set.Icc a b) := by
  simp only [Term.denote, BinaryOp.denote, denote_wk, DenoteEnv.wk, DenoteEnv.lookup,
    ha, hb, hf]
  rw [image_affine_Icc01 hab f]

theorem reify_firstRoot {Γ : List STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ)
    (hf : tf.denote env = f) :
    (Term.firstRoot tf).denote env = sInf { x ∈ Set.Icc (0 : ℝ) 1 | f x ≤ 0 } := by
  simp only [Term.denote, hf]

theorem reify_firstRoot_eq {Γ : List STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ) (a b z : ℝ)
    (hf : tf.denote env = f) (ha : ((0 : ℚ) : ℝ) = a) (hb : ((1 : ℚ) : ℝ) = b)
    (hz : ((0 : ℚ) : ℝ) = z) :
    (Term.firstRoot tf).denote env = sInf { x ∈ Set.Icc a b | f x ≤ z } := by
  rw [Rat.cast_zero] at ha hz
  rw [Rat.cast_one] at hb
  subst ha; subst hb; subst hz
  simp only [Term.denote, hf]

theorem reify_firstRoot_le_eq {Γ : List STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ) (a b z : ℝ)
    (hf : tf.denote env = f) (ha : ((0 : ℚ) : ℝ) = a) (hb : ((1 : ℚ) : ℝ) = b)
    (hz : ((0 : ℚ) : ℝ) = z) :
    (Term.firstRoot tf).denote env = sInf { x : ℝ | a ≤ x ∧ x ≤ b ∧ f x ≤ z } := by
  rw [Rat.cast_zero] at ha hz
  rw [Rat.cast_one] at hb
  subst ha; subst hb; subst hz
  simp only [Term.denote, hf]
  congr 1
  ext x
  simp [Set.mem_Icc, and_assoc]

theorem reify_gaussianIntegral {Γ : List STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ)
    (hf : tf.denote env = f) :
    (Term.gaussianIntegral tf).denote env =
      ∫ x, f x ∂(ProbabilityTheory.gaussianReal 0 1) := by
  simp only [Term.denote, hf]

theorem reify_gaussianIntegral_eq {Γ : List STy} (env : DenoteEnv Γ)
    (tf : Term Γ (.fn .real .real)) (f : ℝ → ℝ) (mu : ℝ)
    (hmu : ((0 : ℚ) : ℝ) = mu) (hf : tf.denote env = f) :
    (Term.gaussianIntegral tf).denote env =
      ∫ x, f x ∂(ProbabilityTheory.gaussianReal mu 1) := by
  rw [Rat.cast_zero] at hmu
  subst hmu
  simp only [Term.denote, hf]

theorem reify_poissonExpectation {Γ : List STy} (env : DenoteEnv Γ)
    (tlam : Term Γ .real) (tf : Term Γ (.fn .real .real))
    (lam : ℝ) (f : ℝ → ℝ)
    (hlam : tlam.denote env = lam) (hf : tf.denote env = f) :
    (Term.poissonExpectation tlam tf).denote env =
      ∑' k : ℕ, Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) * f (k : ℝ) := by
  simp only [Term.denote, hlam, hf]

theorem reify_poissonExpectation_mul_div {Γ : List STy} (env : DenoteEnv Γ)
    (tlam : Term Γ .real) (tf : Term Γ (.fn .real .real))
    (lam : ℝ) (f : ℝ → ℝ)
    (hlam : tlam.denote env = lam) (hf : tf.denote env = f) :
    (Term.poissonExpectation tlam tf).denote env =
      ∑' k : ℕ, Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) * f (k : ℝ) := by
  simp only [Term.denote, hlam, hf, mul_div_assoc]

theorem rat_neg_eq {qNeg qLam : ℚ} {negLam lam : ℝ}
    (hq : -qLam = qNeg) (hNeg : (qNeg : ℝ) = negLam) (hLam : (qLam : ℝ) = lam) :
    -lam = negLam := by
  rw [← hNeg, ← hLam, ← hq, Rat.cast_neg]

theorem reify_poissonExpectation_neg_eq {Γ : List STy} (env : DenoteEnv Γ)
    (tlam : Term Γ .real) (tf : Term Γ (.fn .real .real))
    (negLam lam : ℝ) (f : ℝ → ℝ)
    (hneg : -lam = negLam) (hlam : tlam.denote env = lam) (hf : tf.denote env = f) :
    (Term.poissonExpectation tlam tf).denote env =
      ∑' k : ℕ, Real.exp negLam * lam ^ k / (k.factorial : ℝ) * f (k : ℝ) := by
  subst hneg
  simp only [Term.denote, hlam, hf]

theorem reify_poissonExpectation_mul_div_neg_eq {Γ : List STy} (env : DenoteEnv Γ)
    (tlam : Term Γ .real) (tf : Term Γ (.fn .real .real))
    (negLam lam : ℝ) (f : ℝ → ℝ)
    (hneg : -lam = negLam) (hlam : tlam.denote env = lam) (hf : tf.denote env = f) :
    (Term.poissonExpectation tlam tf).denote env =
      ∑' k : ℕ, Real.exp negLam * (lam ^ k / (k.factorial : ℝ)) * f (k : ℝ) := by
  subst hneg
  simp only [Term.denote, hlam, hf, mul_div_assoc]

theorem reify_gammaExpectation {Γ : List STy} (env : DenoteEnv Γ)
    (tα : Term Γ .real) (tf : Term Γ (.fn .real .real))
    (α : ℝ) (f : ℝ → ℝ)
    (hα : tα.denote env = α) (hf : tf.denote env = f) :
    (Term.gammaExpectation tα tf).denote env =
      (Real.Gamma α)⁻¹ *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-x) * f x := by
  simp only [Term.denote, hα, hf]

theorem reify_gammaExpectation_eq {Γ : List STy} (env : DenoteEnv Γ)
    (tα : Term Γ .real) (tf : Term Γ (.fn .real .real))
    (α z o : ℝ) (f : ℝ → ℝ)
    (hz : ((0 : ℚ) : ℝ) = z) (ho : ((1 : ℚ) : ℝ) = o)
    (hα : tα.denote env = α) (hf : tf.denote env = f) :
    (Term.gammaExpectation tα tf).denote env =
      (Real.Gamma α)⁻¹ *
        ∫ x in Set.Ioi z, x ^ (α - o) * Real.exp (-x) * f x := by
  rw [Rat.cast_zero] at hz
  rw [Rat.cast_one] at ho
  subst hz; subst ho
  simp only [Term.denote, hα, hf]

theorem rat_sub_one_eq {qα qExp : ℚ} {α exp1 : ℝ}
    (hq : qα - 1 = qExp) (hα : (qα : ℝ) = α) (hExp : (qExp : ℝ) = exp1) :
    α - 1 = exp1 := by
  rw [← hα, ← hExp, ← hq, Rat.cast_sub, Rat.cast_one]

theorem reify_gammaExpectation_exp_eq {Γ : List STy} (env : DenoteEnv Γ)
    (tα : Term Γ .real) (tf : Term Γ (.fn .real .real))
    (α z exp1 : ℝ) (f : ℝ → ℝ)
    (hz : ((0 : ℚ) : ℝ) = z) (hexp : α - 1 = exp1)
    (hα : tα.denote env = α) (hf : tf.denote env = f) :
    (Term.gammaExpectation tα tf).denote env =
      (Real.Gamma α)⁻¹ *
        ∫ x in Set.Ioi z, x ^ exp1 * Real.exp (-x) * f x := by
  rw [Rat.cast_zero] at hz
  subst hz; subst hexp
  simp only [Term.denote, hα, hf]

theorem reify_gammaExpectation_congr {Γ : List STy} (env : DenoteEnv Γ)
    (tα : Term Γ .real) (tf : Term Γ (.fn .real .real))
    (α z : ℝ) (f g : ℝ → ℝ)
    (hz : ((0 : ℚ) : ℝ) = z)
    (hα : tα.denote env = α) (hf : tf.denote env = f)
    (hg : ∀ x : ℝ, x ^ (α - 1) * Real.exp (-x) * f x = g x) :
    (Term.gammaExpectation tα tf).denote env =
      (Real.Gamma α)⁻¹ * ∫ x in Set.Ioi z, g x := by
  rw [Rat.cast_zero] at hz
  subst hz
  simp only [Term.denote, hα, hf]
  congr 2
  exact funext hg

theorem reify_gammaExpectation_oneDiv_congr {Γ : List STy} (env : DenoteEnv Γ)
    (tα : Term Γ .real) (tf : Term Γ (.fn .real .real))
    (α z u : ℝ) (f g : ℝ → ℝ)
    (hz : ((0 : ℚ) : ℝ) = z) (hu : ((1 : ℚ) : ℝ) = u)
    (hα : tα.denote env = α) (hf : tf.denote env = f)
    (hg : ∀ x : ℝ, x ^ (α - 1) * Real.exp (-x) * f x = g x) :
    (Term.gammaExpectation tα tf).denote env =
      (u / Real.Gamma α) * ∫ x in Set.Ioi z, g x := by
  rw [Rat.cast_zero] at hz
  rw [Rat.cast_one] at hu
  subst hz; subst hu
  simp only [Term.denote, hα, hf, one_div]
  congr 2
  exact funext hg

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

theorem reify_denote_sbool_pos {Γ : List STy} (env : DenoteEnv Γ)
    (t : Term [] .sbool) (z : ℝ) (hz : ((0 : ℚ) : ℝ) = z)
    (hpos : 0 < (t.wkClosed).denote env) :
    z < t.denote .nil := by
  rw [← hz, Rat.cast_zero, ← denote_wkClosed t env]
  exact hpos

theorem reify_uniqueRoot_fn_eq (tf : Term [] (.fn .real .real)) (f : ℝ → ℝ)
    (hf : tf.denote .nil = f) :
    ∀ r : ℝ, f r = tf.denote .nil r := fun r =>
  congrArg (fun g : ℝ → ℝ => g r) hf.symm

theorem reify_uniqueRoot_of_eq {lo hi : ℝ} {lhs rhs : ℝ → ℝ}
    (tf : Term [] (.fn .real .real))
    (heq : ∀ r : ℝ, lhs r - rhs r = tf.denote .nil r)
    (huniq : ∃! r, r ∈ Set.Icc lo hi ∧ tf.denote .nil r = 0) :
    ∃! r ∈ Set.Icc lo hi, lhs r = rhs r := by
  rcases huniq with ⟨r, ⟨hr_mem, hr0⟩, hr_uniq⟩
  refine ⟨r, ⟨hr_mem, sub_eq_zero.mp (by simpa [heq r] using hr0)⟩, ?_⟩
  intro y ⟨hy_mem, hy_eq⟩
  exact hr_uniq y ⟨hy_mem, by rw [← heq y, hy_eq, sub_self]⟩

theorem reify_uniqueRoot_le_of_eq {lo hi : ℝ} {lhs rhs : ℝ → ℝ}
    (tf : Term [] (.fn .real .real))
    (heq : ∀ r : ℝ, lhs r - rhs r = tf.denote .nil r)
    (huniq : ∃! r, r ∈ Set.Icc lo hi ∧ tf.denote .nil r = 0) :
    ∃! r : ℝ, lo ≤ r ∧ r ≤ hi ∧ lhs r = rhs r := by
  rcases huniq with ⟨r, ⟨hr_mem, hr0⟩, hr_uniq⟩
  refine ⟨r, ⟨hr_mem.1, hr_mem.2, sub_eq_zero.mp (by simpa [heq r] using hr0)⟩, ?_⟩
  intro y ⟨hy1, hy2, hy_eq⟩
  exact hr_uniq y ⟨⟨hy1, hy2⟩, by rw [← heq y, hy_eq, sub_self]⟩


end Smooth.Tactic
