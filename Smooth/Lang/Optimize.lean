module

public import Smooth.Lang.Typed

@[expose] public section

/-!
# Verified Term Optimizer (`Smooth.Lang.Optimize`)

A semantics-preserving rewrite pass on `Term`, proved against the classical `Term.denote`.

The polynomial rules share one verified core. `reify` reads a real term as a univariate
polynomial with rational coefficients, and `reify_sound` states that the term denotes that
polynomial at every environment. Because polynomials are total, smooth, and integrable, the
rewrites below need no side conditions, and junk values never arise: `reify` accepts division
only by a literal, where `x / 0 = x * 0⁻¹ = 0` holds in both `ℚ` and `ℝ`.

Rewrite rules:

* `foldBinary`, `foldNeg`: rational constant folding and additive/multiplicative identities.
* `integralRule`: `∫₀¹ p` becomes its exact rational value.
* `derivRule`: `deriv (fun y => p y) x` becomes an explicit Horner form of `p'` at `x`.
* `bodyRule`, `predRule`: a polynomial body under `max01`, `min01`, `forall01`, or `exists01`
  becomes its Bernstein form, which suits interval evaluation on `[0, 1]`.

The Bernstein generator is untrusted. Its output is accepted only after `reify` shows it equal
to the input polynomial (translation validation), so no Bernstein theory is needed.
-/

namespace Smooth.Lang.Opt

open Smooth
open MeasureTheory

/-! ### Rational coefficient polynomials -/

/-- Polynomials as little-endian rational coefficient lists. -/
abbrev Poly := List ℚ

namespace Poly

/-- Horner evaluation at a real point. -/
noncomputable def eval : Poly → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => (c : ℝ) + x * eval p x

def add : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

def scale (c : ℚ) : Poly → Poly
  | [] => []
  | a :: p => (c * a) :: scale c p

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

def powGo : Nat → Poly → Nat → Poly → Poly
  | 0, _, _, acc => acc
  | fuel + 1, base, n, acc =>
      if n == 0 then acc
      else
        let acc' := if n % 2 == 1 then mul acc base else acc
        let n' := n / 2
        if n' == 0 then acc'
        else powGo fuel (mul base base) n' acc'

def pow (p : Poly) (n : Nat) : Poly :=
  powGo n p n [1]

def comp : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add [a] (mul q (comp p q))

def derivative : Poly → Poly
  | [] => []
  | _ :: p => add p (0 :: derivative p)

def iterDerivative : Nat → Poly → Poly
  | 0, p => p
  | n + 1, p => derivative (iterDerivative n p)

/-- `∫₀¹ xᵏ p(x) dx`. -/
def integ (k : Nat) : Poly → ℚ
  | [] => 0
  | a :: p => a / ((k : ℚ) + 1) + integ (k + 1) p

def isZero : Poly → Bool
  | [] => true
  | a :: p => decide (a = 0) && isZero p

/-- Exact semantic equality test on coefficient lists, ignoring trailing zeros. -/
def eqv (p q : Poly) : Bool := isZero (add p (scale (-1) q))

@[simp] theorem eval_nil (x : ℝ) : eval [] x = 0 := rfl
@[simp] theorem eval_cons (c : ℚ) (p : Poly) (x : ℝ) :
    eval (c :: p) x = (c : ℝ) + x * eval p x := rfl

@[simp] theorem eval_add (p q : Poly) (x : ℝ) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
      cases q with
      | nil => simp [add]
      | cons b q =>
          simp only [add, eval_cons, ih, Rat.cast_add]
          ring

@[simp] theorem eval_scale (c : ℚ) (p : Poly) (x : ℝ) :
    eval (scale c p) x = (c : ℝ) * eval p x := by
  induction p with
  | nil => simp [scale]
  | cons a p ih =>
      simp only [scale, eval_cons, ih, Rat.cast_mul]
      ring

@[simp] theorem eval_mul (p q : Poly) (x : ℝ) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
      simp only [mul, eval_add, eval_scale, eval_cons, ih, Rat.cast_zero]
      ring

private theorem eval_powGo (fuel : Nat) (base : Poly) (n : Nat) (acc : Poly) (x : ℝ)
    (hn : n ≤ fuel) : eval (powGo fuel base n acc) x = eval acc x * eval base x ^ n := by
  induction fuel generalizing base n acc with
  | zero =>
      have h0 : n = 0 := by omega
      subst h0
      simp [powGo]
  | succ fuel ih =>
      unfold powGo
      by_cases h0 : n = 0
      · subst h0; simp
      · have hne : (n == 0) = false := beq_false_of_ne h0
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
        by_cases hq : n / 2 = 0
        · have hn1 : n = 1 := by omega
          subst hn1
          simp [eval_mul]
        · have hqne : (n / 2 == 0) = false := beq_false_of_ne hq
          simp only [hqne, Bool.false_eq_true, ↓reduceIte]
          rw [ih (mul base base) (n / 2) _ (by omega)]
          by_cases hodd : n % 2 = 1
          · simp only [hodd, beq_self_eq_true, ↓reduceIte, eval_mul]
            have hpow : eval base x ^ n = eval base x * (eval base x * eval base x) ^ (n / 2) := by
              conv_lhs => rw [hdiv, hodd, pow_add, pow_one, pow_mul, sq]
              ring
            rw [hpow]; ring
          · have hmod0 : n % 2 = 0 := by omega
            have hmodne : (n % 2 == 1) = false := beq_false_of_ne hodd
            simp only [hmodne, Bool.false_eq_true, ↓reduceIte, eval_mul]
            have hpow : eval base x ^ n = (eval base x * eval base x) ^ (n / 2) := by
              conv_lhs => rw [hdiv, hmod0, add_zero, pow_mul, sq]
            rw [hpow]

@[simp] theorem eval_pow (p : Poly) (n : Nat) (x : ℝ) : eval (pow p n) x = eval p x ^ n := by
  simpa [pow] using eval_powGo n p n [1] x (le_refl n)

@[simp] theorem eval_comp (p q : Poly) (x : ℝ) : eval (comp p q) x = eval p (eval q x) := by
  induction p with
  | nil => simp [comp]
  | cons a p ih => simp [comp, ih]

theorem hasDerivAt_eval (p : Poly) (x : ℝ) : HasDerivAt (eval p) (eval (derivative p) x) x := by
  induction p with
  | nil =>
      have he : eval ([] : Poly) = fun _ => (0 : ℝ) := funext fun _ => rfl
      rw [he]
      simpa [derivative] using hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
      have h : HasDerivAt (fun y => (a : ℝ) + y * eval p y)
          (1 * eval p x + x * eval (derivative p) x) x :=
        ((hasDerivAt_id' x).mul ih).const_add (a : ℝ)
      have he : eval (a :: p) = fun y => (a : ℝ) + y * eval p y := funext fun _ => rfl
      rw [he]
      convert h using 1
      simp [derivative]

theorem deriv_eval (p : Poly) : deriv (eval p) = eval (derivative p) :=
  funext fun x => (hasDerivAt_eval p x).deriv

theorem iteratedDeriv_eval (n : Nat) (p : Poly) :
    iteratedDeriv n (eval p) = eval (iterDerivative n p) := by
  induction n with
  | zero => simp [iterDerivative]
  | succ n ih => rw [iteratedDeriv_succ, ih, deriv_eval]; rfl

theorem continuous_eval (p : Poly) : Continuous (eval p) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_eval p x).continuousAt

theorem integral_pow_mul_eval (k : Nat) (p : Poly) :
    (∫ x in (0 : ℝ)..1, x ^ k * eval p x) = (integ k p : ℝ) := by
  induction p generalizing k with
  | nil => simp [integ]
  | cons a p ih =>
      have hsplit : (fun x : ℝ => x ^ k * eval (a :: p) x) =
          fun x => (a : ℝ) * x ^ k + x ^ (k + 1) * eval p x := by
        funext x
        simp only [eval_cons]
        ring
      have hi₁ : IntervalIntegrable (fun x : ℝ => (a : ℝ) * x ^ k) volume 0 1 :=
        (by fun_prop : Continuous fun x : ℝ => (a : ℝ) * x ^ k).intervalIntegrable _ _
      have hi₂ : IntervalIntegrable (fun x : ℝ => x ^ (k + 1) * eval p x) volume 0 1 :=
        ((continuous_pow (k + 1)).mul (continuous_eval p)).intervalIntegrable _ _
      rw [hsplit, intervalIntegral.integral_add hi₁ hi₂, ih, intervalIntegral.integral_const_mul,
        integral_pow]
      simp [integ]
      ring

theorem integral_eval (p : Poly) : (∫ x in (0 : ℝ)..1, eval p x) = (integ 0 p : ℝ) := by
  simpa using integral_pow_mul_eval 0 p

theorem eval_eq_zero_of_isZero {p : Poly} (h : isZero p = true) (x : ℝ) : eval p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
      simp only [isZero, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [h.1, ih h.2]

theorem eval_eq_of_eqv {p q : Poly} (h : eqv p q = true) (x : ℝ) : eval p x = eval q x := by
  have := eval_eq_zero_of_isZero h x
  simp only [eval_add, eval_scale] at this
  push_cast at this
  linarith

def pascalRowAux (n : Nat) : Nat → Nat → Nat → Poly
  | 0, _, c => [(c : ℚ)]
  | rem + 1, k, c => (c : ℚ) :: pascalRowAux n rem (k + 1) (c * (n - k) / (k + 1))

/-- Binomial row `C(n, 0), ..., C(n, n)` computed in `O(n)` `Nat` arithmetic. -/
def pascal (n : Nat) : Poly := pascalRowAux n n 0 1

/-- Scaled Bernstein coefficients `s` with `p = ∑ sₖ xᵏ (1 - x)ⁿ⁻ᵏ`. Untrusted. -/
def bernsteinAux (n : Nat) : Nat → Poly → Poly
  | _, [] => []
  | i, c :: p => add (scale c (pascal (n - i))) (0 :: bernsteinAux n (i + 1) p)

/-- Remove trailing zero coefficients. Untrusted. -/
def trim : Poly → Poly
  | [] => []
  | a :: p =>
      match trim p with
      | [] => if a = 0 then [] else [a]
      | q => a :: q

end Poly

/-! ### Reification -/

/-- Combine two optional polynomials. -/
def lift2 (f : Poly → Poly → Poly) : Option Poly → Option Poly → Option Poly
  | some p, some q => some (f p q)
  | _, _ => none

theorem lift2_eq_some {f : Poly → Poly → Poly} {a b : Option Poly} {r : Poly}
    (h : lift2 f a b = some r) : ∃ p q, a = some p ∧ b = some q ∧ r = f p q := by
  cases a <;> cases b <;> simp_all [lift2]

/-- The polynomial `X` when `m` is the chosen variable. -/
def varPoly {Γ : List STy} (v : Option (Member .real Γ)) (m : Member .real Γ) : Option Poly :=
  if v = some m then some [0, 1] else none

theorem varPoly_sound {Γ : List STy} {v : Option (Member .real Γ)} {m : Member .real Γ} {p : Poly}
    (h : varPoly v m = some p) : v = some m ∧ p = [0, 1] := by
  unfold varPoly at h
  split at h
  · simp_all
  · simp at h

/-- Read a real term as a polynomial in the variable `v`. With `v = none`, only variable-free
    terms are accepted. -/
def reify : {Γ : List STy} → Option (Member .real Γ) → Term Γ .real → Option Poly
  | _, _, .ratLit q => some [q]
  | _, v, .var m => varPoly v m
  | _, v, .unaryOp .neg a => (reify v a).map (Poly.scale (-1))
  | _, v, .binaryOp .add a b => lift2 Poly.add (reify v a) (reify v b)
  | _, v, .binaryOp .sub a b =>
      lift2 (fun p q => Poly.add p (Poly.scale (-1) q)) (reify v a) (reify v b)
  | _, v, .binaryOp .mul a b => lift2 Poly.mul (reify v a) (reify v b)
  | _, v, .binaryOp .div a (.ratLit q) => (reify v a).map (Poly.scale q⁻¹)
  | _, v, .powNat n a => (reify v a).map (fun p => Poly.pow p n)
  | _, v, .deriv (.lam b) x =>
      lift2 (fun p q => Poly.comp (Poly.derivative p) q) (reify (some .here) b) (reify v x)
  | _, v, .nthDeriv n (.lam b) x =>
      lift2 (fun p q => Poly.comp (Poly.iterDerivative n p) q) (reify (some .here) b) (reify v x)
  | _, _, .integral01 (.lam b) => (reify (some .here) b).map fun p => [Poly.integ 0 p]
  | _, _, _ => none

/-- A successful `reify` is an exact semantic statement, at every environment. -/
theorem reify_sound {Γ : List STy} (v : Option (Member .real Γ)) (t : Term Γ .real) (p : Poly)
    (h : reify v t = some p) (env : DenoteEnv Γ) (x : ℝ)
    (hx : ∀ m, v = some m → env.lookup m = x) : t.denote env = p.eval x := by
  have hlam : ∀ {Γ' : List STy} (b : Term (.real :: Γ') .real) (q : Poly) (e : DenoteEnv Γ'),
      (∀ (p : Poly), reify (some .here) b = some p → ∀ (env : DenoteEnv (.real :: Γ')) (x : ℝ),
        (∀ m, some Member.here = some m → env.lookup m = x) → b.denote env = p.eval x) →
      reify (some .here) b = some q → (fun z => b.denote (.cons z e)) = q.eval := by
    intro Γ' b q e ih hq
    funext z
    refine ih q hq (.cons z e) z ?_
    intro m hm
    simp only [Option.some.injEq] at hm
    subst hm
    rfl
  induction Γ, v, t using reify.induct generalizing p x with
  | case1 Γ q v =>
      simp only [reify, Option.some.injEq] at h
      subst h
      simp [Term.denote]
  | case2 Γ v m =>
      obtain ⟨hv, rfl⟩ := varPoly_sound (by simpa only [reify] using h)
      simp [Term.denote, hx m hv]
  | case3 Γ v a ih =>
      simp only [reify, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      simp [Term.denote, UnaryOp.denote, ih p' hp' env x hx]
  | case4 Γ v a b iha ihb =>
      simp only [reify] at h
      obtain ⟨p₁, p₂, h₁, h₂, rfl⟩ := lift2_eq_some h
      simp [Term.denote, BinaryOp.denote, iha p₁ h₁ env x hx, ihb p₂ h₂ env x hx]
  | case5 Γ v a b iha ihb =>
      simp only [reify] at h
      obtain ⟨p₁, p₂, h₁, h₂, rfl⟩ := lift2_eq_some h
      simp [Term.denote, BinaryOp.denote, iha p₁ h₁ env x hx, ihb p₂ h₂ env x hx]
      ring
  | case6 Γ v a b iha ihb =>
      simp only [reify] at h
      obtain ⟨p₁, p₂, h₁, h₂, rfl⟩ := lift2_eq_some h
      simp [Term.denote, BinaryOp.denote, iha p₁ h₁ env x hx, ihb p₂ h₂ env x hx]
  | case7 Γ q v a ih =>
      simp only [reify, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      simp [Term.denote, BinaryOp.denote, ih p' hp' env x hx, div_eq_mul_inv, mul_comm]
  | case8 Γ n v a ih =>
      simp only [reify, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      simp [Term.denote, ih p' hp' env x hx]
  | case9 Γ v b y ihb ihy =>
      simp only [reify] at h
      obtain ⟨p₁, p₂, h₁, h₂, rfl⟩ := lift2_eq_some h
      have hf := hlam b p₁ env (fun p hp e z hz => ihb p hp e z hz) h₁
      simp only [Term.denote]
      rw [hf, Poly.deriv_eval, ihy p₂ h₂ env x hx, Poly.eval_comp]
  | case10 Γ n v b y ihb ihy =>
      simp only [reify] at h
      obtain ⟨p₁, p₂, h₁, h₂, rfl⟩ := lift2_eq_some h
      have hf := hlam b p₁ env (fun p hp e z hz => ihb p hp e z hz) h₁
      simp only [Term.denote]
      rw [hf, Poly.iteratedDeriv_eval, ihy p₂ h₂ env x hx, Poly.eval_comp]
  | case11 Γ v b ihb =>
      simp only [reify, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      have hf := hlam b p' env (fun p hp e z hz => ihb p hp e z hz) hp'
      simp only [Term.denote]
      rw [hf, Poly.integral_eval]
      simp
  | case12 Γ v t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      rw [reify.eq_12 _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11] at h
      simp at h

/-! ### Rewrite emission -/

/-- Horner form of `p` in the variable `v`. -/
def hornerTerm {Γ : List STy} (v : Member .real Γ) : Poly → Term Γ .real
  | [] => .ratLit 0
  | [c] => .ratLit c
  | c :: p => .binaryOp .add (.ratLit c) (.binaryOp .mul (.var v) (hornerTerm v p))

theorem denote_hornerTerm {Γ : List STy} (v : Member .real Γ) (p : Poly) (env : DenoteEnv Γ) :
    (hornerTerm v p).denote env = p.eval (env.lookup v) := by
  induction p with
  | nil => simp [hornerTerm, Term.denote]
  | cons c p ih =>
      cases p with
      | nil => simp [hornerTerm, Term.denote]
      | cons c' p' => simp [hornerTerm, Term.denote, BinaryOp.denote, ih]

def powVarTerm {Γ : List STy} (e : Term Γ .real) : Nat → Term Γ .real
  | 0 => .ratLit 1
  | 1 => e
  | m => .powNat m e

def bernsteinMonomial {Γ : List STy} (v : Member .real Γ) (n k : Nat) (s : ℚ) :
    Term Γ .real :=
  let x := Term.var v
  let oneSubX : Term Γ .real := .binaryOp .sub (.ratLit 1) x
  let basis : Option (Term Γ .real) :=
    if k == 0 then
      if n == 0 then none else some (powVarTerm oneSubX n)
    else if n - k == 0 then
      some (powVarTerm x k)
    else
      some (.binaryOp .mul (powVarTerm x k) (powVarTerm oneSubX (n - k)))
  match basis with
  | none => .ratLit s
  | some b => if s == 1 then b else .binaryOp .mul (.ratLit s) b

/-- Emit `∑ sₖ xᵏ (1 - x)ⁿ⁻ᵏ`, dropping zero coefficients and trivial exponents. Untrusted. -/
def bernsteinEmit {Γ : List STy} (v : Member .real Γ) (n : Nat) : Nat → Poly → Term Γ .real
  | _, [] => .ratLit 0
  | k, s :: rest =>
      if s == 0 then bernsteinEmit v n (k + 1) rest
      else
        let term := bernsteinMonomial v n k s
        let tail := bernsteinEmit v n (k + 1) rest
        match tail with
        | .ratLit 0 => term
        | _ => .binaryOp .add term tail

/-- Candidate Bernstein form of `p`. Untrusted. -/
def bernsteinTerm {Γ : List STy} (v : Member .real Γ) (p : Poly) : Term Γ .real :=
  let q := Poly.trim p
  let n := q.length - 1
  bernsteinEmit v n 0 (Poly.bernsteinAux n 0 q)

/-- Count variable occurrences in the arithmetic fragment. Any other node, including `deriv`,
    counts as repeated. With at most one occurrence there is no dependency for a rewrite to
    remove, so the original form is kept. -/
def occurrences : {Γ : List STy} → Term Γ .real → Nat
  | _, .ratLit _ => 0
  | _, .var _ => 1
  | _, .unaryOp .neg a => occurrences a
  | _, .binaryOp .add a b => occurrences a + occurrences b
  | _, .binaryOp .sub a b => occurrences a + occurrences b
  | _, .binaryOp .mul a b => occurrences a + occurrences b
  | _, .binaryOp .div a (.ratLit _) => occurrences a
  | _, .powNat _ a => occurrences a
  | _, _ => 2

/-- Translation-validated Bernstein rewrite of a polynomial term with a repeated variable. -/
def rewritePoly {Γ : List STy} (v : Member .real Γ) (t : Term Γ .real) : Option (Term Γ .real) :=
  if occurrences t ≤ 1 then none else
  match reify (some v) t with
  | none => none
  | some p =>
      let c := bernsteinTerm v p
      match reify (some v) c with
      | none => none
      | some p' => if Poly.eqv p' p then some c else none

theorem rewritePoly_sound {Γ : List STy} {v : Member .real Γ} {t c : Term Γ .real}
    (h : rewritePoly v t = some c) (env : DenoteEnv Γ) : c.denote env = t.denote env := by
  unfold rewritePoly at h
  split at h
  · simp at h
  split at h
  · simp at h
  · rename_i p hp
    simp only at h
    split at h
    · simp at h
    · rename_i p' hp'
      split at h
      · rename_i heq
        simp only [Option.some.injEq] at h
        subst h
        have hl : ∀ m, some v = some m → env.lookup m = env.lookup v := by
          intro m hm
          simp only [Option.some.injEq] at hm
          rw [hm]
        rw [reify_sound _ _ _ hp' env _ hl, reify_sound _ _ _ hp env _ hl]
        exact Poly.eval_eq_of_eqv heq _
      · simp at h

/-! ### Local rules -/

/-- Literal view of a real term. -/
def asRat {Γ : List STy} : Term Γ .real → Option ℚ
  | .ratLit q => some q
  | _ => none

theorem asRat_eq_some {Γ : List STy} {t : Term Γ .real} {q : ℚ} (h : asRat t = some q) :
    t = .ratLit q := by
  unfold asRat at h
  split at h
  · simp_all
  · simp at h

/-- Constant folding and identities that hold for every real, including junk values. -/
def foldBinary {Γ : List STy} (op : BinaryOp) (a b : Term Γ .real) : Term Γ .real :=
  match op, asRat a, asRat b with
  | .add, some x, some y => .ratLit (x + y)
  | .sub, some x, some y => .ratLit (x - y)
  | .mul, some x, some y => .ratLit (x * y)
  | .div, some x, some y => .ratLit (x / y)
  | .add, some x, none => if x = 0 then b else .binaryOp .add a b
  | .add, none, some y => if y = 0 then a else .binaryOp .add a b
  | .sub, none, some y => if y = 0 then a else .binaryOp .sub a b
  | .mul, some x, none =>
      if x = 0 then .ratLit 0 else if x = 1 then b else .binaryOp .mul a b
  | .mul, none, some y =>
      if y = 0 then .ratLit 0 else if y = 1 then a else .binaryOp .mul a b
  | _, _, _ => .binaryOp op a b

theorem denote_foldBinary {Γ : List STy} (op : BinaryOp) (a b : Term Γ .real) (env : DenoteEnv Γ) :
    (foldBinary op a b).denote env = (Term.binaryOp op a b).denote env := by
  rcases ha : asRat a with _ | x <;> rcases hb : asRat b with _ | y <;>
    (try have ha' := asRat_eq_some ha) <;> (try have hb' := asRat_eq_some hb) <;>
    cases op <;> simp only [foldBinary, ha, hb] <;> (try split_ifs) <;>
    subst_vars <;> simp_all [Term.denote, BinaryOp.denote]

/-- Fold negation of a literal. -/
def foldNeg {Γ : List STy} (a : Term Γ .real) : Term Γ .real :=
  match asRat a with
  | some x => .ratLit (-x)
  | none => .unaryOp .neg a

theorem denote_foldNeg {Γ : List STy} (a : Term Γ .real) (env : DenoteEnv Γ) :
    (foldNeg a).denote env = (Term.unaryOp .neg a).denote env := by
  unfold foldNeg
  split
  · rename_i x hx
    rw [asRat_eq_some hx]
    simp [Term.denote, UnaryOp.denote]
  · rfl

/-- Replace a polynomial function body by its Bernstein form. -/
def bodyRule {Γ : List STy} : Term Γ (.fn .real .real) → Term Γ (.fn .real .real) →
    Term Γ (.fn .real .real)
  | .lam b, fopt =>
      match rewritePoly .here b with
      | some c => .lam c
      | none => fopt
  | _, fopt => fopt

theorem denote_bodyRule {Γ : List STy} (f fopt : Term Γ (.fn .real .real)) (env : DenoteEnv Γ)
    (h : fopt.denote env = f.denote env) : (bodyRule f fopt).denote env = f.denote env := by
  unfold bodyRule
  split
  · split
    · rename_i hc
      funext x
      exact rewritePoly_sound hc (.cons x env)
    · exact h
  · exact h

/-- Bernstein form of a polynomial comparison, compared with zero. The smooth boolean value is
    preserved exactly, since `gtReal c 0` denotes `c - 0`. -/
def predBody {Γ : List STy} : Term Γ .sbool → Member .real Γ → Option (Term Γ .sbool)
  | .gtReal a b, v => (rewritePoly v (.binaryOp .sub a b)).map fun c => .gtReal c (.ratLit 0)
  | .ltReal a b, v => (rewritePoly v (.binaryOp .sub b a)).map fun c => .gtReal c (.ratLit 0)
  | _, _ => none

theorem predBody_sound {Γ : List STy} {b c : Term Γ .sbool} {v : Member .real Γ}
    (h : predBody b v = some c) (env : DenoteEnv Γ) : c.denote env = b.denote env := by
  cases b <;> simp only [predBody, Option.map_eq_some_iff, reduceCtorEq] at h
  all_goals
    obtain ⟨c', hc', rfl⟩ := h
    have := rewritePoly_sound hc' env
    simpa [Term.denote, BinaryOp.denote] using this

/-- Replace a polynomial comparison body under a quantifier. -/
def predRule {Γ : List STy} : Term Γ (.fn .real .sbool) → Term Γ (.fn .real .sbool) →
    Term Γ (.fn .real .sbool)
  | .lam b, fopt =>
      match predBody b .here with
      | some c => .lam c
      | none => fopt
  | _, fopt => fopt

theorem denote_predRule {Γ : List STy} (f fopt : Term Γ (.fn .real .sbool)) (env : DenoteEnv Γ)
    (h : fopt.denote env = f.denote env) : (predRule f fopt).denote env = f.denote env := by
  unfold predRule
  split
  · split
    · rename_i hc
      funext x
      exact predBody_sound hc (.cons x env)
    · exact h
  · exact h

/-- Exact integration of a polynomial integrand. -/
def integralRule {Γ : List STy} : Term Γ (.fn .real .real) → Term Γ (.fn .real .real) →
    Term Γ .real
  | .lam b, fopt =>
      match reify (some .here) b with
      | some p => .ratLit (Poly.integ 0 p)
      | none => .integral01 fopt
  | _, fopt => .integral01 fopt

theorem denote_integralRule {Γ : List STy} (f fopt : Term Γ (.fn .real .real)) (env : DenoteEnv Γ)
    (h : fopt.denote env = f.denote env) :
    (integralRule f fopt).denote env = (Term.integral01 f).denote env := by
  unfold integralRule
  split
  · split
    · rename_i b _ p hp
      have hf : (fun z => b.denote (.cons z env)) = p.eval := by
        funext z
        exact reify_sound _ _ _ hp (.cons z env) z (by
          intro m hm
          simp only [Option.some.injEq] at hm
          subst hm
          rfl)
      simp only [Term.denote]
      rw [hf, Poly.integral_eval]
    · simp only [Term.denote, h]
  · simp only [Term.denote, h]

/-- Replace the derivative of a polynomial by an explicit Horner form of `p'`. -/
def derivRule {Γ : List STy} : Term Γ (.fn .real .real) → Term Γ (.fn .real .real) →
    Term Γ .real → Term Γ .real
  | .lam b, fopt, xopt =>
      match reify (some .here) b with
      | some p => .letE xopt (hornerTerm .here (Poly.derivative p))
      | none => .deriv fopt xopt
  | _, fopt, xopt => .deriv fopt xopt

theorem denote_derivRule {Γ : List STy} (f fopt : Term Γ (.fn .real .real)) (x xopt : Term Γ .real)
    (env : DenoteEnv Γ) (hf : fopt.denote env = f.denote env)
    (hx : xopt.denote env = x.denote env) :
    (derivRule f fopt xopt).denote env = (Term.deriv f x).denote env := by
  unfold derivRule
  split
  · split
    · rename_i b _ p hp
      have he : (fun z => b.denote (.cons z env)) = p.eval := by
        funext z
        exact reify_sound _ _ _ hp (.cons z env) z (by
          intro m hm
          simp only [Option.some.injEq] at hm
          subst hm
          rfl)
      simp only [Term.denote]
      rw [he, Poly.deriv_eval, denote_hornerTerm, hx]
      rfl
    · simp only [Term.denote, hf, hx]
  · simp only [Term.denote, hf, hx]

/-! ### The optimizer -/

/-- Bottom-up optimizer. Binder rules inspect the original function first, so a polynomial
    containing `deriv` or `integral01` is normalized as a whole. -/
def optimize : {Γ : List STy} → {τ : STy} → Term Γ τ → Term Γ τ
  | _, _, .var m => .var m
  | _, _, .lam body => .lam (optimize body)
  | _, _, .app f a => .app (optimize f) (optimize a)
  | _, _, .letE e body => .letE (optimize e) (optimize body)
  | _, _, .unitLit => .unitLit
  | _, _, .pair a b => .pair (optimize a) (optimize b)
  | _, _, .fst p => .fst (optimize p)
  | _, _, .snd p => .snd (optimize p)
  | _, _, .ratLit q => .ratLit q
  | _, _, .pi => .pi
  | _, _, .intLit n => .intLit n
  | _, _, .intToReal e => .intToReal (optimize e)
  | _, _, .intAdd a b => .intAdd (optimize a) (optimize b)
  | _, _, .intSub a b => .intSub (optimize a) (optimize b)
  | _, _, .intMul a b => .intMul (optimize a) (optimize b)
  | _, _, .intLe a b => .intLe (optimize a) (optimize b)
  | _, _, .intEq a b => .intEq (optimize a) (optimize b)
  | _, _, .boolLit b => .boolLit b
  | _, _, .ifBool c t e => .ifBool (optimize c) (optimize t) (optimize e)
  | _, _, .natRec n z step => .natRec n (optimize z) (optimize step)
  | _, _, .unaryOp op e =>
      match op with
      | .neg => foldNeg (optimize e)
      | op => .unaryOp op (optimize e)
  | _, _, .binaryOp op a b => foldBinary op (optimize a) (optimize b)
  | _, _, .powNat n e => .powNat n (optimize e)
  | _, _, .sboolLit b => .sboolLit b
  | _, _, .ltReal a b => .ltReal (optimize a) (optimize b)
  | _, _, .gtReal a b => .gtReal (optimize a) (optimize b)
  | _, _, .sNot x => .sNot (optimize x)
  | _, _, .sAnd a b => .sAnd (optimize a) (optimize b)
  | _, _, .sOr a b => .sOr (optimize a) (optimize b)
  | _, _, .deriv f x => derivRule f (optimize f) (optimize x)
  | _, _, .nthDeriv n f x => .nthDeriv n (optimize f) (optimize x)
  | _, _, .integral01 f => integralRule f (optimize f)
  | _, _, .max01 f => .max01 (bodyRule f (optimize f))
  | _, _, .min01 f => .min01 (bodyRule f (optimize f))
  | _, _, .argmax01 f => .argmax01 (optimize f)
  | _, _, .argmin01 f => .argmin01 (optimize f)
  | _, _, .forall01 p => .forall01 (predRule p (optimize p))
  | _, _, .exists01 p => .exists01 (predRule p (optimize p))
  | _, _, .cutRoot f => .cutRoot (optimize f)
  | _, _, .firstRoot f => .firstRoot (optimize f)
  | _, _, .gaussianIntegral f => .gaussianIntegral (optimize f)
  | _, _, .gammaExpectation α f => .gammaExpectation (optimize α) (optimize f)
  | _, _, .poissonExpectation r f => .poissonExpectation (optimize r) (optimize f)

/-- **Semantic preservation.** The optimizer preserves `Term.denote` at every type and
    environment, with no side conditions. -/
theorem optimize_denote {Γ : List STy} {τ : STy} (t : Term Γ τ) (env : DenoteEnv Γ) :
    (optimize t).denote env = t.denote env := by
  induction t with
  | var m => rfl
  | lam _ ih => funext x; exact ih (.cons x env)
  | app _ _ ihf iha => simp only [optimize, Term.denote, ihf, iha]
  | letE _ _ ihe ihb =>
      simp only [optimize, Term.denote]
      rw [ihe env]
      exact ihb _
  | unitLit => rfl
  | pair _ _ iha ihb => simp only [optimize, Term.denote, iha, ihb]
  | fst _ ih => simp only [optimize, Term.denote, ih]
  | snd _ ih => simp only [optimize, Term.denote, ih]
  | ratLit => rfl
  | pi => rfl
  | intLit => rfl
  | intToReal _ ih => simp only [optimize, Term.denote, ih]
  | intAdd _ _ iha ihb => simp only [optimize, Term.denote, iha, ihb]
  | intSub _ _ iha ihb => simp only [optimize, Term.denote, iha, ihb]
  | intMul _ _ iha ihb => simp only [optimize, Term.denote, iha, ihb]
  | intLe _ _ iha ihb => simp only [optimize, Term.denote, iha, ihb]
  | intEq _ _ iha ihb => simp only [optimize, Term.denote, iha, ihb]
  | boolLit => rfl
  | ifBool _ _ _ ihc iht ihe => simp only [optimize, Term.denote, ihc, iht, ihe]
  | natRec _ _ _ ihz ihs => simp only [optimize, Term.denote, ihz, ihs]
  | unaryOp op e ih =>
      cases op <;> simp only [optimize, denote_foldNeg, Term.denote, ih]
  | binaryOp op a b iha ihb =>
      simp only [optimize, denote_foldBinary, Term.denote, iha, ihb]
  | powNat _ _ ih => simp only [optimize, Term.denote, ih]
  | sboolLit => rfl
  | ltReal _ _ iha ihb => simp only [optimize, Term.denote, iha, ihb]
  | gtReal _ _ iha ihb => simp only [optimize, Term.denote, iha, ihb]
  | sNot _ ih => simp only [optimize, Term.denote, ih]
  | sAnd _ _ iha ihb => simp only [optimize, Term.denote, iha, ihb]
  | sOr _ _ iha ihb => simp only [optimize, Term.denote, iha, ihb]
  | deriv f x ihf ihx =>
      simp only [optimize]
      exact denote_derivRule f _ x _ env (ihf env) (ihx env)
  | nthDeriv _ _ _ ihf ihx => simp only [optimize, Term.denote, ihf, ihx]
  | integral01 f ih =>
      simp only [optimize]
      exact denote_integralRule f _ env (ih env)
  | max01 f ih =>
      simp only [optimize, Term.denote]
      rw [denote_bodyRule f _ env (ih env)]
  | min01 f ih =>
      simp only [optimize, Term.denote]
      rw [denote_bodyRule f _ env (ih env)]
  | argmax01 _ ih => simp only [optimize, Term.denote, ih]
  | argmin01 _ ih => simp only [optimize, Term.denote, ih]
  | forall01 p ih =>
      simp only [optimize, Term.denote]
      rw [denote_predRule p _ env (ih env)]
  | exists01 p ih =>
      simp only [optimize, Term.denote]
      rw [denote_predRule p _ env (ih env)]
  | cutRoot _ ih => simp only [optimize, Term.denote, ih]
  | firstRoot _ ih => simp only [optimize, Term.denote, ih]
  | gaussianIntegral _ ih => simp only [optimize, Term.denote, ih]
  | gammaExpectation _ _ iha ihf => simp only [optimize, Term.denote, iha, ihf]
  | poissonExpectation _ _ ihl ihf => simp only [optimize, Term.denote, ihl, ihf]

/-! ### Transfer -/

/-- A bound check on `optimize t` proves the bound on the original `t`. -/
theorem mem_Icc_of_check_optimize {cfg : EvalConfig} {t : Term [] .real} {lo hi : ℚ}
    (hreg : TermRegular cfg [] (optimize t) (fun _ => .nil))
    (hchk : checkClosedBound cfg (optimize t) lo hi = true) :
    t.denote .nil ∈ Set.Icc (lo : ℝ) (hi : ℝ) := by
  rw [← optimize_denote t .nil]
  exact mem_Icc_of_checkClosedBound hreg hchk

/-- Decidable regularity certificate: `max01`/`min01` of a pure body that reifies to a
    polynomial, hence is continuous. -/
def polyRegular : Term [] .real → Bool
  | .max01 (.lam b) => IsPureTerm b && (reify (some .here) b).isSome
  | .min01 (.lam b) => IsPureTerm b && (reify (some .here) b).isSome
  | _ => false

theorem continuousOn_of_reify {b : Term [.real] .real} {p : Poly}
    (hp : reify (some .here) b = some p) :
    ContinuousOn ((Term.lam b).denote .nil) (Set.Icc (0 : ℝ) 1) := by
  have hf : (Term.lam b).denote .nil = p.eval := by
    funext z
    exact reify_sound _ _ _ hp (.cons z .nil) z (by
      intro m hm
      simp only [Option.some.injEq] at hm
      subst hm
      rfl)
  rw [hf]
  exact (Poly.continuous_eval p).continuousOn

theorem termRegular_of_polyRegular {cfg : EvalConfig} {t : Term [] .real}
    (h : polyRegular t = true) : TermRegular cfg [] t (fun _ => .nil) := by
  unfold polyRegular at h
  split at h
  · rename_i b
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨hpure, p, hp⟩ := h
    exact termRegular_max01_closed (f := .lam b) hpure (continuousOn_of_reify hp)
  · rename_i b
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨hpure, p, hp⟩ := h
    exact termRegular_min01_closed (f := .lam b) hpure (continuousOn_of_reify hp)
  · simp at h

/-- One-shot check: the optimized term is certifiably regular and passes the bound. -/
def checkOptimizedBound (cfg : EvalConfig) (t : Term [] .real) (lo hi : ℚ) : Bool :=
  let t' := optimize t
  (IsPureTerm t' || Typed.checkReg t' || polyRegular t') &&
    checkClosedBound cfg t' lo hi

/-- **Transfer theorem.** A passing `checkOptimizedBound` proves the bound on the original
    term, with no remaining hypotheses. -/
theorem mem_Icc_of_checkOptimizedBound {cfg : EvalConfig} {t : Term [] .real} {lo hi : ℚ}
    (h : checkOptimizedBound cfg t lo hi = true) :
    t.denote .nil ∈ Set.Icc (lo : ℝ) (hi : ℝ) := by
  simp only [checkOptimizedBound, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hreg, hchk⟩ := h
  refine mem_Icc_of_check_optimize ?_ hchk
  rcases hreg with (hpure | htyped) | hpoly
  · exact termRegular_of_isPureTerm _ hpure _
  · exact Typed.termRegular_of_checkReg _ htyped
  · exact termRegular_of_polyRegular hpoly

/-- Accept a bound if either the original or the optimized term proves it. Rewriting can widen
    an enclosure, so this check never loses a proof that the original term could give. -/
def checkBestBound (cfg : EvalConfig) (t : Term [] .real) (lo hi : ℚ) : Bool :=
  (Typed.checkReg t && checkClosedBound cfg t lo hi) ||
    let t' := optimize t
    Typed.checkReg t' && checkClosedBound cfg t' lo hi

theorem mem_Icc_of_checkBestBound {cfg : EvalConfig} {t : Term [] .real} {lo hi : ℚ}
    (h : checkBestBound cfg t lo hi = true) :
    t.denote .nil ∈ Set.Icc (lo : ℝ) (hi : ℝ) := by
  simp only [checkBestBound, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hreg, hchk⟩ | ⟨hreg, hchk⟩
  · exact Typed.mem_Icc_of_check_typed (Typed.checkReg_sound t hreg) hchk
  · exact mem_Icc_of_check_optimize (Typed.termRegular_of_checkReg _ hreg) hchk

end Smooth.Lang.Opt
