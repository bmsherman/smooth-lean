module

public import Smooth.Multi.Box
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Polynomial Algebra & Calculus (`Smooth.Multi.Poly`)

Symbolic partial derivatives, substitution, directional derivatives (`vdot`), symbolic slopes,
and expanded lexicographic polynomial normal form (`Terms`, `normalize`) for `MExpr n`.
-/

namespace Smooth.Multi.MExpr

variable {n : ℕ}

/-! ### Symbolic slopes, substitution, and derivatives -/

theorem sum_indicator (j : Fin n) (y : Fin n → ℝ) :
    ∑ i, (((if j = i then 1 else 0 : ℚ)) : ℝ) * y i = y j := by
  have h : ∀ i, (((if j = i then 1 else 0 : ℚ)) : ℝ) * y i = if j = i then y i else 0 := by
    intro i
    split_ifs <;> simp
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Symbolic slope of `e` along axis `i`, with base point `0`. -/
def slopeE (i : Fin n) : MExpr n → MExpr n
  | .const _ => .const 0
  | .var j => .const (if j = i then 1 else 0)
  | .add a b => .add (a.slopeE i) (b.slopeE i)
  | .sub a b => .sub (a.slopeE i) (b.slopeE i)
  | .mul a b => .add (.mul (a.slopeE i) b) (.mul (.const (a.evalQ fun _ => 0)) (b.slopeE i))

theorem denote_eq_slopes (e : MExpr n) (x : Fin n → ℝ) :
    e.denote x = ((e.evalQ fun _ => 0 : ℚ) : ℝ) + ∑ i, (e.slopeE i).denote x * x i := by
  induction e with
  | const q => simp [denote, evalQ, slopeE]
  | var j =>
      simp only [denote, evalQ, slopeE, Rat.cast_zero, zero_add]
      exact (sum_indicator j x).symm
  | add a b iha ihb =>
      simp only [denote, evalQ, slopeE, Rat.cast_add, add_mul, Finset.sum_add_distrib]
      rw [iha, ihb]
      simp only [← iha, ← ihb]
      linarith [iha, ihb]
  | sub a b iha ihb =>
      simp only [denote, evalQ, slopeE, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
      linarith [iha, ihb]
  | mul a b iha ihb =>
      have h : ∑ i, ((a.slopeE i).denote x * b.denote x +
            ((a.evalQ fun _ => 0 : ℚ) : ℝ) * (b.slopeE i).denote x) * x i =
          (∑ i, (a.slopeE i).denote x * x i) * b.denote x +
            ((a.evalQ fun _ => 0 : ℚ) : ℝ) * ∑ i, (b.slopeE i).denote x * x i := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [denote, evalQ, slopeE, Rat.cast_mul]
      rw [h]
      have ea : (∑ i, (a.slopeE i).denote x * x i) =
          a.denote x - ((a.evalQ fun _ => 0 : ℚ) : ℝ) := by linarith [iha]
      have eb : (∑ i, (b.slopeE i).denote x * x i) =
          b.denote x - ((b.evalQ fun _ => 0 : ℚ) : ℝ) := by linarith [ihb]
      rw [ea, eb]
      ring

/-- Substitutes polynomials for the coordinates of a polynomial. -/
def subst {m : ℕ} (σ : Fin m → MExpr n) : MExpr m → MExpr n
  | .const q => .const q
  | .var i => σ i
  | .add a b => .add (a.subst σ) (b.subst σ)
  | .sub a b => .sub (a.subst σ) (b.subst σ)
  | .mul a b => .mul (a.subst σ) (b.subst σ)

@[simp] theorem denote_subst {m : ℕ} (σ : Fin m → MExpr n)
    (e : MExpr m) (x : Fin n → ℝ) : (e.subst σ).denote x = e.denote fun i => (σ i).denote x := by
  induction e <;> simp_all [subst, denote]

/-- Symbolic partial derivative. -/
def diff (i : Fin n) : MExpr n → MExpr n
  | .const _ => .const 0
  | .var j => .const (if j = i then 1 else 0)
  | .add a b => .add (a.diff i) (b.diff i)
  | .sub a b => .sub (a.diff i) (b.diff i)
  | .mul a b => .add (.mul (a.diff i) b) (.mul a (b.diff i))

/-- The chain rule for a polynomial along a curve, within a set. -/
theorem hasDerivWithinAt_comp (e : MExpr n) {z : ℝ → Fin n → ℝ} {z' : Fin n → ℝ} {s : Set ℝ}
    {t : ℝ} (hz : ∀ i, HasDerivWithinAt (fun u => z u i) (z' i) s t) :
    HasDerivWithinAt (fun u => e.denote (z u)) (∑ i, (e.diff i).denote (z t) * z' i) s t := by
  induction e with
  | const q => simpa [denote, diff] using hasDerivWithinAt_const t s (q : ℝ)
  | var j => simpa only [denote, diff, sum_indicator] using hz j
  | add a b iha ihb =>
      refine (iha.add ihb).congr_deriv ?_
      simp only [denote, diff, add_mul, Finset.sum_add_distrib]
  | sub a b iha ihb =>
      refine (iha.sub ihb).congr_deriv ?_
      simp only [denote, diff, sub_mul, Finset.sum_sub_distrib]
  | mul a b iha ihb =>
      refine (iha.mul ihb).congr_deriv ?_
      simp only [denote, diff, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
        (Finset.sum_congr rfl fun i _ => by ring)

theorem hasDerivAt_comp (e : MExpr n) {z : ℝ → Fin n → ℝ} {z' : Fin n → ℝ} {t : ℝ}
    (hz : ∀ i, HasDerivAt (fun s => z s i) (z' i) t) :
    HasDerivAt (fun s => e.denote (z s)) (∑ i, (e.diff i).denote (z t) * z' i) t :=
  hasDerivWithinAt_univ.mp (e.hasDerivWithinAt_comp fun i => (hz i).hasDerivWithinAt)

/-- The directional derivative `∑ i, ∂ᵢV * fᵢ`. -/
def vdot (V : MExpr n) (f : Fin n → MExpr n) : MExpr n :=
  (List.finRange n).foldr (fun i acc => .add (.mul (V.diff i) (f i)) acc) (.const 0)

theorem denote_vdot_foldr (V : MExpr n) (f : Fin n → MExpr n) (x : Fin n → ℝ) (l : List (Fin n)) :
    (l.foldr (fun i acc => MExpr.add (.mul (V.diff i) (f i)) acc) (.const 0)).denote x =
      (l.map fun i => (V.diff i).denote x * (f i).denote x).sum := by
  induction l with
  | nil => simp [denote]
  | cons i l ih => simp [denote, ih]

theorem denote_vdot (V : MExpr n) (f : Fin n → MExpr n) (x : Fin n → ℝ) :
    (vdot V f).denote x = ∑ i, (V.diff i).denote x * (f i).denote x := by
  rw [vdot, denote_vdot_foldr, Fin.sum_univ_def]

/-! ### Polynomial normal form -/

/-- Value of a monomial, given as a list of variables. -/
def monoVal (m : List (Fin n)) (x : Fin n → ℝ) : ℝ := (m.map x).prod

/-- Inserts a variable into a sorted monomial. -/
def insertVar (i : Fin n) : List (Fin n) → List (Fin n)
  | [] => [i]
  | j :: t => if i ≤ j then i :: j :: t else j :: insertVar i t

theorem monoVal_insertVar (i : Fin n) (m : List (Fin n)) (x : Fin n → ℝ) :
    monoVal (insertVar i m) x = x i * monoVal m x := by
  induction m with
  | nil => simp [insertVar, monoVal]
  | cons j t ih =>
      by_cases h : i ≤ j
      · simp [insertVar, h, monoVal]
      · simp only [insertVar, h, ↓reduceIte]
        have ih' : ((insertVar i t).map x).prod = x i * (t.map x).prod := ih
        simp only [monoVal, List.map_cons, List.prod_cons, ih']
        ring

/-- Product of monomials. -/
def mulMono (a b : List (Fin n)) : List (Fin n) := a.foldr insertVar b

theorem monoVal_mulMono (a b : List (Fin n)) (x : Fin n → ℝ) :
    monoVal (mulMono a b) x = monoVal a x * monoVal b x := by
  induction a with
  | nil => simp [mulMono, monoVal]
  | cons i t ih =>
      have ih' : monoVal (t.foldr insertVar b) x = monoVal t x * monoVal b x := ih
      simp only [mulMono, List.foldr_cons, monoVal_insertVar, ih']
      simp only [monoVal, List.map_cons, List.prod_cons]
      ring

/-- A polynomial as a list of coefficient-monomial terms. -/
abbrev Terms (n : ℕ) := List (ℚ × List (Fin n))

/-- Value of a list of terms. -/
def termsVal (p : Terms n) (x : Fin n → ℝ) : ℝ :=
  (p.map fun t => (t.1 : ℝ) * monoVal t.2 x).sum

/-- Pure lexicographic order on exponent vectors, read off sorted variable lists: at the first
difference, the list with the smaller variable has more of it and is larger, and a proper prefix is
smaller. Multiplying by a monomial preserves the order, so products of sorted term lists stay
sorted. -/
def monoLt : List (Fin n) → List (Fin n) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | u :: a, v :: b => if u.val < v.val then false else if v.val < u.val then true else monoLt a b

theorem eq_of_not_monoLt : ∀ {a b : List (Fin n)}, monoLt a b = false → monoLt b a = false → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [monoLt] at h
  | _ :: _, [], _, h => by simp [monoLt] at h
  | u :: a, v :: b, h₁, h₂ => by
      simp only [monoLt] at h₁ h₂
      by_cases huv : u.val < v.val
      · have hvu : ¬v.val < u.val := by omega
        simp only [huv, hvu, ↓reduceIte] at h₂
        exact absurd h₂ (by decide)
      by_cases hvu : v.val < u.val
      · simp only [huv, hvu, ↓reduceIte] at h₁
        exact absurd h₁ (by decide)
      simp only [huv, hvu, ↓reduceIte] at h₁ h₂
      rw [Fin.ext (by omega : u.val = v.val), eq_of_not_monoLt h₁ h₂]

/-- Merges `x :: xs` into a sorted list, given the merge `rec` of `xs` into any list. The nesting
keeps the recursion structural, so the kernel can evaluate it. -/
def mergeAux (x : ℚ × List (Fin n)) (xs : Terms n) (rec : Terms n → Terms n) : Terms n → Terms n
  | [] => x :: xs
  | y :: ys =>
      if monoLt x.2 y.2 then x :: rec (y :: ys)
      else if monoLt y.2 x.2 then y :: mergeAux x xs rec ys
      else (x.1 + y.1, x.2) :: rec ys

/-- Sum of term lists. On lists sorted by `monoLt` this is a linear merge, and the result is sorted
with equal monomials combined. -/
def addTerms : Terms n → Terms n → Terms n
  | [], q => q
  | x :: xs, q => mergeAux x xs (addTerms xs) q

theorem termsVal_mergeAux (x : ℚ × List (Fin n)) (xs : Terms n) (rec : Terms n → Terms n)
    (x' : Fin n → ℝ) (hrec : ∀ q, termsVal (rec q) x' = termsVal xs x' + termsVal q x')
    (q : Terms n) :
    termsVal (mergeAux x xs rec q) x' = termsVal (x :: xs) x' + termsVal q x' := by
  induction q with
  | nil => simp [mergeAux, termsVal]
  | cons y ys ih =>
      simp only [mergeAux]
      split
      · simp only [termsVal, List.map_cons, List.sum_cons] at hrec ⊢
        rw [hrec]
        simp only [List.map_cons, List.sum_cons]
        ring
      · split
        · simp only [termsVal, List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]
          ring
        · rename_i h₁ h₂
          have he := eq_of_not_monoLt (Bool.not_eq_true _ ▸ h₁) (Bool.not_eq_true _ ▸ h₂)
          simp only [termsVal, List.map_cons, List.sum_cons, Rat.cast_add] at hrec ⊢
          rw [hrec, he]
          ring

theorem termsVal_addTerms (p q : Terms n) (x : Fin n → ℝ) :
    termsVal (addTerms p q) x = termsVal p x + termsVal q x := by
  induction p generalizing q with
  | nil => simp [addTerms, termsVal]
  | cons s r ih => exact termsVal_mergeAux s r (addTerms r) x ih q

/-- Multiplies a term list by one term. -/
def scaleTerms (t : ℚ × List (Fin n)) (q : Terms n) : Terms n :=
  q.map fun s => (t.1 * s.1, mulMono t.2 s.2)

theorem termsVal_scaleTerms (t : ℚ × List (Fin n)) (q : Terms n) (x : Fin n → ℝ) :
    termsVal (scaleTerms t q) x = (t.1 : ℝ) * monoVal t.2 x * termsVal q x := by
  induction q with
  | nil => simp [scaleTerms, termsVal]
  | cons s r ih =>
      have ih' : ((scaleTerms t r).map fun t => (t.1 : ℝ) * monoVal t.2 x).sum =
          (t.1 : ℝ) * monoVal t.2 x * (r.map fun t => (t.1 : ℝ) * monoVal t.2 x).sum := ih
      have hc : scaleTerms t (s :: r) = (t.1 * s.1, mulMono t.2 s.2) :: scaleTerms t r := rfl
      rw [hc]
      simp only [termsVal, List.map_cons, List.sum_cons, ih', Rat.cast_mul, monoVal_mulMono]
      ring

/-- Product of term lists. -/
def mulTerms (p q : Terms n) : Terms n :=
  p.foldr (fun t acc => addTerms (scaleTerms t q) acc) []

theorem termsVal_mulTerms (p q : Terms n) (x : Fin n → ℝ) :
    termsVal (mulTerms p q) x = termsVal p x * termsVal q x := by
  induction p with
  | nil => simp [mulTerms, termsVal]
  | cons s r ih =>
      have ih' : termsVal (r.foldr (fun t acc => addTerms (scaleTerms t q) acc) []) x =
          termsVal r x * termsVal q x := ih
      simp only [mulTerms, List.foldr_cons, termsVal_addTerms, termsVal_scaleTerms, ih']
      simp only [termsVal, List.map_cons, List.sum_cons]
      ring

/-- Expands an expression into merged terms. -/
def toTerms : MExpr n → Terms n
  | .const q => [(q, [])]
  | .var i => [(1, [i])]
  | .add a b => addTerms a.toTerms b.toTerms
  | .sub a b => addTerms a.toTerms (scaleTerms (-1, []) b.toTerms)
  | .mul a b => mulTerms a.toTerms b.toTerms

theorem termsVal_toTerms (e : MExpr n) (x : Fin n → ℝ) :
    termsVal e.toTerms x = e.denote x := by
  induction e with
  | const q => simp [toTerms, termsVal, monoVal, denote]
  | var i => simp [toTerms, termsVal, monoVal, denote]
  | add a b iha ihb => simp only [toTerms, termsVal_addTerms, iha, ihb, denote]
  | sub a b iha ihb =>
      simp only [toTerms, termsVal_addTerms, termsVal_scaleTerms, iha, ihb, denote]
      simp [monoVal]
      ring
  | mul a b iha ihb => simp only [toTerms, termsVal_mulTerms, iha, ihb, denote]

/-- A monomial as an expression. -/
def monoExpr (m : List (Fin n)) : MExpr n := m.foldr (fun i acc => .mul (.var i) acc) (.const 1)

theorem denote_monoExpr (m : List (Fin n)) (x : Fin n → ℝ) :
    (monoExpr m).denote x = monoVal m x := by
  induction m with
  | nil => simp [monoExpr, denote, monoVal]
  | cons i t ih =>
      have ih' : (t.foldr (fun i acc => MExpr.mul (.var i) acc) (.const 1)).denote x =
          monoVal t x := ih
      simp [monoExpr, denote, ih', monoVal]

/-- Rebuilds an expression, dropping cancelled terms. -/
def ofTerms : Terms n → MExpr n
  | [] => .const 0
  | t :: r => if t.1 = 0 then ofTerms r else .add (.mul (.const t.1) (monoExpr t.2)) (ofTerms r)

theorem denote_ofTerms (p : Terms n) (x : Fin n → ℝ) :
    (ofTerms p).denote x = termsVal p x := by
  induction p with
  | nil => simp [ofTerms, denote, termsVal]
  | cons t r ih =>
      have ih' : (ofTerms r).denote x = (r.map fun t => (t.1 : ℝ) * monoVal t.2 x).sum := ih
      by_cases h : t.1 = 0
      · simp [ofTerms, h, ih', termsVal]
      · simp [ofTerms, h, denote, denote_monoExpr, ih', termsVal]

/-- Expanded polynomial normal form. -/
def normalize (e : MExpr n) : MExpr n := ofTerms e.toTerms

theorem denote_normalize (e : MExpr n) (x : Fin n → ℝ) :
    e.normalize.denote x = e.denote x := by
  rw [normalize, denote_ofTerms, termsVal_toTerms]

end Smooth.Multi.MExpr
