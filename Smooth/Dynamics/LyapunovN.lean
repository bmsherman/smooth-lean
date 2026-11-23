module

public import Smooth.Dynamics.Lyapunov
public import Smooth.Multi.Box

@[expose] public section

/-!
# Automatic `n`-Dimensional Lyapunov Certificates (`Smooth.Dynamics.LyapunovN`)

Given only a polynomial vector field `f`, a candidate `V`, a decay rate, a level and a box,
`lyapunovCheck` decides by kernel computation that `V` traps and contracts solutions.

`V̇ + α V` vanishes at the equilibrium, so a direct enclosure cannot prove its sign there. The
checker therefore factors a polynomial `e` with `e 0 = 0` and zero gradient at `0` as
`e x = ∑ i j, H i j x * x i * x j`, using symbolic slopes, and checks on adaptive cells that the
symmetrized matrix `H` is strictly diagonally dominant with positive diagonal.

Diagonal dominance is sufficient but not necessary. It suits candidates obtained from a Lyapunov
equation with identity right-hand side.
-/

/-! ### Symbolic slopes and derivatives -/

namespace Smooth.Multi.MExpr

variable {n : ℕ}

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

/-- Symbolic partial derivative. -/
def diff (i : Fin n) : MExpr n → MExpr n
  | .const _ => .const 0
  | .var j => .const (if j = i then 1 else 0)
  | .add a b => .add (a.diff i) (b.diff i)
  | .sub a b => .sub (a.diff i) (b.diff i)
  | .mul a b => .add (.mul (a.diff i) b) (.mul a (b.diff i))

theorem hasDerivAt_comp (e : MExpr n) {z : ℝ → Fin n → ℝ} {z' : Fin n → ℝ} {t : ℝ}
    (hz : ∀ i, HasDerivAt (fun s => z s i) (z' i) t) :
    HasDerivAt (fun s => e.denote (z s)) (∑ i, (e.diff i).denote (z t) * z' i) t := by
  induction e with
  | const q => simpa [denote, diff] using hasDerivAt_const t (q : ℝ)
  | var j => simpa only [denote, diff, sum_indicator] using hz j
  | add a b iha ihb =>
      refine (iha.add ihb).congr_deriv ?_
      simp only [denote, diff, add_mul, Finset.sum_add_distrib]
  | sub a b iha ihb =>
      refine (iha.sub ihb).congr_deriv ?_
      simp only [denote, diff, sub_mul, Finset.sum_sub_distrib]
  | mul a b iha ihb =>
      refine (iha.mul ihb).congr_deriv ?_
      simp only [denote, diff, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
        (Finset.sum_congr rfl fun i _ => by ring)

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

/-- Adds a term, merging it with an equal monomial. -/
def addTerm (t : ℚ × List (Fin n)) : Terms n → Terms n
  | [] => [t]
  | s :: r => if s.2 = t.2 then (s.1 + t.1, s.2) :: r else s :: addTerm t r

theorem termsVal_addTerm (t : ℚ × List (Fin n)) (p : Terms n) (x : Fin n → ℝ) :
    termsVal (addTerm t p) x = (t.1 : ℝ) * monoVal t.2 x + termsVal p x := by
  induction p with
  | nil => simp [addTerm, termsVal]
  | cons s r ih =>
      by_cases h : s.2 = t.2
      · simp only [addTerm, h, ↓reduceIte, termsVal, List.map_cons, List.sum_cons, Rat.cast_add]
        ring
      · simp only [addTerm, h, ↓reduceIte]
        have ih' : ((addTerm t r).map fun t => (t.1 : ℝ) * monoVal t.2 x).sum =
            (t.1 : ℝ) * monoVal t.2 x + (r.map fun t => (t.1 : ℝ) * monoVal t.2 x).sum := ih
        simp only [termsVal, List.map_cons, List.sum_cons, ih']
        ring

/-- Sum of term lists. -/
def addTerms (p q : Terms n) : Terms n := p.foldr addTerm q

theorem termsVal_addTerms (p q : Terms n) (x : Fin n → ℝ) :
    termsVal (addTerms p q) x = termsVal p x + termsVal q x := by
  induction p with
  | nil => simp [addTerms, termsVal]
  | cons s r ih =>
      have ih' : termsVal (r.foldr addTerm q) x = termsVal r x + termsVal q x := ih
      simp only [addTerms, List.foldr_cons, termsVal_addTerm, ih']
      simp only [termsVal, List.map_cons, List.sum_cons]
      ring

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

namespace Smooth.Dynamics.LyapunovN

open Set Smooth.Multi
open Smooth.Dynamics.Lyapunov (stays_of_lyapunov decay_of_lyapunov)

variable {n : ℕ}

/-! ### Quadratic forms by diagonal dominance -/

/-- A symmetric form with a dominant nonnegative diagonal is nonnegative. -/
theorem quadForm_nonneg_of_dominant (M : Fin n → Fin n → ℝ) (hsym : ∀ i j, M i j = M j i)
    (hdom : ∀ i, ∑ j, (if j = i then 0 else |M i j|) ≤ M i i) (x : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, M i j * x i * x j := by
  let a : Fin n → Fin n → ℝ := fun i j => if j = i then 0 else |M i j|
  have hasym : ∀ i j, a i j = a j i := by
    intro i j
    by_cases h : j = i
    · subst h; rfl
    · have h' : ¬i = j := fun e => h e.symm
      simp [a, h, h', hsym i j]
  have hterm : ∀ i j, (if j = i then M i i * x i ^ 2 else 0) -
      a i j * (x i ^ 2 + x j ^ 2) / 2 ≤ M i j * x i * x j := by
    intro i j
    by_cases h : j = i
    · subst h
      simp [a]
      nlinarith
    · simp only [a, h, ↓reduceIte]
      have hb : |M i j * x i * x j| ≤ |M i j| * (x i ^ 2 + x j ^ 2) / 2 := by
        rw [mul_assoc, abs_mul, abs_mul]
        have : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
          nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
        nlinarith [abs_nonneg (M i j)]
      linarith [(abs_le.mp hb).1]
  have hswap : ∑ i, ∑ j, a i j * x j ^ 2 = ∑ i, ∑ j, a i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hasym]
  have hsum : ∑ i, (M i i - ∑ j, a i j) * x i ^ 2 ≤ ∑ i, ∑ j, M i j * x i * x j := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm i j
    refine le_trans (le_of_eq ?_) h
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have e : ∑ i, ∑ j, a i j * (x i ^ 2 + x j ^ 2) / 2 =
        ∑ i, (∑ j, a i j) * x i ^ 2 := by
      have e₁ : ∑ i, ∑ j, a i j * (x i ^ 2 + x j ^ 2) / 2 =
          (∑ i, ∑ j, a i j * x i ^ 2 + ∑ i, ∑ j, a i j * x j ^ 2) / 2 := by
        simp only [mul_add, add_div, Finset.sum_add_distrib, Finset.sum_div]
      rw [e₁, hswap]
      simp only [Finset.sum_mul]
      ring
    rw [e]
    simp only [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) hsum
  exact mul_nonneg (by simpa [a] using sub_nonneg.mpr (hdom i)) (sq_nonneg _)

/-- Symmetrized second-slope entry. -/
def entry (e : MExpr n) (i j : Fin n) : MExpr n :=
  .mul (.const (1 / 2))
    (.add ((e.slopeE i).slopeE j) ((e.slopeE j).slopeE i))

/-- Upper bound on `|e|` on a cell. -/
def absBound (e : MExpr n) (c r : Fin n → ℚ) : ℚ :=
  max (-e.lowerB c r) (e.upperB c r)

/-- Lower bound on the diagonal dominance margin of row `i`. -/
def rowMargin (e : MExpr n) (c r : Fin n → ℚ) (i : Fin n) : ℚ :=
  (entry e i i).lowerB c r -
    (List.ofFn fun j => if j = i then (0 : ℚ) else absBound (entry e i j) c r).sum

/-- The widest axis of a cell. -/
def widestAxis (r : Fin n → ℚ) : Option (Fin n) :=
  (List.finRange n).foldl
    (fun best i =>
      match best with
      | none => some i
      | some j => if r j < r i then some i else some j)
    none

/-- Checks `0 ≤ e` on the box of radius `ρ` around `0`. -/
def quadOn (e : MExpr n) (fuel : ℕ) (ρ : Fin n → ℚ) : Bool :=
  decide (e.evalQ (fun _ => 0) = 0) &&
    (List.finRange n).all (fun i => decide ((e.slopeE i).evalQ (fun _ => 0) = 0)) &&
    refine (fun c r => (List.finRange n).all fun i => decide (0 < rowMargin e c r i))
      (fun _ r => widestAxis r) fuel (fun _ => 0) ρ

theorem abs_le_absBound (e : MExpr n) {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : InBox c r x) :
    |e.denote x| ≤ ((absBound e c r : ℚ) : ℝ) := by
  simp only [absBound, Rat.cast_max, Rat.cast_neg]
  have h₁ := le_max_left (-((e.lowerB c r : ℚ) : ℝ)) ((e.upperB c r : ℚ) : ℝ)
  have h₂ := e.lowerB_le hx
  exact abs_le.mpr ⟨by linarith, (e.le_upperB hx).trans (le_max_right _ _)⟩

theorem dominant_of_rowMargin {e : MExpr n} {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : InBox c r x)
    {i : Fin n} (h : 0 < rowMargin e c r i) :
    ∑ j, (if j = i then 0 else |(entry e i j).denote x|) ≤ (entry e i i).denote x := by
  have hq : (0 : ℝ) < ((rowMargin e c r i : ℚ) : ℝ) := by exact_mod_cast h
  simp only [rowMargin, Rat.cast_sub, Rat.cast_list_sum, List.map_ofFn] at hq
  have hsum : ((List.ofFn ((fun q : ℚ => (q : ℝ)) ∘
      fun j => if j = i then (0 : ℚ) else absBound (entry e i j) c r)).sum) =
      ∑ j, (if j = i then (0 : ℝ) else ((absBound (entry e i j) c r : ℚ) : ℝ)) := by
    rw [List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i <;> simp [hj]
  have hle : ∑ j, (if j = i then 0 else |(entry e i j).denote x|) ≤
      ∑ j, (if j = i then (0 : ℝ) else ((absBound (entry e i j) c r : ℚ) : ℝ)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = i
    · simp [hj]
    · simpa [hj] using abs_le_absBound (entry e i j) hx
  have hd := (entry e i i).lowerB_le hx
  rw [hsum] at hq
  linarith

theorem quadOn_sound {e : MExpr n} {fuel : ℕ} {ρ : Fin n → ℚ} (h : quadOn e fuel ρ = true)
    {x : Fin n → ℝ} (hx : InBox (fun _ => 0) ρ x) : 0 ≤ e.denote x := by
  simp only [quadOn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_true_left] at h
  obtain ⟨⟨h0, hs⟩, hr⟩ := h
  have hdom : ∀ i, ∑ j, (if j = i then 0 else |(entry e i j).denote x|) ≤
      (entry e i i).denote x := by
    intro i
    refine refine_sound
      (P := fun x => ∑ j, (if j = i then 0 else |(entry e i j).denote x|) ≤
        (entry e i i).denote x) ?_ hr hx
    intro c r ht y hy
    simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_true_left] at ht
    exact dominant_of_rowMargin hy (ht i)
  have hsym : ∀ i j, (entry e i j).denote x = (entry e j i).denote x := by
    intro i j
    simp only [entry, MExpr.denote]
    ring
  have hq := quadForm_nonneg_of_dominant (fun i j => (entry e i j).denote x) hsym hdom x
  have hexp : e.denote x = ∑ i, ∑ j, ((e.slopeE i).slopeE j).denote x * x i * x j := by
    rw [e.denote_eq_slopes x, h0]
    simp only [Rat.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(e.slopeE i).denote_eq_slopes x, hs i]
    simp only [Rat.cast_zero, zero_add, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsymm : ∑ i, ∑ j, (entry e i j).denote x * x i * x j = e.denote x := by
    have hcomm : ∑ i, ∑ j, ((e.slopeE j).slopeE i).denote x * x i * x j =
        ∑ i, ∑ j, ((e.slopeE i).slopeE j).denote x * x i * x j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsplit : ∑ i, ∑ j, (entry e i j).denote x * x i * x j =
        (∑ i, ∑ j, ((e.slopeE i).slopeE j).denote x * x i * x j +
          ∑ i, ∑ j, ((e.slopeE j).slopeE i).denote x * x i * x j) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [entry, MExpr.denote]
      push_cast
      ring
    rw [hsplit, hcomm, ← hexp]
    ring
  rw [← hsymm]
  exact hq

/-! ### The certificate -/

/-- The directional derivative `∑ i, ∂ᵢV * fᵢ`. -/
def vdot (V : MExpr n) (f : Fin n → MExpr n) : MExpr n :=
  (List.finRange n).foldr (fun i acc => .add (.mul (V.diff i) (f i)) acc) (.const 0)

theorem denote_foldr (V : MExpr n) (f : Fin n → MExpr n) (x : Fin n → ℝ) (l : List (Fin n)) :
    (l.foldr (fun i acc => MExpr.add (.mul (V.diff i) (f i)) acc) (.const 0)).denote x =
      (l.map fun i => (V.diff i).denote x * (f i).denote x).sum := by
  induction l with
  | nil => simp [MExpr.denote]
  | cons i l ih => simp [MExpr.denote, ih]

theorem denote_vdot (V : MExpr n) (f : Fin n → MExpr n) (x : Fin n → ℝ) :
    (vdot V f).denote x = ∑ i, (V.diff i).denote x * (f i).denote x := by
  rw [vdot, denote_foldr, Fin.sum_univ_def]

/-- `-(V̇ + α V)`. -/
def decayGap (V : MExpr n) (f : Fin n → MExpr n) (α : ℚ) : MExpr n :=
  .sub (.const 0) (.add (vdot V f) (.mul (.const α) V))

/-- `V - level`. -/
def levelGap (V : MExpr n) (level : ℚ) : MExpr n := .sub V (.const level)

/-- Checks that `V` exceeds `level` on all faces of the box. -/
def facesOK (V : MExpr n) (level : ℚ) (ρ : Fin n → ℚ) (fuel : ℕ) : Bool :=
  (List.finRange n).all fun i =>
    posBox (levelGap V level) fuel (Function.update (fun _ => 0) i (ρ i))
        (Function.update ρ i 0) &&
      posBox (levelGap V level) fuel (Function.update (fun _ => 0) i (-ρ i))
        (Function.update ρ i 0)

/-- Decides that `V` is a Lyapunov function with rate `α` trapping the level `level`. -/
def lyapunovCheck (V : MExpr n) (f : Fin n → MExpr n) (α level : ℚ) (ρ : Fin n → ℚ)
    (fuel : ℕ) : Bool :=
  decide (0 ≤ α) && (List.finRange n).all (fun i => decide (0 < ρ i)) &&
    quadOn V.normalize fuel ρ && quadOn (decayGap V f α).normalize fuel ρ && facesOK V level ρ fuel

theorem frontier_box {ρ : Fin n → ℚ} {p : Fin n → ℝ}
    (hp : p ∈ frontier (cell (fun _ => 0) ρ)) :
    InBox (fun _ => 0) ρ p ∧ ∃ i, p i = ρ i ∨ p i = -(ρ i : ℝ) := by
  have hclosed : IsClosed (cell (fun _ : Fin n => (0 : ℚ)) ρ) := isClosed_Icc
  have hin : p ∈ cell (fun _ => 0) ρ := by
    have := hp.1
    rwa [hclosed.closure_eq] at this
  have hbox := mem_cell.mp hin
  refine ⟨hbox, ?_⟩
  by_contra hne
  push Not at hne
  have hopen : IsOpen (Set.pi univ fun i => Ioo (-(ρ i : ℝ)) (ρ i)) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hsub : (Set.pi univ fun i => Ioo (-(ρ i : ℝ)) (ρ i)) ⊆ cell (fun _ => 0) ρ := by
    intro y hy
    refine mem_cell.mpr fun i => ?_
    have := hy i (mem_univ i)
    simpa using abs_le.mpr ⟨this.1.le, this.2.le⟩
  have hmem : p ∈ Set.pi univ fun i => Ioo (-(ρ i : ℝ)) (ρ i) := by
    intro i _
    have hb := hbox i
    simp only [Rat.cast_zero, sub_zero] at hb
    have hb' := abs_le.mp hb
    exact ⟨lt_of_le_of_ne hb'.1 (Ne.symm (hne i).2), lt_of_le_of_ne hb'.2 (hne i).1⟩
  exact hp.2 (interior_maximal hsub hopen hmem)

theorem facesOK_sound {V : MExpr n} {level : ℚ} {ρ : Fin n → ℚ} {fuel : ℕ}
    (h : facesOK V level ρ fuel = true) {p : Fin n → ℝ}
    (hp : p ∈ frontier (cell (fun _ => 0) ρ)) : (level : ℝ) < V.denote p := by
  obtain ⟨hbox, i, hi⟩ := frontier_box hp
  simp only [facesOK, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.and_eq_true] at h
  have face : ∀ s : ℚ, (p i = (s : ℝ)) →
      InBox (Function.update (fun _ => 0) i s) (Function.update ρ i 0) p := by
    intro s hs j
    by_cases hj : j = i
    · subst hj
      simp [hs]
    · simpa [Function.update_of_ne hj] using hbox j
  have hgap : 0 < (levelGap V level).denote p := by
    rcases hi with hi | hi
    · exact posBox_sound (h i).1 (face (ρ i) hi)
    · exact posBox_sound (h i).2 (face (-ρ i) (by simpa using hi))
  simpa [levelGap, MExpr.denote] using hgap

/-- A passing check traps every solution starting in the level set and contracts `V`. -/
theorem lyapunov_certified {V : MExpr n} {f : Fin n → MExpr n} {α level : ℚ} {ρ : Fin n → ℚ}
    {fuel : ℕ} (hcheck : lyapunovCheck V f α level ρ fuel = true)
    {z : ℝ → Fin n → ℝ} {T : ℝ} (hc : ∀ i, ContinuousOn (fun t => z t i) (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s => z s i) ((f i).denote (z t)) t)
    (h0 : InBox (fun _ => 0) ρ (z 0)) (hlevel : V.denote (z 0) ≤ level) :
    ∀ t ∈ Icc 0 T, InBox (fun _ => 0) ρ (z t) ∧
      V.denote (z t) ≤ V.denote (z 0) * Real.exp (-((α : ℝ) * t)) := by
  simp only [lyapunovCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨hα, -⟩, hV⟩, hgap⟩, hfaces⟩ := hcheck
  have hα' : (0 : ℝ) ≤ α := by exact_mod_cast hα
  have hzc : ContinuousOn z (Icc 0 T) := continuousOn_pi.mpr hc
  have hVc : ContinuousOn (fun s => V.denote (z s)) (Icc 0 T) :=
    V.continuous_denote.comp_continuousOn hzc
  let w : ℝ → ℝ := fun t => (vdot V f).denote (z t)
  have hVd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => V.denote (z s)) (w t) t := by
    intro t ht
    have h := V.hasDerivAt_comp (hd t ht)
    simpa only [w, denote_vdot] using h
  have hdecay : ∀ t, InBox (fun _ => 0) ρ (z t) → w t + α * V.denote (z t) ≤ 0 := by
    intro t ht
    have h := quadOn_sound hgap ht
    rw [MExpr.denote_normalize] at h
    simp only [decayGap, MExpr.denote, Rat.cast_zero, zero_sub] at h
    simp only [w]
    linarith
  have hstay := stays_of_lyapunov (B := cell (fun _ => 0) ρ) (z := z) (W := V.denote)
    (c := (level : ℝ)) isClosed_Icc hzc hVc hVd
    (fun t _ hm => by
      have hbox := mem_cell.mp hm
      have h₁ := hdecay t hbox
      have h₂ := quadOn_sound hV hbox
      rw [MExpr.denote_normalize] at h₂
      nlinarith [mul_nonneg hα' h₂])
    (mem_cell.mpr h0) hlevel (fun p hp => facesOK_sound hfaces hp)
  intro t ht
  refine ⟨mem_cell.mp (hstay t ht), ?_⟩
  exact decay_of_lyapunov hVc hVd (fun s hs =>
    hdecay s (mem_cell.mp (hstay s ⟨hs.1.le, hs.2.le⟩))) t ht

/-! ### Flagships -/

/-- The Lorenz candidate `x² / 10 + y² + z²`. -/
def lorenzV : MExpr 3 :=
  .add (.add (.mul (.const (1 / 10)) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))
    (.mul (.var 2) (.var 2))

/-- The Lorenz field with `σ = 10`, `ρ = 1/2`, `β = 8/3`. -/
def lorenzF : Fin 3 → MExpr 3 := ![
  .mul (.const 10) (.sub (.var 1) (.var 0)),
  .sub (.mul (.var 0) (.sub (.const (1 / 2)) (.var 2))) (.var 1),
  .sub (.mul (.var 0) (.var 1)) (.mul (.const (8 / 3)) (.var 2))]

/-- The Lorenz box radii. -/
def lorenzBox : Fin 3 → ℚ := ![3, 1, 1]

theorem lorenz_check : lyapunovCheck lorenzV lorenzF (1 / 4) (4 / 5) lorenzBox 6 = true := by
  decide +kernel

/-- Every Lorenz solution with `σ = 10`, `ρ = 1/2`, `β = 8/3` that starts in
`x² / 10 + y² + z² ≤ 4/5` stays in `|x| ≤ 3`, `|y|, |z| ≤ 1`, and that energy decays at rate at
least `1/4`. -/
theorem lorenz_certified {z : ℝ → Fin 3 → ℝ} {T : ℝ}
    (hc : ∀ i, ContinuousOn (fun t => z t i) (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => z s 0) (10 * (z t 1 - z t 0)) t)
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => z s 1) (z t 0 * (1 / 2 - z t 2) - z t 1) t)
    (hz : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => z s 2) (z t 0 * z t 1 - 8 / 3 * z t 2) t)
    (h0 : 1 / 10 * (z 0 0 * z 0 0) + z 0 1 * z 0 1 + z 0 2 * z 0 2 ≤ 4 / 5) :
    ∀ t ∈ Icc 0 T, |z t 0| ≤ 3 ∧ |z t 1| ≤ 1 ∧ |z t 2| ≤ 1 ∧
      1 / 10 * (z t 0 * z t 0) + z t 1 * z t 1 + z t 2 * z t 2 ≤
        (1 / 10 * (z 0 0 * z 0 0) + z 0 1 * z 0 1 + z 0 2 * z 0 2) * Real.exp (-(1 / 4 * t)) := by
  have hV : ∀ p : Fin 3 → ℝ, lorenzV.denote p = 1 / 10 * (p 0 * p 0) + p 1 * p 1 + p 2 * p 2 := by
    intro p
    simp [lorenzV, MExpr.denote]
  have hd : ∀ t ∈ Ioo 0 T, ∀ i,
      HasDerivAt (fun s => z s i) ((lorenzF i).denote (z t)) t := by
    intro t ht i
    fin_cases i
    · simpa [lorenzF, MExpr.denote] using hx t ht
    · simpa [lorenzF, MExpr.denote] using hy t ht
    · simpa [lorenzF, MExpr.denote] using hz t ht
  have hbox0 : InBox (fun _ => 0) lorenzBox (z 0) := by
    intro i
    fin_cases i
    · have : z 0 0 ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith [mul_self_nonneg (z 0 1), mul_self_nonneg (z 0 2)]
      simpa [lorenzBox] using abs_le_of_sq_le_sq this (by norm_num)
    · have : z 0 1 ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [mul_self_nonneg (z 0 0), mul_self_nonneg (z 0 2)]
      simpa [lorenzBox] using abs_le_of_sq_le_sq this (by norm_num)
    · have : z 0 2 ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [mul_self_nonneg (z 0 0), mul_self_nonneg (z 0 1)]
      simpa [lorenzBox] using abs_le_of_sq_le_sq this (by norm_num)
  have hlevel : lorenzV.denote (z 0) ≤ ((4 / 5 : ℚ) : ℝ) := by
    rw [hV]
    norm_num
    norm_num at h0
    linarith
  intro t ht
  obtain ⟨hb, hdec⟩ := lyapunov_certified lorenz_check hc hd hbox0 hlevel t ht
  have h₀ := hb 0
  have h₁ := hb 1
  have h₂ := hb 2
  simp [lorenzBox] at h₀ h₁ h₂
  refine ⟨h₀, h₁, h₂, ?_⟩
  rw [hV, hV] at hdec
  simpa using hdec

/-- The reversed Van der Pol candidate. -/
def vdpV : MExpr 2 :=
  .add (.sub (.mul (.const (3 / 2)) (.mul (.var 0) (.var 0))) (.mul (.var 0) (.var 1)))
    (.mul (.var 1) (.var 1))

/-- The reversed Van der Pol field. -/
def vdpF : Fin 2 → MExpr 2 := ![
  .sub (.const 0) (.var 1),
  .add (.var 0) (.mul (.sub (.mul (.var 0) (.var 0)) (.const 1)) (.var 1))]

theorem vdp_check : lyapunovCheck vdpV vdpF (1 / 40) (1 / 4) ![14 / 25, 14 / 25] 8 = true := by
  decide +kernel

/-- Every solution of the reversed Van der Pol oscillator that starts in
`3/2 x² - x y + y² ≤ 1/4` stays in `|x|, |y| ≤ 14/25`, and that energy decays at rate at least
`1/40`. -/
theorem reversedVanDerPol_certified {z : ℝ → Fin 2 → ℝ} {T : ℝ}
    (hc : ∀ i, ContinuousOn (fun t => z t i) (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => z s 0) (-z t 1) t)
    (hy : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => z s 1) (z t 0 + (z t 0 * z t 0 - 1) * z t 1) t)
    (h0 : 3 / 2 * (z 0 0 * z 0 0) - z 0 0 * z 0 1 + z 0 1 * z 0 1 ≤ 1 / 4) :
    ∀ t ∈ Icc 0 T, |z t 0| ≤ 14 / 25 ∧ |z t 1| ≤ 14 / 25 ∧
      3 / 2 * (z t 0 * z t 0) - z t 0 * z t 1 + z t 1 * z t 1 ≤
        (3 / 2 * (z 0 0 * z 0 0) - z 0 0 * z 0 1 + z 0 1 * z 0 1) *
          Real.exp (-(1 / 40 * t)) := by
  have hV : ∀ p : Fin 2 → ℝ,
      vdpV.denote p = 3 / 2 * (p 0 * p 0) - p 0 * p 1 + p 1 * p 1 := by
    intro p
    simp [vdpV, MExpr.denote]
  have hd : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s => z s i) ((vdpF i).denote (z t)) t := by
    intro t ht i
    fin_cases i
    · simpa [vdpF, MExpr.denote] using hx t ht
    · simpa [vdpF, MExpr.denote] using hy t ht
  have hbox0 : InBox (fun _ => 0) ![14 / 25, 14 / 25] (z 0) := by
    intro i
    fin_cases i
    · have : z 0 0 ^ 2 ≤ (14 / 25 : ℝ) ^ 2 := by nlinarith [sq_nonneg (z 0 1 - z 0 0 / 2)]
      simpa using abs_le_of_sq_le_sq this (by norm_num)
    · have : z 0 1 ^ 2 ≤ (14 / 25 : ℝ) ^ 2 := by nlinarith [sq_nonneg (z 0 0 - z 0 1 / 3)]
      simpa using abs_le_of_sq_le_sq this (by norm_num)
  have hlevel : vdpV.denote (z 0) ≤ ((1 / 4 : ℚ) : ℝ) := by
    rw [hV]
    norm_num
    norm_num at h0
    linarith
  intro t ht
  obtain ⟨hb, hdec⟩ := lyapunov_certified vdp_check hc hd hbox0 hlevel t ht
  have h₀ := hb 0
  have h₁ := hb 1
  simp at h₀ h₁
  refine ⟨by simpa using h₀, by simpa using h₁, ?_⟩
  rw [hV, hV] at hdec
  simpa using hdec

end Smooth.Dynamics.LyapunovN
