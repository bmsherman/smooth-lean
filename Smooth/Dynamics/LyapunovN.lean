module

public import Smooth.Dynamics.Lyapunov
public import Smooth.Multi.Poly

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

/-! ### Quadratic forms by exact `LDLᵀ` -/

/-- A list-indexed quadratic form. -/
noncomputable def listQ (A : Fin n → Fin n → ℚ) (x : Fin n → ℝ) (l : List (Fin n)) : ℝ :=
  (l.map fun i => (l.map fun j => (A i j : ℝ) * x i * x j).sum).sum

/-- One symmetric Gaussian elimination step on pivot `k`. -/
def schur (A : Fin n → Fin n → ℚ) (k : Fin n) (i j : Fin n) : ℚ :=
  A i j - A i k * A k j / A k k

/-- Exact `LDLᵀ`: every pivot on the list is positive. -/
def ldlPos (A : Fin n → Fin n → ℚ) : List (Fin n) → Bool
  | [] => true
  | k :: rest =>
      decide (0 < A k k) &&
        let t := buildRows (schur A k)
        ldlPos (readRows t) rest

theorem listQ_cons (A : Fin n → Fin n → ℚ) (hsym : ∀ i j, A i j = A j i) (x : Fin n → ℝ)
    (k : Fin n) (rest : List (Fin n)) :
    listQ A x (k :: rest) = (A k k : ℝ) * x k ^ 2 +
      2 * x k * (rest.map fun j => (A k j : ℝ) * x j).sum + listQ A x rest := by
  have h₁ : (rest.map fun j => (A k j : ℝ) * x k * x j).sum =
      x k * (rest.map fun j => (A k j : ℝ) * x j).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun j _ => by ring)
  have h₂ : (rest.map fun i => (A i k : ℝ) * x i * x k).sum =
      x k * (rest.map fun j => (A k j : ℝ) * x j).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun j _ => by rw [hsym j k]; ring)
  have h₃ : (rest.map fun i =>
      ((A i k : ℝ) * x i * x k + (rest.map fun j => (A i j : ℝ) * x i * x j).sum)).sum =
      (rest.map fun i => (A i k : ℝ) * x i * x k).sum + listQ A x rest := by
    rw [List.sum_map_add]
    rfl
  simp only [listQ, List.map_cons, List.sum_cons] at h₃ ⊢
  rw [h₃, h₁, h₂]
  ring

theorem list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

theorem listQ_schur (A : Fin n → Fin n → ℚ) (hsym : ∀ i j, A i j = A j i) (x : Fin n → ℝ)
    (k : Fin n) (rest : List (Fin n)) :
    listQ (schur A k) x rest = listQ A x rest -
      (rest.map fun j => (A k j : ℝ) * x j).sum ^ 2 / (A k k : ℝ) := by
  set R := (rest.map fun j => (A k j : ℝ) * x j).sum with hR
  have inner : ∀ i, (rest.map fun j => ((schur A k i j : ℚ) : ℝ) * x i * x j).sum =
      (rest.map fun j => (A i j : ℝ) * x i * x j).sum - (A k i : ℝ) * x i * R / (A k k : ℝ) := by
    intro i
    have e : (rest.map fun j => ((schur A k i j : ℚ) : ℝ) * x i * x j) =
        rest.map fun j => (A i j : ℝ) * x i * x j -
          ((A k i : ℝ) * x i / (A k k : ℝ)) * ((A k j : ℝ) * x j) :=
      List.map_congr_left fun j _ => by
        simp only [schur, Rat.cast_sub, Rat.cast_mul, Rat.cast_div]
        rw [hsym i k]
        ring
    rw [e, list_sum_map_sub, List.sum_map_mul_left, ← hR]
    ring
  simp only [listQ, inner]
  rw [list_sum_map_sub]
  have e : (rest.map fun i => (A k i : ℝ) * x i * R / (A k k : ℝ)).sum = R ^ 2 / (A k k : ℝ) := by
    have e' : (rest.map fun i => (A k i : ℝ) * x i * R / (A k k : ℝ)) =
        rest.map fun i => (R / (A k k : ℝ)) * ((A k i : ℝ) * x i) :=
      List.map_congr_left fun i _ => by ring
    rw [e', List.sum_map_mul_left, ← hR]
    ring
  rw [e]

theorem ldlPos_sound (x : Fin n → ℝ) (l : List (Fin n)) :
    ∀ A : Fin n → Fin n → ℚ, (∀ i j, A i j = A j i) → ldlPos A l = true → 0 ≤ listQ A x l := by
  induction l with
  | nil => intro A _ _; simp [listQ]
  | cons k rest ih =>
      intro A hsym h
      simp only [ldlPos, Bool.and_eq_true, decide_eq_true_eq, readRows_buildRows, freeze_eq] at h
      have hpos : (0 : ℝ) < (A k k : ℝ) := by exact_mod_cast h.1
      have hS : ∀ i j, schur A k i j = schur A k j i := by
        intro i j
        simp only [schur]
        rw [hsym i j, hsym i k, hsym k j]
        ring
      have hrest := ih (schur A k) hS h.2
      rw [listQ_schur A hsym] at hrest
      rw [listQ_cons A hsym]
      set R := (rest.map fun j => (A k j : ℝ) * x j).sum
      have hsq : 0 ≤ (A k k : ℝ) * (x k + R / (A k k : ℝ)) ^ 2 := by positivity
      have e : (A k k : ℝ) * (x k + R / (A k k : ℝ)) ^ 2 =
          (A k k : ℝ) * x k ^ 2 + 2 * x k * R + R ^ 2 / (A k k : ℝ) := by
        field_simp
        ring
      linarith

theorem listQ_finRange (A : Fin n → Fin n → ℚ) (x : Fin n → ℝ) :
    listQ A x (List.finRange n) = ∑ i, ∑ j, (A i j : ℝ) * x i * x j := by
  simp only [listQ, Fin.sum_univ_def]

/-- The midpoint of a matrix entry on a cell. -/
def midEntry (e : MExpr n) (c : Fin n → ℚ) (i j : Fin n) : ℚ := (entry e i j).evalQ c

/-- A radius for a matrix entry on a cell. -/
def devEntry (e : MExpr n) (c r : Fin n → ℚ) (i j : Fin n) : ℚ :=
  max (midEntry e c i j - (entry e i j).lowerB c r) ((entry e i j).upperB c r - midEntry e c i j)

/-- The midpoint matrix with each diagonal lowered by its row's total radius. -/
def shifted (e : MExpr n) (c r : Fin n → ℚ) (i j : Fin n) : ℚ :=
  if i = j then midEntry e c i j - (List.ofFn (devEntry e c r i)).sum else midEntry e c i j

theorem abs_sub_mid_le (e : MExpr n) {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : InBox c r x)
    (i j : Fin n) :
    |(entry e i j).denote x - (midEntry e c i j : ℝ)| ≤ (devEntry e c r i j : ℝ) := by
  have h₁ := (entry e i j).lowerB_le hx
  have h₂ := (entry e i j).le_upperB hx
  have m₁ := le_max_left (midEntry e c i j - (entry e i j).lowerB c r)
    ((entry e i j).upperB c r - midEntry e c i j)
  have m₂ := le_max_right (midEntry e c i j - (entry e i j).lowerB c r)
    ((entry e i j).upperB c r - midEntry e c i j)
  have m₁' : ((midEntry e c i j : ℝ) - ((entry e i j).lowerB c r : ℝ)) ≤
      (devEntry e c r i j : ℝ) := by exact_mod_cast m₁
  have m₂' : (((entry e i j).upperB c r : ℝ) - (midEntry e c i j : ℝ)) ≤
      (devEntry e c r i j : ℝ) := by exact_mod_cast m₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem midEntry_symm (e : MExpr n) (c : Fin n → ℚ) (i j : Fin n) :
    midEntry e c i j = midEntry e c j i := by
  simp [midEntry, entry, MExpr.evalQ, add_comm]

theorem shifted_symm (e : MExpr n) (c r : Fin n → ℚ) (i j : Fin n) :
    shifted e c r i j = shifted e c r j i := by
  by_cases h : i = j
  · subst h
    rfl
  · simp [shifted, h, Ne.symm h, midEntry_symm e c i j]

/-- If the lowered midpoint matrix is positive definite, every matrix in the cell is nonnegative
as a quadratic form. -/
theorem quad_nonneg_of_ldl {e : MExpr n} {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : InBox c r x)
    (h : ldlPos (shifted e c r) (List.finRange n) = true) (u : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, (entry e i j).denote x * u i * u j := by
  have hA := ldlPos_sound u _ _ (shifted_symm e c r) h
  rw [listQ_finRange] at hA
  let N : Fin n → Fin n → ℝ := fun i j => (entry e i j).denote x - (shifted e c r i j : ℝ)
  have hNsym : ∀ i j, N i j = N j i := by
    intro i j
    simp only [N, shifted_symm e c r i j]
    congr 1
    simp only [entry, MExpr.denote]
    ring
  have hdev : ∀ i j, 0 ≤ (devEntry e c r i j : ℝ) := fun i j =>
    (abs_nonneg _).trans (abs_sub_mid_le e hx i j)
  have hNdom : ∀ i, ∑ j, (if j = i then 0 else |N i j|) ≤ N i i := by
    intro i
    have hsum : ((List.ofFn (devEntry e c r i)).sum : ℚ) = ∑ j, devEntry e c r i j := by
      rw [List.sum_ofFn]
    have hsumR : (((List.ofFn (devEntry e c r i)).sum : ℚ) : ℝ) =
        ∑ j, (devEntry e c r i j : ℝ) := by
      rw [hsum]
      push_cast
      rfl
    have hNii : N i i = (entry e i i).denote x - (midEntry e c i i : ℝ) +
        ∑ j, (devEntry e c r i j : ℝ) := by
      simp only [N, shifted, ↓reduceIte, Rat.cast_sub, hsumR]
      ring
    have hoff : ∀ j, (if j = i then (0 : ℝ) else |N i j|) ≤
        (if j = i then 0 else (devEntry e c r i j : ℝ)) := by
      intro j
      by_cases hj : j = i
      · simp [hj]
      · have hne : i ≠ j := Ne.symm hj
        simpa [hj, N, shifted, hne] using abs_sub_mid_le e hx i j
    have hsplit : ∑ j, (devEntry e c r i j : ℝ) =
        (devEntry e c r i i : ℝ) + ∑ j, (if j = i then 0 else (devEntry e c r i j : ℝ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      rw [← Finset.add_sum_erase (a := i) _ (fun j => if j = i then (0 : ℝ) else
        (devEntry e c r i j : ℝ)) (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    have hdiag := (abs_le.mp (abs_sub_mid_le e hx i i)).1
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hoff j
    rw [hNii, hsplit]
    linarith
  have hN := quadForm_nonneg_of_dominant N hNsym hNdom u
  have hadd : ∑ i, ∑ j, (entry e i j).denote x * u i * u j =
      ∑ i, ∑ j, N i j * u i * u j + ∑ i, ∑ j, (shifted e c r i j : ℝ) * u i * u j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [N]; ring
  rw [hadd]
  linarith

/-- A cell passes by diagonal dominance or, failing that, by exact `LDLᵀ`. -/
def cellQuad (e : MExpr n) (c r : Fin n → ℚ) : Bool :=
  (List.finRange n).all (fun i => decide (0 < rowMargin e c r i)) ||
    let S := buildRows (shifted e c r)
    ldlPos (readRows S) (List.finRange n)

/-- Checks `0 ≤ e` on the box of radius `ρ` around `0`. -/
def quadOn (e : MExpr n) (fuel : ℕ) (ρ : Fin n → ℚ) : Bool :=
  decide (e.evalQ (fun _ => 0) = 0) &&
    (List.finRange n).all (fun i => decide ((e.slopeE i).evalQ (fun _ => 0) = 0)) &&
    refine (cellQuad e) (fun _ r => widestAxis r) fuel (fun _ => 0) ρ

theorem quadOn_sound {e : MExpr n} {fuel : ℕ} {ρ : Fin n → ℚ} (h : quadOn e fuel ρ = true)
    {x : Fin n → ℝ} (hx : InBox (fun _ => 0) ρ x) : 0 ≤ e.denote x := by
  simp only [quadOn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_true_left] at h
  obtain ⟨⟨h0, hs⟩, hr⟩ := h
  have hq : 0 ≤ ∑ i, ∑ j, (entry e i j).denote x * x i * x j := by
    refine refine_sound
      (P := fun y => 0 ≤ ∑ i, ∑ j, (entry e i j).denote y * x i * x j) ?_ hr hx
    intro c r ht y hy
    simp only [cellQuad, Bool.or_eq_true] at ht
    rcases ht with hd | hl
    · simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_true_left] at hd
      refine quadForm_nonneg_of_dominant (fun i j => (entry e i j).denote y) ?_
        (fun i => dominant_of_rowMargin hy (hd i)) x
      intro i j
      simp only [entry, MExpr.denote]
      ring
    · simp only [readRows_buildRows, freeze_eq] at hl
      exact quad_nonneg_of_ldl hy hl x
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

/-- `-(V̇ + α V)`. -/
def decayGap (V : MExpr n) (f : Fin n → MExpr n) (α : ℚ) : MExpr n :=
  .sub (.const 0) (.add (MExpr.vdot V f) (.mul (.const α) V))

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
  let w : ℝ → ℝ := fun t => (MExpr.vdot V f).denote (z t)
  have hVd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => V.denote (z s)) (w t) t := by
    intro t ht
    have h := V.hasDerivAt_comp (hd t ht)
    simpa only [w, MExpr.denote_vdot] using h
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

end Smooth.Dynamics.LyapunovN
