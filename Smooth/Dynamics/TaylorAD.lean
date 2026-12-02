module

public import Smooth.Dynamics.Dyadic

@[expose] public section

/-!
# Compiled Dyadic Expressions and Reverse-Order AD Taylor Jets (`Smooth.Dynamics.TaylorAD`)

Compiled dyadic polynomial expressions (`ZExpr`), normalized Lie-Taylor coefficients and Leibniz
rule, and generic reverse-order AD jet evaluation (`JetEval`) instantiated for `BallZ` and `Aff`.
-/

namespace Smooth.Dynamics.Zonotope

open Set Smooth.Multi Smooth.Dynamics.Flow
open scoped Nat
open FloatLib.Numerics.Kernel
open FloatLib.Numerics.Interval.BinaryGrid

/-! ### Compiled dyadic expressions (`ZExpr`) and AD Taylor jets -/

/-- A polynomial expression with pre-enclosed dyadic `BallZ` constants (zero `ℚ` during stepping). -/
inductive ZExpr (n : ℕ) where
  | const (b : BallZ)
  | var (i : Fin n)
  | add (a b : ZExpr n)
  | sub (a b : ZExpr n)
  | mul (a b : ZExpr n)

/-- Compile an `MExpr` to a `ZExpr` on grid `p` once before stepping. -/
def compileExpr {n : ℕ} (p : ℕ) : MExpr n → ZExpr n
  | .const q => .const (BallZ.ofRat p q)
  | .var i => .var i
  | .add a b => .add (compileExpr p a) (compileExpr p b)
  | .sub a b => .sub (compileExpr p a) (compileExpr p b)
  | .mul a b => .mul (compileExpr p a) (compileExpr p b)

/-- Evaluate a `ZExpr` on a box `X : List BallZ`. -/
def evalBall {n : ℕ} (p : ℕ) (X : List BallZ) : ZExpr n → BallZ
  | .const b => b
  | .var i => X.getD i BallZ.zero
  | .add a b => (evalBall p X a).add (evalBall p X b)
  | .sub a b => (evalBall p X a).sub (evalBall p X b)
  | .mul a b => (evalBall p X a).mul p (evalBall p X b)

theorem evalBall_sound {n : ℕ} (p : ℕ) (e : MExpr n) {X : List BallZ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, (X.getD i BallZ.zero).Mem p (x i)) :
    (evalBall p X (compileExpr p e)).Mem p (e.denote x) := by
  induction e with
  | const q => exact BallZ.mem_ofRat p q
  | var i => exact hx i
  | add a b iha ihb => exact BallZ.mem_add iha ihb
  | sub a b iha ihb => exact BallZ.mem_sub iha ihb
  | mul a b iha ihb => exact BallZ.mem_mul iha ihb

/-! ### Normalized Lie-Taylor coefficients and Leibniz rule -/

/-- Normalized `k`-th Lie-Taylor coefficient `(lieN f k e).denote x / k!`. -/
noncomputable def lieCoeff {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (e : MExpr n)
    (x : Fin n → ℝ) : ℝ :=
  (lieN f k e).denote x / (k ! : ℝ)

theorem lieCoeff_zero {n : ℕ} (f : Fin n → MExpr n) (e : MExpr n) (x : Fin n → ℝ) :
    lieCoeff f 0 e x = e.denote x := by
  simp [lieCoeff, lieN]

/-- Helper: `lie f e` denotes the directional derivative along `field f`, proved via the linear
    probe `s ↦ x + s • field f x`. -/
private theorem denote_lie_of_probe {n : ℕ} (f : Fin n → MExpr n) (e : MExpr n) (x : Fin n → ℝ)
    {v : ℝ}
    (hv : ∀ (z : ℝ → Fin n → ℝ), z 0 = x →
      (∀ j, HasDerivAt (fun s => z s j) ((f j).denote x) 0) →
      HasDerivAt (fun s => e.denote (z s)) v 0) :
    (lie f e).denote x = v := by
  let z : ℝ → Fin n → ℝ := fun s j => x j + s * field f x j
  have h0 : z 0 = x := by funext j; simp [z]
  have hz : ∀ j, HasDerivAt (fun s => z s j) ((f j).denote (z 0)) 0 := by
    intro j
    rw [h0]
    simpa [z, field] using ((hasDerivAt_id (0 : ℝ)).mul_const (field f x j)).const_add (x j)
  have h1 := hasDerivAt_lie f e hz
  have h2 := hv z h0 (by simpa [h0] using hz)
  rw [h0] at h1
  exact h1.unique h2

private theorem denote_lie_const {n : ℕ} (f : Fin n → MExpr n) (q : ℚ) (x : Fin n → ℝ) :
    (lie f (.const q)).denote x = 0 :=
  denote_lie_of_probe f (.const q) x fun _ _ _ => by
    simpa [MExpr.denote] using hasDerivAt_const (0 : ℝ) (q : ℝ)

private theorem denote_lie_var {n : ℕ} (f : Fin n → MExpr n) (i : Fin n) (x : Fin n → ℝ) :
    (lie f (.var i)).denote x = (f i).denote x :=
  denote_lie_of_probe f (.var i) x fun _ _ hz => hz i

private theorem denote_lie_congr {n : ℕ} (f : Fin n → MExpr n) {a b : MExpr n}
    (h : ∀ y, a.denote y = b.denote y) (x : Fin n → ℝ) :
    (lie f a).denote x = (lie f b).denote x := by
  rw [denote_lie_eq, denote_lie_eq]
  exact lieT_congr _ (fun y => by simp [MExpr.termsVal_toTerms, h y]) x

private theorem denote_lieN_congr {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) {a b : MExpr n}
    (h : ∀ y, a.denote y = b.denote y) (x : Fin n → ℝ) :
    (lieN f k a).denote x = (lieN f k b).denote x := by
  induction k generalizing a b with
  | zero => exact h x
  | succ k ih => exact ih (fun y => denote_lie_congr f h y)

private theorem denote_lie_add {n : ℕ} (f : Fin n → MExpr n) (a b : MExpr n) (x : Fin n → ℝ) :
    (lie f (.add a b)).denote x = (lie f a).denote x + (lie f b).denote x :=
  denote_lie_of_probe f (.add a b) x fun z h0 hz => by
    have hz' : ∀ j, HasDerivAt (fun s => z s j) ((f j).denote (z 0)) 0 := by simpa [h0] using hz
    simpa [MExpr.denote, h0] using (hasDerivAt_lie f a hz').fun_add (hasDerivAt_lie f b hz')

private theorem denote_lie_sub {n : ℕ} (f : Fin n → MExpr n) (a b : MExpr n) (x : Fin n → ℝ) :
    (lie f (.sub a b)).denote x = (lie f a).denote x - (lie f b).denote x :=
  denote_lie_of_probe f (.sub a b) x fun z h0 hz => by
    have hz' : ∀ j, HasDerivAt (fun s => z s j) ((f j).denote (z 0)) 0 := by simpa [h0] using hz
    simpa [MExpr.denote, h0] using (hasDerivAt_lie f a hz').fun_sub (hasDerivAt_lie f b hz')

private theorem denote_lie_mul {n : ℕ} (f : Fin n → MExpr n) (a b : MExpr n) (x : Fin n → ℝ) :
    (lie f (.mul a b)).denote x =
      (lie f a).denote x * b.denote x + a.denote x * (lie f b).denote x :=
  denote_lie_of_probe f (.mul a b) x fun z h0 hz => by
    have hz' : ∀ j, HasDerivAt (fun s => z s j) ((f j).denote (z 0)) 0 := by simpa [h0] using hz
    simpa [MExpr.denote, h0] using (hasDerivAt_lie f a hz').fun_mul (hasDerivAt_lie f b hz')

theorem lieCoeff_const {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (q : ℚ) (x : Fin n → ℝ) :
    lieCoeff f k (.const q) x = if k = 0 then (q : ℝ) else 0 := by
  cases k with
  | zero => simp [lieCoeff, lieN, MExpr.denote]
  | succ k =>
      simp only [lieCoeff, lieN, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hz : ∀ m y, (lieN f m (.const 0)).denote y = 0 := by
        intro m
        induction m with
        | zero => intro y; simp [lieN, MExpr.denote]
        | succ m ih =>
            intro y
            have hc := denote_lieN_congr f m (a := lie f (.const 0)) (b := .const 0)
              (fun z => by simp [denote_lie_const, MExpr.denote]) y
            rw [lieN, hc, ih y]
      have h0 : (lieN f k (lie f (.const q))).denote x = (lieN f k (.const 0)).denote x :=
        denote_lieN_congr f k (fun y => by simp [denote_lie_const, MExpr.denote]) x
      rw [h0, hz, zero_div]

theorem lieCoeff_var_succ {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    lieCoeff f (k + 1) (.var i) x = lieCoeff f k (f i) x / ((k + 1 : ℕ) : ℝ) := by
  unfold lieCoeff
  have hc : (lieN f (k + 1) (.var i)).denote x = (lieN f k (f i)).denote x := by
    rw [lieN]
    exact denote_lieN_congr f k (denote_lie_var f i) x
  rw [hc, Nat.factorial_succ, Nat.cast_mul, div_div, mul_comm]

theorem lieCoeff_add {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (a b : MExpr n) (x : Fin n → ℝ) :
    lieCoeff f k (.add a b) x = lieCoeff f k a x + lieCoeff f k b x := by
  unfold lieCoeff
  rw [← add_div]
  congr 1
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
      rw [lieN, denote_lieN_congr f k (b := .add (lie f a) (lie f b))
        (fun y => denote_lie_add f a b y) x, ih]
      rfl

theorem lieCoeff_sub {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (a b : MExpr n) (x : Fin n → ℝ) :
    lieCoeff f k (.sub a b) x = lieCoeff f k a x - lieCoeff f k b x := by
  unfold lieCoeff
  rw [← sub_div]
  congr 1
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
      rw [lieN, denote_lieN_congr f k (b := .sub (lie f a) (lie f b))
        (fun y => denote_lie_sub f a b y) x, ih]
      rfl

private theorem denote_lieN_mul {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (a b : MExpr n)
    (x : Fin n → ℝ) :
    (lieN f k (.mul a b)).denote x =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (lieN f j a).denote x * (lieN f (k - j) b).denote x := by
  induction k generalizing a b with
  | zero => simp [lieN, MExpr.denote]
  | succ k ih =>
      have hstep : (lieN f (k + 1) (.mul a b)).denote x =
          (lieN f k (.add (.mul (lie f a) b) (.mul a (lie f b)))).denote x := by
        rw [lieN]
        exact denote_lieN_congr f k (fun y => by simp [denote_lie_mul, MExpr.denote]) x
      have hadd : (lieN f k (.add (.mul (lie f a) b) (.mul a (lie f b)))).denote x =
          (lieN f k (.mul (lie f a) b)).denote x + (lieN f k (.mul a (lie f b))).denote x := by
        have h := lieCoeff_add f k (.mul (lie f a) b) (.mul a (lie f b)) x
        unfold lieCoeff at h
        have hne : (k ! : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
        field_simp [hne] at h
        linarith
      rw [hstep, hadd, ih (lie f a) b, ih a (lie f b)]
      -- Pascal's identity on the RHS
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, lieN]
      have hsplit : ∑ j ∈ Finset.range (k + 1),
            (((k + 1).choose (j + 1) : ℕ) : ℝ) * (lieN f j (lie f a)).denote x *
              (lieN f (k - j) b).denote x =
          (∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℕ) : ℝ) * (lieN f j (lie f a)).denote x *
              (lieN f (k - j) b).denote x) +
          ∑ j ∈ Finset.range (k + 1),
            ((k.choose (j + 1) : ℕ) : ℝ) * (lieN f j (lie f a)).denote x *
              (lieN f (k - j) b).denote x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      have hsub : ∀ j ∈ Finset.range (k + 1), k + 1 - (j + 1) = k - j := fun _ _ => by omega
      have hcongr : ∑ j ∈ Finset.range (k + 1),
            (((k + 1).choose (j + 1) : ℕ) : ℝ) * (lieN f j (lie f a)).denote x *
              (lieN f (k + 1 - (j + 1)) b).denote x =
          ∑ j ∈ Finset.range (k + 1),
            (((k + 1).choose (j + 1) : ℕ) : ℝ) * (lieN f j (lie f a)).denote x *
              (lieN f (k - j) b).denote x := by
        refine Finset.sum_congr rfl fun j hj => by rw [hsub j hj]
      rw [hcongr, hsplit]
      have hsecond : ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℕ) : ℝ) * (lieN f j a).denote x *
              (lieN f (k - j) (lie f b)).denote x =
          (∑ j ∈ Finset.range (k + 1),
            ((k.choose (j + 1) : ℕ) : ℝ) * (lieN f j (lie f a)).denote x *
              (lieN f (k - j) b).denote x) +
          a.denote x * (lieN f k (lie f b)).denote x := by
        rw [Finset.sum_range_succ' (fun j => ((k.choose j : ℕ) : ℝ) * (lieN f j a).denote x *
              (lieN f (k - j) (lie f b)).denote x)]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, lieN]
        rw [Finset.sum_range_succ (fun j => ((k.choose (j + 1) : ℕ) : ℝ) *
              (lieN f j (lie f a)).denote x * (lieN f (k - j) b).denote x)]
        simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero, zero_mul, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have h1 : k - (j + 1) + 1 = k - j := by omega
        have h2 : (lieN f (k - (j + 1)) (lie f b)).denote x = (lieN f (k - j) b).denote x := by
          rw [← h1]; rfl
        rw [h2]
      linarith

theorem lieCoeff_mul {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (a b : MExpr n) (x : Fin n → ℝ) :
    lieCoeff f k (.mul a b) x =
      ∑ j ∈ Finset.range (k + 1), lieCoeff f j a x * lieCoeff f (k - j) b x := by
  unfold lieCoeff
  rw [denote_lieN_mul, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (k.choose j : ℝ) * (j ! : ℝ) * ((k - j)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hfj : (j ! : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hfkj : ((k - j)! : ℝ) ≠ 0 := by exact_mod_cast (k - j).factorial_ne_zero
  have hfk : (k ! : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [← div_eq_mul_inv]
  field_simp [hfj, hfkj, hfk]
  linear_combination ((lieN f j a).denote x * (lieN f (k - j) b).denote x) * hchoose

/-! ### Generic Reverse-Order AD Jet Evaluation (instantiated for `BallZ` and `Aff`) -/

section JetEval

variable {α : Type}

/-- Tail-recursive dot product `acc + ∑_{j} xs[j] * ys[j]` (stops at the shorter list). -/
def zipCauchy (add mul : α → α → α) : List α → List α → α → α
  | [], _, acc => acc
  | _, [], acc => acc
  | x :: xs, y :: ys, acc => zipCauchy add mul xs ys (add acc (mul x y))

/-- Evaluate orders `k, k-1, ..., 0` of a `ZExpr` into a reverse-ordered list of length `k + 1`. -/
def evalJetRevList {n : ℕ} (zero : α) (ofBall : BallZ → α)
    (add sub mul : α → α → α) (mulBall : BallZ → α → α)
    (Xrev : List (List α)) (k : ℕ) : ZExpr n → List α
  | .const b => List.replicate k zero ++ [ofBall b]
  | .var i => Xrev.getD i.val []
  | .add a b => List.zipWith add (evalJetRevList zero ofBall add sub mul mulBall Xrev k a)
      (evalJetRevList zero ofBall add sub mul mulBall Xrev k b)
  | .sub a b => List.zipWith sub (evalJetRevList zero ofBall add sub mul mulBall Xrev k a)
      (evalJetRevList zero ofBall add sub mul mulBall Xrev k b)
  | .mul (.const b) e =>
      (evalJetRevList zero ofBall add sub mul mulBall Xrev k e).map (mulBall b)
  | .mul e (.const b) =>
      (evalJetRevList zero ofBall add sub mul mulBall Xrev k e).map (mulBall b)
  | .mul a b =>
      let jaRev := evalJetRevList zero ofBall add sub mul mulBall Xrev k a
      let jbFwd := (evalJetRevList zero ofBall add sub mul mulBall Xrev k b).reverse
      let rec go : List α → List α → List α
        | [], _ => []
        | xs@(_ :: tail), ys => zipCauchy add mul xs ys zero :: go tail ys
      go jaRev jbFwd

/-- Evaluate just order `k` of a `ZExpr` from reverse-ordered state jet `Xrev` (head = order `k`). -/
def evalJetRevAt {n : ℕ} (zero : α) (ofBall : BallZ → α)
    (add sub mul : α → α → α) (mulBall : BallZ → α → α)
    (Xrev : List (List α)) (k : ℕ) : ZExpr n → α
  | .const b => match k with | 0 => ofBall b | _ + 1 => zero
  | .var i => (Xrev.getD i.val []).headD zero
  | .add a b => add (evalJetRevAt zero ofBall add sub mul mulBall Xrev k a)
      (evalJetRevAt zero ofBall add sub mul mulBall Xrev k b)
  | .sub a b => sub (evalJetRevAt zero ofBall add sub mul mulBall Xrev k a)
      (evalJetRevAt zero ofBall add sub mul mulBall Xrev k b)
  | .mul (.const b) e => mulBall b (evalJetRevAt zero ofBall add sub mul mulBall Xrev k e)
  | .mul e (.const b) => mulBall b (evalJetRevAt zero ofBall add sub mul mulBall Xrev k e)
  | .mul a b =>
      let jaRev := evalJetRevList zero ofBall add sub mul mulBall Xrev k a
      let jbFwd := (evalJetRevList zero ofBall add sub mul mulBall Xrev k b).reverse
      zipCauchy add mul jaRev jbFwd zero

/-- Build orders `order, ..., 0` of the ODE Taylor jet for `fList`, returning `List (List α)` of
length `n`, where row `i` is reverse-ordered `[x_i[order], ..., x_i[0]]`. -/
def buildJetRev {n : ℕ} (zero : α) (ofBall : BallZ → α)
    (add sub mul : α → α → α) (mulBall : BallZ → α → α) (divNat : α → ℕ → α)
    (fList : List (ZExpr n)) (init : List α) (order : ℕ) : List (List α) :=
  let rec go (k : ℕ) (rem : ℕ) (Xrev : List (List α)) : List (List α) :=
    match rem with
    | 0 => Xrev
    | r + 1 =>
        let next := fList.map fun fi =>
          divNat (evalJetRevAt zero ofBall add sub mul mulBall Xrev k fi) (k + 1)
        go (k + 1) r (List.zipWith List.cons next Xrev)
  go 0 order (init.map fun v => [v])

/-! ### Generic soundness of `zipCauchy`, `evalJetRevList`, `evalJetRevAt`, `buildJetRev` -/

theorem zipCauchy_sound {P : α → ℝ → Prop} {add mul : α → α → α}
    (hadd : ∀ {a b u v}, P a u → P b v → P (add a b) (u + v))
    (hmul : ∀ {a b u v}, P a u → P b v → P (mul a b) (u * v))
    {xs ys : List α} {fa fb : ℕ → ℝ} {acc : α} {v : ℝ}
    (hlen : xs.length ≤ ys.length) (hacc : P acc v)
    (hxs : ∀ (j : ℕ) (hj : j < xs.length), P xs[j] (fa j))
    (hys : ∀ (j : ℕ) (hj : j < xs.length), P ys[j] (fb j)) :
    P (zipCauchy add mul xs ys acc) (v + ∑ j ∈ Finset.range xs.length, fa j * fb j) := by
  induction xs generalizing ys acc v fa fb with
  | nil => simpa [zipCauchy] using hacc
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [zipCauchy, List.length_cons] at hlen ⊢
          have h0 : P (mul x y) (fa 0 * fb 0) :=
            hmul (hxs 0 (Nat.zero_lt_succ _)) (hys 0 (Nat.zero_lt_succ _))
          have hstep := ih (fa := fun j => fa (j + 1)) (fb := fun j => fb (j + 1))
            (Nat.le_of_succ_le_succ hlen) (hadd hacc h0)
            (fun j hj => hxs (j + 1) (Nat.succ_lt_succ hj))
            (fun j hj => hys (j + 1) (Nat.succ_lt_succ hj))
          have heq : v + fa 0 * fb 0 + ∑ j ∈ Finset.range xs.length, fa (j + 1) * fb (j + 1) =
              v + ∑ j ∈ Finset.range (xs.length + 1), fa j * fb j := by
            rw [Finset.sum_range_succ' (fun j => fa j * fb j) xs.length]
            ring
          rwa [heq] at hstep

private theorem sum_range_cauchy_rev (m : ℕ) (fa fb : ℕ → ℝ) :
    (∑ j ∈ Finset.range (m + 1), fa (m - j) * fb j) =
      ∑ j ∈ Finset.range (m + 1), fa j * fb (m - j) := by
  have h := Finset.sum_range_reflect (fun j => fa j * fb (m - j)) (m + 1)
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have e1 : m + 1 - 1 - j = m - j := by omega
  have e2 : m - (m - j) = j := by omega
  rw [e1, e2]

private theorem evalJetRevList_go_len {add mul : α → α → α} {zero : α} (xs ys : List α) :
    (evalJetRevList.go zero add mul xs ys).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [evalJetRevList.go, ih]

private theorem evalJetRevList_go_get {add mul : α → α → α} {zero : α}
    (xs ys : List α) {t : ℕ} (ht : t < xs.length) :
    (evalJetRevList.go zero add mul xs ys).getD t zero =
      zipCauchy add mul (xs.drop t) ys zero := by
  induction xs generalizing t with
  | nil => simp at ht
  | cons x xs ih =>
      cases t with
      | zero => simp [evalJetRevList.go]
      | succ t =>
          simp only [evalJetRevList.go, List.getD_cons_succ, List.drop_succ_cons]
          exact ih (Nat.lt_of_succ_lt_succ ht)

theorem evalJetRevList_length {n : ℕ} (zero : α) (ofBall : BallZ → α)
    (add sub mul : α → α → α) (mulBall : BallZ → α → α)
    {Xrev : List (List α)} {k : ℕ} (hX : ∀ i : Fin n, (Xrev.getD i.val []).length = k + 1)
    (e : ZExpr n) :
    (evalJetRevList zero ofBall add sub mul mulBall Xrev k e).length = k + 1 := by
  induction e with
  | const b => simp [evalJetRevList]
  | var i => exact hX i
  | add a b iha ihb => simp [evalJetRevList, iha, ihb]
  | sub a b iha ihb => simp [evalJetRevList, iha, ihb]
  | mul a b iha ihb =>
      cases a with
      | const _ => simpa [evalJetRevList] using ihb
      | _ =>
          cases b with
          | const _ => simpa [evalJetRevList] using iha
          | _ =>
              simp only [evalJetRevList, evalJetRevList_go_len]
              exact iha

private theorem getD_zipWith_eq {f : α → α → α} {a b : List α} {m : ℕ} {z : α}
    (ha : m < a.length) (hb : m < b.length) :
    (List.zipWith f a b).getD m z = f (a.getD m z) (b.getD m z) := by
  simp [List.getD_eq_getElem?_getD, ha, hb]

theorem evalJetRevList_sound {n : ℕ} {p : ℕ} {P : α → ℝ → Prop}
    {zero : α} {ofBall : BallZ → α} {add sub mul : α → α → α} {mulBall : BallZ → α → α}
    (hzero : P zero 0)
    (hofBall : ∀ {b v}, b.Mem p v → P (ofBall b) v)
    (hadd : ∀ {a b u v}, P a u → P b v → P (add a b) (u + v))
    (hsub : ∀ {a b u v}, P a u → P b v → P (sub a b) (u - v))
    (hmul : ∀ {a b u v}, P a u → P b v → P (mul a b) (u * v))
    (hmulBall : ∀ {b a u v}, b.Mem p u → P a v → P (mulBall b a) (u * v))
    (f : Fin n → MExpr n) {Xrev : List (List α)} {k : ℕ} {x : Fin n → ℝ}
    (hXlen : ∀ i : Fin n, (Xrev.getD i.val []).length = k + 1)
    (hX : ∀ (i : Fin n) (j : ℕ), j ≤ k →
      P ((Xrev.getD i.val []).getD j zero) (lieCoeff f (k - j) (.var i) x))
    (e : MExpr n) :
    ∀ j ≤ k, P ((evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p e)).getD j zero)
      (lieCoeff f (k - j) e x) := by
  induction e with
  | const q =>
      intro j hj
      simp only [compileExpr, evalJetRevList]
      by_cases hjk : j < k
      · have hne : k - j ≠ 0 := by omega
        have hget : (List.replicate k zero ++ [ofBall (BallZ.ofRat p q)]).getD j zero = zero := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hjk])]
          simp [hjk]
        rw [hget, lieCoeff_const]
        simpa [hne] using hzero
      · have hjeq : j = k := by omega
        subst j
        have hget : (List.replicate k zero ++ [ofBall (BallZ.ofRat p q)]).getD k zero =
            ofBall (BallZ.ofRat p q) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
          simp
        rw [hget, Nat.sub_self, lieCoeff_const]
        simpa using hofBall (BallZ.mem_ofRat p q)
  | var i =>
      intro j hj
      exact hX i j hj
  | add a b iha ihb =>
      intro j hj
      simp only [compileExpr, evalJetRevList, lieCoeff_add]
      have hla := evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p a)
      have hlb := evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p b)
      rw [getD_zipWith_eq (by omega) (by omega)]
      exact hadd (iha j hj) (ihb j hj)
  | sub a b iha ihb =>
      intro j hj
      simp only [compileExpr, evalJetRevList, lieCoeff_sub]
      have hla := evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p a)
      have hlb := evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p b)
      rw [getD_zipWith_eq (by omega) (by omega)]
      exact hsub (iha j hj) (ihb j hj)
  | mul a b iha ihb =>
      intro j hj
      rw [lieCoeff_mul]
      set m := k - j
      have hmulConstL : ∀ q,
          (∑ i ∈ Finset.range (m + 1), lieCoeff f i (.const q) x * lieCoeff f (m - i) b x) =
            (q : ℝ) * lieCoeff f m b x := by
        intro q
        rw [Finset.sum_eq_single 0]
        · simp [lieCoeff_const]
        · intro i _ hi; simp [lieCoeff_const, hi]
        · simp
      have hmulConstR : ∀ (e : MExpr n) (q : ℚ),
          (∑ i ∈ Finset.range (m + 1), lieCoeff f i e x * lieCoeff f (m - i) (.const q) x) =
            (q : ℝ) * lieCoeff f m e x := by
        intro e q
        rw [Finset.sum_eq_single m]
        · simp [lieCoeff_const, mul_comm]
        · intro i hi hne
          have him : m - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
          simp [lieCoeff_const, him]
        · simp
      have hcaseConstR : ∀ (a' : MExpr n) (q : ℚ),
          (∀ j ≤ k, P ((evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a')).getD j zero)
            (lieCoeff f (k - j) a' x)) →
          P (((evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a')).map
            (mulBall (BallZ.ofRat p q))).getD j zero)
            ((q : ℝ) * lieCoeff f m a' x) := by
        intro a' q iha'
        have hla := evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p a')
        have hlt : j < (evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a')).length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
        have haj := iha' j hj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at haj
        exact hmulBall (BallZ.mem_ofRat p q) haj
      have hcaseGen : ∀ (a' b' : MExpr n),
          (∀ j ≤ k, P ((evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a')).getD j zero)
            (lieCoeff f (k - j) a' x)) →
          (∀ j ≤ k, P ((evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p b')).getD j zero)
            (lieCoeff f (k - j) b' x)) →
          P ((evalJetRevList.go zero add mul
              (evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a'))
              (evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p b')).reverse).getD j zero)
            (∑ i ∈ Finset.range (m + 1), lieCoeff f i a' x * lieCoeff f (m - i) b' x) := by
        intro a' b' iha' ihb'
        set ja := evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a')
        set jb := evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p b')
        have hla : ja.length = k + 1 :=
          evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p a')
        have hlb : jb.length = k + 1 :=
          evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p b')
        rw [evalJetRevList_go_get ja jb.reverse (by omega)]
        have hdropLen : (ja.drop j).length = m + 1 := by simp [hla, m]; omega
        have hrevLen : jb.reverse.length = k + 1 := by simp [hlb]
        have hz := zipCauchy_sound hadd hmul (xs := ja.drop j) (ys := jb.reverse)
          (fa := fun t => lieCoeff f (m - t) a' x) (fb := fun t => lieCoeff f t b' x)
          (by omega) hzero
          (fun t ht => by
            have ht' : t < m + 1 := by omega
            have hidx : j + t < ja.length := by omega
            have hmem := iha' (j + t) (by omega)
            have hget : (ja.drop j)[t] = ja.getD (j + t) zero := by
              simp [List.getD_eq_getElem?_getD, hidx]
            rw [hget]
            have heq : k - (j + t) = m - t := by omega
            rwa [heq] at hmem)
          (fun t ht => by
            have ht' : t < m + 1 := by omega
            have hlt : t < jb.length := by omega
            have hidx : k - t < jb.length := by omega
            have hmem := ihb' (k - t) (by omega)
            have hget : jb.reverse[t]'(by omega) = jb.getD (k - t) zero := by
              rw [List.getElem_reverse]
              have e : jb.length - 1 - t = k - t := by omega
              simp [List.getD_eq_getElem?_getD, e, hidx]
            rw [hget]
            have heq : k - (k - t) = t := by omega
            rwa [heq] at hmem)
        rw [hdropLen, zero_add,
          sum_range_cauchy_rev m (fun t => lieCoeff f t a' x) (fun t => lieCoeff f t b' x)] at hz
        exact hz
      cases a with
      | const q =>
          simp only [compileExpr, evalJetRevList]
          have hlb := evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p b)
          have hlt : j < (evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p b)).length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
          rw [hmulConstL q]
          have hbj := ihb j hj
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hbj
          exact hmulBall (BallZ.mem_ofRat p q) hbj
      | var _ | add _ _ | sub _ _ | mul _ _ =>
          cases b with
          | const q => rw [hmulConstR _ q]; exact hcaseConstR _ q iha
          | var _ | add _ _ | sub _ _ | mul _ _ => exact hcaseGen _ _ iha ihb

theorem evalJetRevAt_sound {n : ℕ} {p : ℕ} {P : α → ℝ → Prop}
    {zero : α} {ofBall : BallZ → α} {add sub mul : α → α → α} {mulBall : BallZ → α → α}
    (hzero : P zero 0)
    (hofBall : ∀ {b v}, b.Mem p v → P (ofBall b) v)
    (hadd : ∀ {a b u v}, P a u → P b v → P (add a b) (u + v))
    (hsub : ∀ {a b u v}, P a u → P b v → P (sub a b) (u - v))
    (hmul : ∀ {a b u v}, P a u → P b v → P (mul a b) (u * v))
    (hmulBall : ∀ {b a u v}, b.Mem p u → P a v → P (mulBall b a) (u * v))
    (f : Fin n → MExpr n) {Xrev : List (List α)} {k : ℕ} {x : Fin n → ℝ}
    (hXlen : ∀ i : Fin n, (Xrev.getD i.val []).length = k + 1)
    (hX : ∀ (i : Fin n) (j : ℕ), j ≤ k →
      P ((Xrev.getD i.val []).getD j zero) (lieCoeff f (k - j) (.var i) x))
    (e : MExpr n) :
    P (evalJetRevAt zero ofBall add sub mul mulBall Xrev k (compileExpr p e)) (lieCoeff f k e x) := by
  induction e with
  | const q =>
      cases k with
      | zero =>
          simp only [compileExpr, evalJetRevAt, lieCoeff_const, ↓reduceIte]
          exact hofBall (BallZ.mem_ofRat p q)
      | succ k =>
          simpa [compileExpr, evalJetRevAt, lieCoeff_const] using hzero
  | var i =>
      have h0 := hX i 0 (Nat.zero_le k)
      have hhd : (Xrev.getD i.val []).headD zero = (Xrev.getD i.val []).getD 0 zero := by
        cases Xrev.getD i.val [] <;> rfl
      rw [compileExpr, evalJetRevAt, hhd]
      simpa using h0
  | add a b iha ihb =>
      rw [lieCoeff_add]
      exact hadd iha ihb
  | sub a b iha ihb =>
      rw [lieCoeff_sub]
      exact hsub iha ihb
  | mul a b iha ihb =>
      rw [lieCoeff_mul]
      have hmulConstL : ∀ q,
          (∑ i ∈ Finset.range (k + 1), lieCoeff f i (.const q) x * lieCoeff f (k - i) b x) =
            (q : ℝ) * lieCoeff f k b x := by
        intro q
        rw [Finset.sum_eq_single 0]
        · simp [lieCoeff_const]
        · intro i _ hi; simp [lieCoeff_const, hi]
        · simp
      have hmulConstR : ∀ (e : MExpr n) (q : ℚ),
          (∑ i ∈ Finset.range (k + 1), lieCoeff f i e x * lieCoeff f (k - i) (.const q) x) =
            (q : ℝ) * lieCoeff f k e x := by
        intro e q
        rw [Finset.sum_eq_single k]
        · simp [lieCoeff_const, mul_comm]
        · intro i hi hne
          have hik : k - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
          simp [lieCoeff_const, hik]
        · simp
      have hcaseGen : ∀ (a' b' : MExpr n),
          P (zipCauchy add mul
              (evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a'))
              (evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p b')).reverse
              zero)
            (∑ i ∈ Finset.range (k + 1), lieCoeff f i a' x * lieCoeff f (k - i) b' x) := by
        intro a' b'
        set ja := evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a')
        set jb := evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p b')
        have hla : ja.length = k + 1 :=
          evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p a')
        have hlb : jb.length = k + 1 :=
          evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p b')
        have haS := evalJetRevList_sound hzero hofBall hadd hsub hmul hmulBall f hXlen hX a'
        have hbS := evalJetRevList_sound hzero hofBall hadd hsub hmul hmulBall f hXlen hX b'
        have hz := zipCauchy_sound hadd hmul (xs := ja) (ys := jb.reverse)
          (fa := fun t => lieCoeff f (k - t) a' x) (fb := fun t => lieCoeff f t b' x)
          (by simp [hla, hlb]) hzero
          (fun t ht => by
            have hmem := haS t (by omega)
            have hget : ja[t] = ja.getD t zero := by simp [List.getD_eq_getElem?_getD, ht]
            rwa [hget])
          (fun t ht => by
            have hlt : t < jb.length := by omega
            have hidx : k - t < jb.length := by omega
            have hmem := hbS (k - t) (by omega)
            have hget : jb.reverse[t]'(by simp [hlb]; omega) = jb.getD (k - t) zero := by
              rw [List.getElem_reverse]
              have e : jb.length - 1 - t = k - t := by omega
              simp [List.getD_eq_getElem?_getD, e, hidx]
            rw [hget]
            have heq : k - (k - t) = t := by omega
            rwa [heq] at hmem)
        rw [hla, zero_add,
          sum_range_cauchy_rev k (fun t => lieCoeff f t a' x) (fun t => lieCoeff f t b' x)] at hz
        exact hz
      cases a with
      | const q =>
          simp only [compileExpr, evalJetRevAt]
          rw [hmulConstL q]
          exact hmulBall (BallZ.mem_ofRat p q) ihb
      | var _ | add _ _ | sub _ _ | mul _ _ =>
          cases b with
          | const q =>
              simp only [compileExpr, evalJetRevAt]
              rw [hmulConstR _ q]
              exact hmulBall (BallZ.mem_ofRat p q) iha
          | var _ | add _ _ | sub _ _ | mul _ _ =>
              exact hcaseGen _ _

theorem buildJetRev_sound {n : ℕ} {p : ℕ} {P : α → ℝ → Prop}
    {zero : α} {ofBall : BallZ → α} {add sub mul : α → α → α}
    {mulBall : BallZ → α → α} {divNat : α → ℕ → α}
    (hzero : P zero 0)
    (hofBall : ∀ {b v}, b.Mem p v → P (ofBall b) v)
    (hadd : ∀ {a b u v}, P a u → P b v → P (add a b) (u + v))
    (hsub : ∀ {a b u v}, P a u → P b v → P (sub a b) (u - v))
    (hmul : ∀ {a b u v}, P a u → P b v → P (mul a b) (u * v))
    (hmulBall : ∀ {b a u v}, b.Mem p u → P a v → P (mulBall b a) (u * v))
    (hdiv : ∀ {a v k}, 0 < k → P a v → P (divNat a k) (v / (k : ℝ)))
    (f : Fin n → MExpr n) {init : List α} {x : Fin n → ℝ} (hinitLen : init.length = n)
    (hinit : ∀ i : Fin n, P (init.getD i.val zero) (x i)) (order : ℕ) :
    let J := buildJetRev zero ofBall add sub mul mulBall divNat
      (List.ofFn fun i => compileExpr p (f i)) init order
    J.length = n ∧
      (∀ i : Fin n, (J.getD i.val []).length = order + 1) ∧
      (∀ (i : Fin n) (j : ℕ), j ≤ order →
        P ((J.getD i.val []).getD j zero) (lieCoeff f (order - j) (.var i) x)) := by
  unfold buildJetRev
  set fList := List.ofFn fun i : Fin n => compileExpr p (f i)
  have hfLen : fList.length = n := by simp [fList]
  have hfGet : ∀ i : Fin n, fList[i.val]'(by omega) = compileExpr p (f i) := by
    intro i; simp [fList]
  suffices ∀ (rem k : ℕ) (Xrev : List (List α)),
      Xrev.length = n →
      (∀ i : Fin n, (Xrev.getD i.val []).length = k + 1) →
      (∀ (i : Fin n) (j : ℕ), j ≤ k →
        P ((Xrev.getD i.val []).getD j zero) (lieCoeff f (k - j) (.var i) x)) →
      let J := buildJetRev.go zero ofBall add sub mul mulBall divNat fList k rem Xrev
      J.length = n ∧
        (∀ i : Fin n, (J.getD i.val []).length = k + rem + 1) ∧
        (∀ (i : Fin n) (j : ℕ), j ≤ k + rem →
          P ((J.getD i.val []).getD j zero) (lieCoeff f (k + rem - j) (.var i) x)) by
    have h0 := this order 0 (init.map fun v => [v])
      (by simp [hinitLen])
      (fun i => by
        have hi : (i : ℕ) < init.length := hinitLen ▸ i.2
        simp [List.getD_eq_getElem?_getD, hi])
      (fun i j hj => by
        have hj0 : j = 0 := by omega
        subst hj0
        have hi : (i : ℕ) < init.length := hinitLen ▸ i.2
        have hi' := hinit i
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hi'
        simpa [List.getD_eq_getElem?_getD, hi, lieCoeff_zero, MExpr.denote] using hi')
    simpa using h0
  intro rem
  induction rem with
  | zero =>
      intro k Xrev hlen hrow hX
      simpa [buildJetRev.go] using ⟨hlen, hrow, hX⟩
  | succ r ih =>
      intro k Xrev hlen hrow hX
      simp only [buildJetRev.go]
      let next := fList.map fun fi =>
        divNat (evalJetRevAt zero ofBall add sub mul mulBall Xrev k fi) (k + 1)
      let X' := List.zipWith List.cons next Xrev
      have hnextLen : next.length = n := by simp [next, hfLen]
      have hX'len : X'.length = n := by simp [X', hlen, hnextLen]
      have hX'get : ∀ i : Fin n,
          X'.getD i.val [] =
            divNat (evalJetRevAt zero ofBall add sub mul mulBall Xrev k (compileExpr p (f i))) (k + 1) ::
              Xrev.getD i.val [] := by
        intro i
        have hiX : (i : ℕ) < Xrev.length := by rw [hlen]; exact i.2
        have hiN : (i : ℕ) < next.length := by rw [hnextLen]; exact i.2
        have hiF : (i : ℕ) < fList.length := by rw [hfLen]; exact i.2
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        rw [show X'[i.val]? = some (next[i.val] :: Xrev[i.val]) by
          simp only [X', List.getElem?_zipWith, List.getElem?_eq_getElem hiX,
            List.getElem?_eq_getElem hiN]]
        rw [List.getElem?_eq_getElem hiX]
        simp only [Option.getD_some, next, List.getElem_map, hfGet i]
      have hX'row : ∀ i : Fin n, (X'.getD i.val []).length = k + 1 + 1 := by
        intro i
        rw [hX'get i, List.length_cons, hrow i]
      have hX'sound : ∀ (i : Fin n) (j : ℕ), j ≤ k + 1 →
          P ((X'.getD i.val []).getD j zero) (lieCoeff f (k + 1 - j) (.var i) x) := by
        intro i j hj
        rw [hX'get i]
        cases j with
        | zero =>
            simp only [List.getD_cons_zero, Nat.sub_zero, lieCoeff_var_succ]
            exact hdiv (Nat.succ_pos k) (evalJetRevAt_sound hzero hofBall hadd hsub hmul hmulBall
              f hrow hX (f i))
        | succ j =>
            simp only [List.getD_cons_succ, Nat.succ_sub_succ]
            exact hX i j (Nat.le_of_succ_le_succ hj)
      have hres := ih (k + 1) X' hX'len hX'row hX'sound
      have heq : k + 1 + r = k + (r + 1) := by omega
      simpa [heq] using hres

end JetEval


end Smooth.Dynamics.Zonotope
