module

public import Smooth.Dynamics.Attract

@[expose] public section

/-!
# Lohner Enclosures (`Smooth.Dynamics.Lohner`)

A plain box step wraps a rotated or sheared set in an axis-aligned box, and that error compounds.
A Lohner state instead represents the parallelepiped `{m + A w : |w j| ≤ u j}`. After each step
the frame `A` moves with the flow's linearization, so most of the motion changes `A` rather than
`u`.

The new frame `B` and its inverse `C` are computed by untrusted code. The kernel checks only the
exact identity `B * C = 1`, so a bad inverse makes the check fail and cannot make it unsound.
-/

namespace Smooth.Dynamics.Lohner

open Set Smooth.Multi Smooth.Dynamics.Flow Smooth.Dynamics.LyapunovN

variable {n : ℕ}

/-! ### Tables and rational linear algebra -/

/-- Reads an entry from a stored table. -/
@[noinline] def readTab {α : Type} (d : α) (l : List α) (i : Fin n) : α := l.getD i d

/-- Evaluates a function into a list. -/
@[noinline] def buildTab {α : Type} (g : Fin n → α) : List α := List.ofFn g

/-- Stores a function in a list for the kernel. Compiled code eta-expands this definition, so a
caller that needs sharing there must bind `buildTab g` to a variable and use `readTab`. -/
def tab {α : Type} (d : α) (g : Fin n → α) : Fin n → α :=
  readTab d (buildTab g)

theorem readTab_buildTab {α : Type} (d : α) (g : Fin n → α) :
    readTab d (buildTab g) = tab d g := rfl

theorem tab_eq {α : Type} (d : α) (g : Fin n → α) : tab d g = g := by
  funext i
  simp [tab, readTab, buildTab, List.getD_eq_getElem?_getD]

/-- A vector read from a list. -/
def vec (l : List ℚ) (i : Fin n) : ℚ := l.getD i 0

/-- A matrix read from a list of rows. -/
def mat (A : List (List ℚ)) (i j : Fin n) : ℚ := (A.getD i []).getD j 0

theorem vec_ofFn (g : Fin n → ℚ) (i : Fin n) : vec (List.ofFn g) i = g i := by
  simp [vec, List.getD_eq_getElem?_getD]

theorem mat_ofFn (g : Fin n → Fin n → ℚ) (i j : Fin n) :
    mat (List.ofFn fun i => List.ofFn (g i)) i j = g i j := by
  simp [mat, List.getD_eq_getElem?_getD]

/-- A finite sum. -/
def sumQ (g : Fin n → ℚ) : ℚ := (List.ofFn g).sum

theorem sumQ_cast (g : Fin n → ℚ) : ((sumQ g : ℚ) : ℝ) = ∑ j, (g j : ℝ) := by
  simp [sumQ, List.sum_ofFn]

/-- Matrix product. -/
def mm (A B : Fin n → Fin n → ℚ) (i j : Fin n) : ℚ := sumQ fun k => A i k * B k j

theorem mm_cast (A B : Fin n → Fin n → ℚ) (i j : Fin n) :
    ((mm A B i j : ℚ) : ℝ) = ∑ k, (A i k : ℝ) * (B k j : ℝ) := by
  simp [mm, sumQ_cast]

/-- Rounds down to a dyadic grid. -/
def roundQ (prec : ℕ) (q : ℚ) : ℚ := (⌊q * 2 ^ prec⌋ : ℚ) / 2 ^ prec

/-- Rounds up to a dyadic grid. -/
def ceilQ (prec : ℕ) (q : ℚ) : ℚ := (⌈q * 2 ^ prec⌉ : ℚ) / 2 ^ prec

theorem le_ceilQ (prec : ℕ) (q : ℚ) : q ≤ ceilQ prec q := by
  have hs : (0 : ℚ) < 2 ^ prec := by positivity
  rw [ceilQ, le_div_iff₀ hs]
  exact Int.le_ceil _

/-- Checks that a matrix is exactly the identity. -/
def isId (M : Fin n → Fin n → ℚ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (M i j = if i = j then 1 else 0)

theorem isId_spec {M : Fin n → Fin n → ℚ} (h : isId M = true) (i j : Fin n) :
    M i j = if i = j then 1 else 0 := by
  have h₁ := List.all_eq_true.mp h i (List.mem_finRange i)
  have h₂ := List.all_eq_true.mp h₁ j (List.mem_finRange j)
  simpa using h₂

/-! ### Untrusted matrix inversion -/

/-- Index of the largest entry in a column, from row `col` down. -/
def pivotIdx (rows : List (List ℚ)) (col : ℕ) : ℕ :=
  (List.range rows.length).foldl
    (fun best i =>
      if col ≤ i ∧ |(rows.getD best []).getD col 0| < |(rows.getD i []).getD col 0| then i
      else best)
    col

/-- One Gauss-Jordan elimination step. -/
def gaussStep (rows : List (List ℚ)) (col : ℕ) : Option (List (List ℚ)) :=
  let p := pivotIdx rows col
  let swapped := (rows.set col (rows.getD p [])).set p (rows.getD col [])
  let pr := swapped.getD col []
  let a := pr.getD col 0
  if a = 0 then none
  else
    let pr' := pr.map (a⁻¹ * ·)
    some (swapped.mapIdx fun i row =>
      if i = col then pr'
      else
        let q := row.getD col 0
        List.zipWith (fun x y => x - q * y) row pr')

/-- An inverse candidate, as a list of rows. -/
def invert (B : Fin n → Fin n → ℚ) : Option (List (List ℚ)) :=
  let start := List.ofFn fun i : Fin n =>
    List.ofFn (B i) ++ List.ofFn fun j : Fin n => if i = j then (1 : ℚ) else 0
  ((List.range n).foldlM gaussStep start).map fun rows => rows.map (List.drop n)

/-! ### States -/

/-- The parallelepiped `{m + A w : |w j| ≤ u j}`. -/
structure LSt where
  m : List ℚ
  A : List (List ℚ)
  u : List ℚ
  deriving DecidableEq, Repr

/-- Membership in a Lohner state. -/
def InL (S : LSt) (x : Fin n → ℝ) : Prop :=
  ∃ w : Fin n → ℝ, (∀ j, |w j| ≤ (vec S.u j : ℝ)) ∧
    ∀ i, x i = (vec S.m i : ℝ) + ∑ j, (mat S.A i j : ℝ) * w j

/-- A point state with the identity frame. -/
def pointL (x₀ : Fin n → ℚ) : LSt where
  m := List.ofFn x₀
  A := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => if i = j then (1 : ℚ) else 0
  u := List.ofFn fun _ : Fin n => 0

theorem mem_pointL (x₀ : Fin n → ℚ) : InL (pointL x₀) (fun i => (x₀ i : ℝ)) := by
  refine ⟨0, fun j => ?_, fun i => ?_⟩
  · rw [show vec (pointL x₀).u j = 0 from vec_ofFn _ j]
    simp
  · rw [show vec (pointL x₀).m i = x₀ i from vec_ofFn _ i]
    simp

/-- The radius of the box containing a parallelepiped. -/
def hullR (A : Fin n → Fin n → ℚ) (u : Fin n → ℚ) (i : Fin n) : ℚ :=
  sumQ fun j => |A i j| * u j

theorem inBox_hull {S : LSt} {x : Fin n → ℝ} (hx : InL S x) :
    InBox (vec S.m) (hullR (mat S.A) (vec S.u)) x := by
  obtain ⟨w, hw, hxw⟩ := hx
  intro i
  rw [hxw i, add_sub_cancel_left, hullR, sumQ_cast]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  push_cast
  exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)

/-! ### The frame identity -/

/-- The algebra of a Lohner update, independent of how its pieces were computed. -/
theorem frame_core (G A B C : Fin n → Fin n → ℝ) (w e d u E : Fin n → ℝ)
    (hBC : ∀ i k, ∑ j, B i j * C j k = if i = k then 1 else 0)
    (hd : ∀ k, d k = e k + ∑ j, G k j * ∑ l, A j l * w l)
    (hw : ∀ l, |w l| ≤ u l) (he : ∀ k, |e k| ≤ E k) (i : Fin n) :
    (∑ j, B i j * ∑ k, C j k * d k) = d i ∧
      |∑ k, C i k * d k| ≤
        ∑ l, |∑ k, C i k * ∑ j, G k j * A j l| * u l + ∑ k, |C i k| * E k := by
  constructor
  · calc (∑ j, B i j * ∑ k, C j k * d k)
        = ∑ k, (∑ j, B i j * C j k) * d k := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_comm.trans
            (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring)
      _ = d i := by simp [hBC]
  · have hlin : ∀ k, ∑ j, G k j * ∑ l, A j l * w l = ∑ l, (∑ j, G k j * A j l) * w l := by
      intro k
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring)
    have hswap : ∑ k, C i k * ∑ l, (∑ j, G k j * A j l) * w l =
        ∑ l, (∑ k, C i k * ∑ j, G k j * A j l) * w l := by
      calc ∑ k, C i k * ∑ l, (∑ j, G k j * A j l) * w l
          = ∑ k, ∑ l, C i k * ((∑ j, G k j * A j l) * w l) :=
            Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
        _ = ∑ l, ∑ k, C i k * ((∑ j, G k j * A j l) * w l) := Finset.sum_comm
        _ = ∑ l, (∑ k, C i k * ∑ j, G k j * A j l) * w l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
    have hexp : ∑ k, C i k * d k =
        ∑ k, C i k * e k + ∑ l, (∑ k, C i k * ∑ j, G k j * A j l) * w l := by
      calc ∑ k, C i k * d k
          = ∑ k, (C i k * e k + C i k * ∑ l, (∑ j, G k j * A j l) * w l) :=
            Finset.sum_congr rfl fun k _ => by rw [hd, hlin, mul_add]
        _ = _ := by rw [Finset.sum_add_distrib, hswap]
    rw [hexp, add_comm]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hw l) (abs_nonneg _)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)

/-! ### One step -/

/-- A default jet entry. -/
def jetDefault : (Ball × ℚ) × List ℚ := (((0, 0), 0), [])

/-- The total scalar error of coordinate `i`: rounding, curvature, and Taylor truncation. -/
def errE (σ : Scheme n) (J : Fin n → (Ball × ℚ) × List ℚ) (m r' : Fin n → ℚ) (i : Fin n) : ℚ :=
  |(J i).1.1.1 - roundQ σ.prec (J i).1.1.1| + (J i).1.2 +
    σ.h ^ σ.order / (σ.order.factorial : ℚ) * ((σ.R i).range m r').absUB

/-- The state after a step, given a candidate inverse. -/
def nextState (σ : Scheme n) (J : Fin n → (Ball × ℚ) × List ℚ) (m r' u : Fin n → ℚ)
    (GA B C : Fin n → Fin n → ℚ) : LSt :=
  let Tt := buildRows (mm C GA)
  let T := readRows Tt
  let Et := buildTab (errE σ J m r')
  let E := readTab 0 Et
  { m := List.ofFn fun i => roundQ σ.prec (J i).1.1.1
    A := List.ofFn fun i => List.ofFn (B i)
    u := List.ofFn fun i =>
      ceilQ σ.prec ((sumQ fun l => |T i l| * u l) + sumQ fun k => |C i k| * E k) }

/-! ### Untrusted frame choice -/

/-- Dot product of two lists. -/
def dotL (a b : List ℚ) : ℚ := (List.zipWith (· * ·) a b).sum

/-- Removes the components of `v` along earlier frame columns, rounding as it goes. -/
def orthoCol (prec : ℕ) (done : List (List ℚ)) (v : List ℚ) : List ℚ :=
  done.foldl (fun v q =>
    let c := dotL v q / dotL q q
    List.zipWith (fun x y => roundQ prec (x - c * y)) v q) v

/-- Scales a column by a power of two so its length is near one. -/
def scaleCol (prec : ℕ) (v : List ℚ) : List ℚ :=
  let s := dotL v v
  let k : ℤ := ((s.num.natAbs.log2 : ℤ) - (s.den.log2 : ℤ)) / 2
  v.map fun x => roundQ prec (x * (2 : ℚ) ^ (-k))

/-- Inserts a keyed column into a list sorted by descending key. -/
def insertDesc (x : ℚ × List ℚ) : List (ℚ × List ℚ) → List (ℚ × List ℚ)
  | [] => [x]
  | y :: ys => if y.1 ≤ x.1 then x :: y :: ys else y :: insertDesc x ys

/-- A nearly orthogonal frame for `M`. Columns carrying the most uncertainty are processed first,
as in Lohner's QR method. The choice is untrusted: soundness needs only the exact inverse check. -/
def frameCols (prec : ℕ) (M : Fin n → Fin n → ℚ) (u : Fin n → ℚ) : List (List ℚ) :=
  let cols := List.ofFn fun j : Fin n =>
    let c := List.ofFn fun i : Fin n => M i j
    (dotL c c * u j ^ 2, c)
  let sorted := cols.foldr insertDesc []
  sorted.foldl (fun done x => done ++ [scaleCol prec (orthoCol prec done x.2)]) []

/-- Inverts the new frame, checks the inverse exactly, and builds the next state. -/
def lfinish (σ : Scheme n) (J : Fin n → (Ball × ℚ) × List ℚ) (m r' u : Fin n → ℚ)
    (GA B : Fin n → Fin n → ℚ) : Option LSt :=
  match invert B with
  | none => none
  | some Cl =>
      let C : Fin n → Fin n → ℚ := mat Cl
      if isId (mm B C) = true then some (nextState σ J m r' u GA B C) else none

/-- One validated Lohner step. -/
def lstep (σ : Scheme n) (lo hi : Fin n → ℚ) (S : LSt) : Option LSt :=
  let m : Fin n → ℚ := vec S.m
  let A : Fin n → Fin n → ℚ := mat S.A
  let u : Fin n → ℚ := vec S.u
  let rt := buildTab (hullR A u)
  let r := readTab 0 rt
  let am := findAM σ.f σ.h m r σ.fuel (σ.h * maxAbs σ.f m r)
  let a := am.1
  let M := am.2
  let r' : Fin n → ℚ := fun i => r i + a
  if 0 ≤ a ∧ 0 ≤ M ∧ σ.h * M ≤ a ∧ inBounds lo hi m r' = true then
    let Jt := buildTab fun i => (σ.P i).jet m r
    let J := readTab jetDefault Jt
    let GAt := buildRows (mm (fun i j => (J i).2.getD j 0) A)
    let GA := readRows GAt
    let Ft := frameCols σ.prec GA u
    let Bt := buildRows (n := n) fun i j => (Ft.getD j []).getD i 0
    let B := readRows Bt
    lfinish σ J m r' u GA B
  else none

theorem ite_none {α : Type*} {P : Prop} [Decidable P] {X : Option α} {y : α}
    (h : (if P then X else none) = some y) : P ∧ X = some y := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at h
    exact ⟨hP, h⟩
  · simp [hP] at h

theorem lstep_sound {f : Fin n → MExpr n} {h : ℚ} {p prec fuel : ℕ} {lo hi : Fin n → ℚ}
    {S S' : LSt} (hh : 0 ≤ h) (hs : lstep (Scheme.ofField f h p prec fuel) lo hi S = some S')
    {x₀ : Fin n → ℝ} (hx₀ : InL S x₀) :
    ∃ z : ℝ → Fin n → ℝ, z 0 = x₀ ∧ IsSolOn (field f) z 0 h ∧
      (∀ t ∈ Icc (0 : ℝ) h, Within lo hi (z t)) ∧ InL S' (z h) := by
  set σ := Scheme.ofField f h p prec fuel with hσ
  simp only [lstep, readTab_buildTab, readRows_buildRows, findAM_snd] at hs
  obtain ⟨⟨ha, hM, hMh, hin⟩, hrest⟩ := ite_none hs
  have hr : (tab (0 : ℚ) (hullR (n := n) (mat S.A) (vec S.u)) : Fin n → ℚ) =
      hullR (mat S.A) (vec S.u) := tab_eq _ _
  obtain ⟨w, hw, hxw⟩ := id hx₀
  have hbox := inBox_hull hx₀
  rw [← hr] at hbox
  set m : Fin n → ℚ := vec S.m with hm
  set r : Fin n → ℚ := tab 0 (hullR (mat S.A) (vec S.u)) with hrdef
  set a := findA σ.f σ.h m r σ.fuel (σ.h * maxAbs σ.f m r) with hadef
  have hbound : ∀ x, InBox m (fun i => r i + a) x → ∀ i,
      |(f i).denote x| ≤ ((maxAbs σ.f m fun i => r i + a : ℚ) : ℝ) := by
    intro x hx i
    have h₁ := Ball.abs_le_absUB ((f i).range_sound hx)
    have h₂ : ((((f i).range m fun i => r i + a).absUB : ℚ) : ℝ) ≤
        ((maxAbs σ.f m fun i => r i + a : ℚ) : ℝ) := by
      exact_mod_cast le_maxAbs f m _ i
    exact h₁.trans h₂
  obtain ⟨z, hz0, hz, hzY⟩ := exists_local f ha hM hh hMh hbound hbox
  refine ⟨z, hz0, hz, fun t ht => within_of_inBounds hin (hzY t ht), ?_⟩
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have hmem : (h : ℝ) ∈ Icc (0 : ℝ) h := ⟨hh', le_rfl⟩
  set J : Fin n → (Ball × ℚ) × List ℚ := tab jetDefault fun i => (σ.P i).jet m r with hJdef
  have hJ : ∀ i, J i = (σ.P i).jet m r := fun i => by rw [hJdef, tab_eq]
  set GA : Fin n → Fin n → ℚ := freeze (mm (fun i j => (J i).2.getD j 0) (mat S.A)) with hGA
  have hGAe : GA = mm (fun i j => (J i).2.getD j 0) (mat S.A) := by rw [hGA, freeze_eq]
  set B : Fin n → Fin n → ℚ := 
    freeze (fun (i j : Fin n) => ((frameCols σ.prec GA (vec S.u)).getD j []).getD i 0) with hB
  replace hrest : lfinish σ J m (fun i => r i + a) (vec S.u) GA B = some S' := hrest
  cases hinv : invert B with
  | none => simp [lfinish, hinv] at hrest
  | some Cl =>
      simp only [lfinish, hinv] at hrest
      obtain ⟨hid, hS'⟩ := ite_none hrest
      have hS := Option.some.inj hS'
      subst hS
      set C : Fin n → Fin n → ℚ := mat Cl with hC
      let G : Fin n → Fin n → ℚ := fun i j => (J i).2.getD j 0
      have hGgrad : ∀ i j, G i j = (σ.P i).gradAt m j := by
        intro i j
        simp only [G, hJ]
        exact MExpr.jet_grad _ _ _ _
      let v : Fin n → ℚ := fun i => (J i).1.1.1
      let m' : Fin n → ℚ := fun i => roundQ σ.prec (v i)
      have hv : ∀ i, v i = (σ.P i).evalQ m := by
        intro i
        simp only [v, hJ]
        rw [MExpr.jet_fst, MExpr.second_fst, MExpr.range_center]
      let E : Fin n → ℚ := errE σ J m (fun i => r i + a)
      let e : Fin n → ℝ := fun k => z h k - (m' k : ℝ) - ∑ j, (G k j : ℝ) * (x₀ j - (m j : ℝ))
      have hE : ∀ k, |e k| ≤ (E k : ℝ) := by
        intro k
        have ht := taylor_bound hz hzY p (.var k)
          (((((σ.R k).range m fun i => r i + a).absUB : ℚ)) : ℝ)
          (fun x hx => by
            have hb := Ball.abs_le_absUB ((σ.R k).range_sound hx)
            simp only [hσ, Scheme.ofField, denote_taylorR] at hb
            exact hb) h hmem
        rw [hz0] at ht
        have hsec := (σ.P k).second_sound hbox
        have hPd : (σ.P k).denote x₀ = taylorVal f h p (.var k) x₀ := by
          simp only [hσ, Scheme.ofField]
          rw [denote_taylorP]
        have hrem : (σ.P k).second m r = (J k).1 := by rw [hJ, MExpr.jet_fst]
        rw [hrem, hPd, ← hv k] at hsec
        have hlin : (σ.P k).linPart m x₀ = ∑ j, (G k j : ℝ) * (x₀ j - (m j : ℝ)) := by
          simp only [MExpr.linPart, hGgrad]
        rw [hlin] at hsec
        have ht' : |z h k - taylorVal f h p (.var k) x₀| ≤
            (h : ℝ) ^ p / (p.factorial : ℝ) *
              (((((σ.R k).range m fun i => r i + a).absUB : ℚ)) : ℝ) := by
          have h₁ := ht
          simp only [MExpr.denote] at h₁
          calc _ ≤ _ := h₁
            _ = _ := by ring
        have heq : e k = (z h k - taylorVal f h p (.var k) x₀) +
            (taylorVal f h p (.var k) x₀ - (v k : ℝ) -
              ∑ j, (G k j : ℝ) * (x₀ j - (m j : ℝ))) + ((v k : ℝ) - (m' k : ℝ)) := by
          simp only [e]
          ring
        rw [heq]
        refine (abs_add_three _ _ _).trans ?_
        have hE' : (E k : ℝ) = |(v k : ℝ) - (m' k : ℝ)| + (((J k).1.2 : ℚ) : ℝ) +
            (h : ℝ) ^ p / (p.factorial : ℝ) *
              (((((σ.R k).range m fun i => r i + a).absUB : ℚ)) : ℝ) := by
          simp only [E, errE, m', v, hσ, Scheme.ofField]
          push_cast
          rfl
        rw [hE']
        linarith
      let d : Fin n → ℝ := fun k => z h k - (m' k : ℝ)
      have hd : ∀ k, d k = e k + ∑ j, (G k j : ℝ) * ∑ l, (mat S.A j l : ℝ) * w l := by
        intro k
        have hoff : ∀ j, x₀ j - (m j : ℝ) = ∑ l, (mat S.A j l : ℝ) * w l := by
          intro j
          rw [hxw j]
          simp [hm]
        simp only [d, e, hoff]
        ring
      have hBC : ∀ i k, ∑ j, (B i j : ℝ) * (C j k : ℝ) = if i = k then 1 else 0 := by
        intro i k
        have hq := isId_spec hid i k
        have hc := mm_cast B C i k
        rw [hq] at hc
        rw [← hc]
        split_ifs <;> simp
      have hcore := fun i => frame_core (fun i j => (G i j : ℝ)) (fun i j => (mat S.A i j : ℝ))
        (fun i j => (B i j : ℝ)) (fun i j => (C i j : ℝ)) w e d (fun j => (vec S.u j : ℝ))
        (fun k => (E k : ℝ)) hBC hd hw hE i
      refine ⟨fun i => ∑ k, (C i k : ℝ) * d k, fun i => ?_, fun i => ?_⟩
      · simp only [nextState, readTab_buildTab, readRows_buildRows]
        rw [vec_ofFn]
        refine (hcore i).2.trans ?_
        have hT : ∀ l, |∑ k, (C i k : ℝ) * ∑ j, (G k j : ℝ) * (mat S.A j l : ℝ)| =
            ((|freeze (mm C GA) i l| : ℚ) : ℝ) := by
          intro l
          rw [freeze_eq, hGAe, Rat.cast_abs, mm_cast]
          simp only [mm_cast, G]
        have hsum : ∑ l, |∑ k, (C i k : ℝ) * ∑ j, (G k j : ℝ) * (mat S.A j l : ℝ)| *
              (vec S.u l : ℝ) + ∑ k, |(C i k : ℝ)| * (E k : ℝ) =
            (((sumQ fun l => |freeze (mm C GA) i l| * vec S.u l) +
              sumQ fun k => |C i k| * tab 0 (errE σ J m fun i => r i + a) k : ℚ) : ℝ) := by
          rw [tab_eq, Rat.cast_add, sumQ_cast, sumQ_cast]
          congr 1
          · exact Finset.sum_congr rfl fun l _ => by rw [hT]; push_cast; rfl
          · exact Finset.sum_congr rfl fun k _ => by push_cast; rfl
        rw [hsum]
        exact_mod_cast le_ceilQ _ _
      · simp only [nextState]
        rw [vec_ofFn]
        have hA : ∀ j, (mat (List.ofFn fun i => List.ofFn (B i)) i j : ℝ) = (B i j : ℝ) := by
          intro j
          rw [mat_ofFn]
        simp only [hA]
        rw [(hcore i).1]
        simp only [d, m', v]
        ring

/-- Runs `N + 1` Lohner steps. -/
def lrun (σ : Scheme n) (lo hi : Fin n → ℚ) : ℕ → LSt → Option LSt
  | 0, S => lstep σ lo hi S
  | N + 1, S =>
      match lstep σ lo hi S with
      | some S₁ => lrun σ lo hi N S₁
      | none => none

theorem lrun_reach {f : Fin n → MExpr n} {h : ℚ} {p prec fuel : ℕ} {lo hi : Fin n → ℚ}
    (hh : 0 ≤ h) (N : ℕ) {S S' : LSt}
    (hr : lrun (Scheme.ofField f h p prec fuel) lo hi N S = some S') :
    Reach f (((N + 1 : ℕ) : ℝ) * h) lo hi (InL S) (InL S') := by
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  induction N generalizing S with
  | zero =>
      intro x₀ hx₀
      simpa using lstep_sound hh hr hx₀
  | succ N ih =>
      rw [lrun] at hr
      cases hst : lstep (Scheme.ofField f h p prec fuel) lo hi S with
      | none => simp [hst] at hr
      | some S₁ =>
          simp only [hst] at hr
          have hstep : Reach f h lo hi (InL S) (InL S₁) := fun x₀ hx₀ => lstep_sound hh hst hx₀
          have hT : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * h := by positivity
          have hc := Reach.trans hh' hT hstep (ih hr)
          have e : (h : ℝ) + ((N + 1 : ℕ) : ℝ) * h = ((N + 1 + 1 : ℕ) : ℝ) * h := by
            push_cast
            ring
          rwa [e] at hc

/-- Checks that a Lohner run from `S` ends exactly at the checkpoint `T`. It compares fields
directly so that `decide +kernel` works across module boundaries. -/
def lsegCheck (f : Fin n → MExpr n) (h : ℚ) (p prec fuel : ℕ) (lo hi : Fin n → ℚ) (N : ℕ)
    (S T : LSt) : Bool :=
  match lrun (Scheme.ofField f h p prec fuel) lo hi N S with
  | some R => decide (R.m = T.m) && decide (R.A = T.A) && decide (R.u = T.u)
  | none => false

theorem reach_of_lsegCheck {f : Fin n → MExpr n} {h : ℚ} {p prec fuel : ℕ} {lo hi : Fin n → ℚ}
    {N : ℕ} {S T : LSt} (hh : 0 ≤ h) (hc : lsegCheck f h p prec fuel lo hi N S T = true) :
    Reach f (((N + 1 : ℕ) : ℝ) * h) lo hi (InL S) (InL T) := by
  unfold lsegCheck at hc
  cases hr : lrun (Scheme.ofField f h p prec fuel) lo hi N S with
  | none => simp [hr] at hc
  | some R =>
      simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hm, hA⟩, hu⟩ := hc
      have hRT : R = T := by
        cases R
        cases T
        simp_all
      exact lrun_reach hh N (hr.trans (congrArg some hRT))

/-- Checks a chain of checkpoints, each `N + 1` steps after the previous one. -/
def lchain (f : Fin n → MExpr n) (h : ℚ) (p prec fuel : ℕ) (lo hi : Fin n → ℚ) (N : ℕ) :
    LSt → List LSt → Bool
  | _, [] => true
  | S, T :: rest => lsegCheck f h p prec fuel lo hi N S T && lchain f h p prec fuel lo hi N T rest

theorem reach_of_lchain {f : Fin n → MExpr n} {h : ℚ} {p prec fuel : ℕ} {lo hi : Fin n → ℚ}
    {N : ℕ} (hh : 0 ≤ h) (rest : List LSt) :
    ∀ {S T : LSt}, lchain f h p prec fuel lo hi N S (T :: rest) = true →
      Reach f (((rest.length + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * h)) lo hi (InL S)
        (InL (rest.getLastD T)) := by
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have hτ : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh'
  induction rest with
  | nil =>
      intro S T hc
      simp only [lchain, Bool.and_true] at hc
      simpa using reach_of_lsegCheck hh hc
  | cons U rest ih =>
      intro S T hc
      simp only [lchain, Bool.and_eq_true] at hc
      have h₂ := ih (S := T) (T := U) (by simpa only [lchain, Bool.and_eq_true] using hc.2)
      have h₁ := reach_of_lsegCheck hh hc.1
      have hR := Reach.trans hτ (mul_nonneg (Nat.cast_nonneg _) hτ) h₁ h₂
      have ht : ((N + 1 : ℕ) : ℝ) * h + ((rest.length + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * h) =
          (((U :: rest).length + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * h) := by
        simp only [List.length_cons]
        push_cast
        ring
      rw [ht] at hR
      rw [List.getLastD_cons]
      exact hR

/-- Untrusted search for `K` checkpoints, each `N + 1` steps apart. -/
def lplan (f : Fin n → MExpr n) (h : ℚ) (p prec fuel : ℕ) (lo hi : Fin n → ℚ) (N : ℕ) :
    ℕ → LSt → Option (List LSt)
  | 0, _ => some []
  | K + 1, S =>
      match lrun (Scheme.ofField f h p prec fuel) lo hi N S with
      | none => none
      | some T => (lplan f h p prec fuel lo hi N K T).map (T :: ·)

/-- Untrusted progress report for failure messages: runs up to `N` steps from `S` and returns how
many succeeded, counting from `k`, with the last state reached. -/
def lprogress (f : Fin n → MExpr n) (h : ℚ) (p prec fuel : ℕ) (lo hi : Fin n → ℚ) :
    ℕ → ℕ → LSt → ℕ × LSt
  | 0, k, S => (k, S)
  | N + 1, k, S =>
      match lstep (Scheme.ofField f h p prec fuel) lo hi S with
      | some S' => lprogress f h p prec fuel lo hi N (k + 1) S'
      | none => (k, S)

/-- Untrusted search for `K` checkpoints, each `N + 1` steps apart, that also reports how far it got:
the checkpoints found, the number of steps that succeeded, and the last state reached. -/
def lplanTrace (f : Fin n → MExpr n) (h : ℚ) (p prec fuel : ℕ) (lo hi : Fin n → ℚ) (N : ℕ) :
    ℕ → ℕ → LSt → List LSt × ℕ × LSt
  | 0, k, S => ([], k, S)
  | K + 1, k, S =>
      match lprogress f h p prec fuel lo hi (N + 1) 0 S with
      | (j, T) =>
          if j = N + 1 then
            match lplanTrace f h p prec fuel lo hi N K (k + j) T with
            | (l, k', U) => (T :: l, k', U)
          else ([], k + j, T)

/-- Whether some coordinate's bounding interval lies entirely outside `[lo, hi]`. -/
def lOutside (lo hi : Fin n → ℚ) (S : LSt) : Bool :=
  let r := hullR (mat S.A) (vec S.u)
  (List.finRange n).any fun i => decide (vec S.m i + r i < lo i) || decide (hi i < vec S.m i - r i)

/-- Untrusted search for a rigorous counterexample to trajectory bounds `[tlo, thi]`: runs up to `N`
steps inside the tube `[lo, hi]` and returns the first step, counting from `k`, whose enclosure lies
outside `[tlo, thi]` in some coordinate. -/
def lfindExit (f : Fin n → MExpr n) (h : ℚ) (p prec fuel : ℕ) (lo hi tlo thi : Fin n → ℚ) :
    ℕ → ℕ → LSt → Option (ℕ × LSt)
  | 0, _, _ => none
  | N + 1, k, S =>
      match lstep (Scheme.ofField f h p prec fuel) lo hi S with
      | some S' => if lOutside tlo thi S' then some (k + 1, S')
          else lfindExit f h p prec fuel lo hi tlo thi N (k + 1) S'
      | none => none

/-- The bounding box of a Lohner state lies in `[lo, hi]`. -/
def lInBounds (lo hi : Fin n → ℚ) (S : LSt) : Bool :=
  inBounds lo hi (vec S.m) (hullR (mat S.A) (vec S.u))

theorem within_of_lInBounds {lo hi : Fin n → ℚ} {S : LSt} (h : lInBounds lo hi S = true)
    {x : Fin n → ℝ} (hx : InL S x) : Within lo hi x :=
  within_of_inBounds h (inBox_hull hx)

/-- Checks a checkpoint chain and its final enclosure. -/
def lodeCheck (f : Fin n → MExpr n) (h : ℚ) (p prec fuel : ℕ) (lo hi : Fin n → ℚ) (N : ℕ)
    (S T : LSt) (rest : List LSt) (tlo thi : Fin n → ℚ) : Bool :=
  lchain f h p prec fuel lo hi N S (T :: rest) && lInBounds tlo thi (rest.getLastD T)

theorem lode_certified {f : Fin n → MExpr n} {h : ℚ} {p prec fuel : ℕ} {lo hi tlo thi : Fin n → ℚ}
    {N : ℕ} {S T : LSt} {rest : List LSt} (hh : 0 ≤ h)
    (hc : lodeCheck f h p prec fuel lo hi N S T rest tlo thi = true) {x₀ : Fin n → ℝ}
    (hx : InL S x₀) :
    ∃ y : ℝ → Fin n → ℝ, y 0 = x₀ ∧
      IsSolOn (field f) y 0 (((rest.length + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * h)) ∧
      (∀ t ∈ Icc (0 : ℝ) (((rest.length + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * h)),
        Within lo hi (y t)) ∧
      Within tlo thi (y (((rest.length + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * h))) := by
  simp only [lodeCheck, Bool.and_eq_true] at hc
  obtain ⟨y, hy0, hy, hW, hE⟩ := reach_of_lchain hh rest hc.1 x₀ hx
  exact ⟨y, hy0, hy, hW, within_of_lInBounds hc.2 hE⟩

/-- The box with center `c` and radius `r`, as a Lohner state. -/
def boxL (c r : Fin n → ℚ) : LSt where
  m := List.ofFn c
  A := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => if i = j then (1 : ℚ) else 0
  u := List.ofFn r

theorem mem_boxL {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : ∀ i, |x i - (c i : ℝ)| ≤ (r i : ℝ)) :
    InL (boxL c r) x := by
  refine ⟨fun i => x i - (c i : ℝ), fun j => ?_, fun i => ?_⟩
  · rw [show vec (boxL c r).u j = r j from vec_ofFn _ j]
    exact hx j
  · rw [show vec (boxL c r).m i = c i from vec_ofFn _ i]
    have hA : ∀ j, mat (boxL c r).A i j = if i = j then (1 : ℚ) else 0 := fun j =>
      mat_ofFn (fun i j : Fin n => if i = j then (1 : ℚ) else 0) i j
    rw [Finset.sum_eq_single i]
    · rw [hA]
      simp
    · intro j _ hj
      rw [hA]
      simp [Ne.symm hj]
    · simp

end Smooth.Dynamics.Lohner
