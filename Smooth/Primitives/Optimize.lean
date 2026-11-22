module

public import Smooth.Core.JetElementary
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# Verified Optimization, Compact Quantification, and Dedekind Cuts (`Smooth.Optimize`)

Implements certified algorithms over `[0, 1]` and general binary-grid brackets `[lo, hi]`:

1. **Compact quantification on `[0, 1]`**:
   - Self-contained cover checker `isValidCover01` and sound theorem `isValidCover01_sound`
   - `forall01Cert` / `forall01Adaptive` certifying `∀ x ∈ Set.Icc 0 1, 0 < f x`
   - `exists01Cert` / `exists01Search` certifying `∃ x ∈ Set.Icc 0 1, 0 < f x`
   - Smooth-boolean wrappers `forall01` and `exists01` returning `SInterval`
     (`isPos` ⇒ true; `isNeg` ⇒ false)

2. **Global optimization on `[0, 1]` (`max01`, `min01`, `argmax01`, `argmin01`, `max01Carrier`)**:
   - Best-first branch-and-bound with **monotonicity collapse** via `monotoneOn_of_deriv_nonneg`,
     `antitoneOn_of_deriv_nonpos`, `strictMonoOn_of_deriv_pos`, and `strictAntiOn_of_deriv_neg`
   - `mem_max01` / `mem_min01` enclosing `sSup (f '' Set.Icc 0 1)` / `sInf (f '' Set.Icc 0 1)`
   - `mem_argmax01` / `mem_argmin01` enclosing every global maximizer / minimizer
   - `max01Carrier` / `min01Carrier` lifting value bounds to `Carrier s` with Milgrom–Segal
     envelope-theorem order-1 derivative when a unique maximizer is isolated, and sound
     `smooth := false` fallback otherwise

3. **Dedekind cuts (`dedekindCut`, `dedekindCut01`)**:
   - Monotone cut bisection with indeterminate-center probing (`probeLeft` / `probeRight`)
     and soundness theorems `mem_dedekindCut` / `mem_dedekindCut_of_monotone`
-/

namespace Smooth.Optimize

open Smooth
open FloatLib.Numerics.Interval

/-! ### Grid Cell Helpers and Self-Contained Cover Verification -/

/-- Closed grid interval `[a / 2^p, b / 2^p]` as an `SInterval`. -/
def cellInterval (a b : Int) : SInterval :=
  ⟨.finite a, .finite b⟩

theorem mem_cellInterval_iff (p : Nat) (x : ℝ) (a b : Int) :
    SInterval.mem p x (cellInterval a b) ↔
      x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) := by
  simp [SInterval.mem, cellInterval, Set.mem_Icc]

private theorem nonpos_of_hi_isNonpos {p : Nat} {x : ℝ} {I : SInterval}
    (hn : I.hi.isNonpos = true) (hx : SInterval.mem p x I) : x ≤ 0 := by
  rcases hx with ⟨_, hhi⟩
  cases h : I.hi with
  | posInf => simp [h, EBound.isNonpos] at hn
  | negInf => simp [h] at hhi
  | finite b =>
      simp [h, EBound.isNonpos] at hn
      simp [h] at hhi
      have h0 : BinaryGrid.value p b ≤ 0 := by
        simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p b 0).2 hn
      exact hhi.trans h0

private theorem nonneg_of_lo_isNonneg {p : Nat} {x : ℝ} {I : SInterval}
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

private theorem mem_foldl_union {α : Type} {p : Nat} {v : ℝ} (g : α → SInterval)
    (xs : List α) (init : SInterval)
    (h : SInterval.mem p v init ∨ ∃ a ∈ xs, SInterval.mem p v (g a)) :
    SInterval.mem p v (xs.foldl (fun acc a => SInterval.union acc (g a)) init) := by
  induction xs generalizing init with
  | nil =>
      rcases h with hinit | ⟨a, ha, _⟩
      · exact hinit
      · simp at ha
  | cons x rest ih =>
      apply ih
      rcases h with hinit | ⟨a, ha, hga⟩
      · left; exact SInterval.mem_union_left hinit
      · rcases List.mem_cons.mp ha with rfl | hrest
        · left; exact SInterval.mem_union_right hga
        · right; exact ⟨a, hrest, hga⟩

/-- Sweep from `cur` to `hi` checking that `cells` form an overlapping non-empty cover. -/
def isValidCoverFrom (cur hi : Int) : List (Int × Int) → Bool
  | [] => decide (hi ≤ cur)
  | (a, b) :: rest =>
      if a ≤ cur && cur ≤ b then isValidCoverFrom b hi rest
      else if a ≤ b && b ≤ cur then isValidCoverFrom cur hi rest
      else false

private theorem isValidCoverFrom_sound {p : Nat} {cur hi : Int} {cells : List (Int × Int)}
    (hlt : cur < hi) (hcov : isValidCoverFrom cur hi cells = true)
    {x : ℝ} (hx0 : BinaryGrid.value p cur ≤ x) (hx1 : x ≤ BinaryGrid.value p hi) :
    ∃ c ∈ cells, c.1 ≤ c.2 ∧
      x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) := by
  induction cells generalizing cur x with
  | nil =>
      simp only [isValidCoverFrom, decide_eq_true_eq] at hcov
      omega
  | cons cell rest ih =>
      rcases cell with ⟨a, b⟩
      unfold isValidCoverFrom at hcov
      by_cases h1 : (a ≤ cur && cur ≤ b) = true
      · simp only [h1, ↓reduceIte] at hcov
        rcases Bool.and_eq_true_iff.1 h1 with ⟨hac, hcb⟩
        have h1' : a ≤ cur := by simpa using hac
        have h2' : cur ≤ b := by simpa using hcb
        by_cases hxb : x ≤ BinaryGrid.value p b
        · refine ⟨(a, b), by simp, h1'.trans h2', ?_, hxb⟩
          exact ((BinaryGrid.value_le_value_iff p a cur).2 h1').trans hx0
        · have hxb' : BinaryGrid.value p b < x := lt_of_not_ge hxb
          have hbh : b < hi := by
            by_contra hnot
            have hle : hi ≤ b := by omega
            have hcontra : BinaryGrid.value p b < BinaryGrid.value p b :=
              hxb'.trans_le (hx1.trans ((BinaryGrid.value_le_value_iff p hi b).2 hle))
            exact lt_irrefl _ hcontra
          obtain ⟨c, hc_mem, hc_le, hcx⟩ := ih hbh hcov hxb'.le hx1
          exact ⟨c, by simp [hc_mem], hc_le, hcx⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcov
        by_cases h2 : (a ≤ b && b ≤ cur) = true
        · simp only [h2, ↓reduceIte] at hcov
          obtain ⟨c, hc_mem, hc_le, hcx⟩ := ih hlt hcov hx0 hx1
          exact ⟨c, by simp [hc_mem], hc_le, hcx⟩
        · simp [h2] at hcov

/-- Insertion helper sorting cells by left endpoint. -/
def insertCell (c : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [c]
  | d :: rest => if c.1 ≤ d.1 then c :: d :: rest else d :: insertCell c rest

/-- Sort cells by left endpoint for order-independent cover checking. -/
def sortCells : List (Int × Int) → List (Int × Int)
  | [] => []
  | c :: rest => insertCell c (sortCells rest)

private theorem mem_insertCell {c a : Int × Int} {xs : List (Int × Int)}
    (h : a ∈ insertCell c xs) : a = c ∨ a ∈ xs := by
  induction xs with
  | nil =>
      simp only [insertCell, List.mem_singleton] at h
      exact Or.inl h
  | cons d rest ih =>
      unfold insertCell at h
      split at h
      · rcases List.mem_cons.mp h with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr hrest
      · rcases List.mem_cons.mp h with rfl | hrest
        · exact Or.inr (by simp)
        · rcases ih hrest with rfl | hrest'
          · exact Or.inl rfl
          · exact Or.inr (by simp [hrest'])

private theorem mem_sortCells {a : Int × Int} {xs : List (Int × Int)}
    (h : a ∈ sortCells xs) : a ∈ xs := by
  induction xs with
  | nil => simp [sortCells] at h
  | cons c rest ih =>
      simp only [sortCells] at h
      rcases mem_insertCell h with rfl | hrest
      · exact by simp
      · exact by simp [ih hrest]

/-- Self-contained predicate certifying that the closed grid cells `cells` cover
    `[0, BinaryGrid.scale p]` (representing `[0, 1]` at grid precision `p`). -/
def isValidCover01 (p : Nat) (cells : List (Int × Int)) : Bool :=
  isValidCoverFrom 0 (BinaryGrid.scale p) cells ||
    isValidCoverFrom 0 (BinaryGrid.scale p) (sortCells cells)

/-- Every `x ∈ [0, 1]` lies in some valid cell `(a, b) ∈ cells` when `isValidCover01 p cells = true`. -/
theorem isValidCover01_sound {p : Nat} {cells : List (Int × Int)}
    (hcov : isValidCover01 p cells = true) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ c ∈ cells, c.1 ≤ c.2 ∧
      x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) := by
  have hlt : (0 : Int) < BinaryGrid.scale p := BinaryGrid.scale_pos p
  have hx0' : BinaryGrid.value p 0 ≤ x := by simpa [BinaryGrid.value_zero] using hx0
  have hx1' : x ≤ BinaryGrid.value p (BinaryGrid.scale p) := by
    simpa [BinaryGrid.value_scale] using hx1
  unfold isValidCover01 at hcov
  rcases Bool.or_eq_true_iff.1 hcov with hdir | hsort
  · exact isValidCoverFrom_sound hlt hdir hx0' hx1'
  · obtain ⟨c, hc_mem, hc_le, hcx⟩ := isValidCoverFrom_sound hlt hsort hx0' hx1'
    exact ⟨c, mem_sortCells hc_mem, hc_le, hcx⟩

/-! ### Compact Quantification on `[0, 1]` -/

/-- Generic cover certificate checking `pred` on every cell of a valid cover of `[0, 1]`. -/
def coverCertPred (p : Nat) (cells : List (Int × Int)) (pred : SInterval → Bool) : Bool :=
  isValidCover01 p cells && cells.all (fun c => pred (cellInterval c.1 c.2))

private theorem coverCertPred_sound {p : Nat} {cells : List (Int × Int)}
    {pred : SInterval → Bool}
    (hcert : coverCertPred p cells pred = true) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ c ∈ cells, c.1 ≤ c.2 ∧
      SInterval.mem p x (cellInterval c.1 c.2) ∧
      pred (cellInterval c.1 c.2) = true := by
  unfold coverCertPred at hcert
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcov, hall⟩
  obtain ⟨c, hc_mem, hc_le, hcx⟩ := isValidCover01_sound hcov hx0 hx1
  refine ⟨c, hc_mem, hc_le, (mem_cellInterval_iff p x c.1 c.2).2 hcx, ?_⟩
  exact List.all_eq_true.mp hall c hc_mem

/-- Certificate checker for universal positivity `∀ x ∈ [0, 1], 0 < f x`. -/
def forall01Cert (p : Nat) (cells : List (Int × Int)) (f : SInterval → SInterval) : Bool :=
  coverCertPred p cells (fun I => (f I).isPos)

/-- Soundness of `forall01Cert`: a valid positive cover certifies `0 < f x` on all of `[0, 1]`. -/
theorem forall01Cert_sound {p : Nat} {cells : List (Int × Int)}
    {fI : SInterval → SInterval} {f : ℝ → ℝ}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hcert : forall01Cert p cells fI = true) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x := by
  intro x hx
  obtain ⟨c, _, _, hmem, hpos⟩ := coverCertPred_sound hcert hx.1 hx.2
  exact SInterval.pos_of_isPos hpos (hf (cellInterval c.1 c.2) x hmem)

/-- Self-contained adjacency predicate on `[lo, hi]` for adaptive subdivision. -/
def isValidPart (lo hi : Int) : List (Int × Int) → Bool
  | [] => decide (lo = hi)
  | (a, b) :: rest => decide (a = lo ∧ a ≤ b) && isValidPart b hi rest

private theorem isValidPart_split_mid {lo hi a b : Int} {pfx rest : List (Int × Int)}
    (h : isValidPart lo hi (pfx ++ (a, b) :: rest) = true)
    (hm1 : a ≤ (a + b) / 2) (hm2 : (a + b) / 2 ≤ b) :
    isValidPart lo hi (pfx ++ (a, (a + b) / 2) :: ((a + b) / 2, b) :: rest) = true := by
  induction pfx generalizing lo with
  | nil =>
      simp only [List.nil_append, isValidPart, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨h.1.1, hm1⟩, ⟨trivial, hm2⟩, h.2⟩
  | cons c tl ih =>
      rcases c with ⟨u, v⟩
      simp only [List.cons_append, isValidPart, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, ih h.2⟩

private theorem isValidCoverFrom_of_isValidPart {cur hi : Int} {cells : List (Int × Int)}
    (hp : isValidPart cur hi cells = true) : isValidCoverFrom cur hi cells = true := by
  induction cells generalizing cur with
  | nil =>
      simp only [isValidPart, decide_eq_true_eq] at hp
      simp [isValidCoverFrom, hp]
  | cons cell rest ih =>
      rcases cell with ⟨a, b⟩
      simp only [isValidPart, Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ⟨⟨rfl, hab⟩, hrest⟩
      unfold isValidCoverFrom
      have h1 : (a ≤ a && a ≤ b) = true := by simp [hab]
      simp only [h1, ↓reduceIte]
      exact ih hrest

/-- Adaptive DFS subdivision loop certifying `pass` across `[0, 1]` with early `prune` abort. -/
def forallAdaptivePredGo (pass prune : SInterval → Bool) :
    Nat → List (Int × Int) → List (Int × Int) → Option (List (Int × Int))
  | _, [], acc => some acc.reverse
  | 0, _, _ => none
  | steps + 1, (a, b) :: rest, acc =>
      let cell := cellInterval a b
      if pass cell then
        forallAdaptivePredGo pass prune steps rest ((a, b) :: acc)
      else if prune cell then
        none
      else if a + 1 < b then
        let m := (a + b) / 2
        forallAdaptivePredGo pass prune steps ((a, m) :: (m, b) :: rest) acc
      else
        none

/-- Parameterized adaptive cover prover on `[0, 1]`. -/
def forallAdaptivePred (p maxSteps : Nat) (pass prune : SInterval → Bool) :
    Option (List (Int × Int)) :=
  forallAdaptivePredGo pass prune maxSteps [(0, BinaryGrid.scale p)] []

private theorem forallAdaptivePredGo_cert {p : Nat} {pass prune : SInterval → Bool}
    {steps : Nat} {work acc cells : List (Int × Int)}
    (hpart : isValidPart 0 (BinaryGrid.scale p) (acc.reverse ++ work) = true)
    (hacc : ∀ c ∈ acc, pass (cellInterval c.1 c.2) = true)
    (hres : forallAdaptivePredGo pass prune steps work acc = some cells) :
    coverCertPred p cells pass = true := by
  induction steps generalizing work acc with
  | zero =>
      cases work with
      | nil =>
          simp only [forallAdaptivePredGo, Option.some.injEq] at hres
          subst hres
          simp only [List.append_nil] at hpart
          unfold coverCertPred isValidCover01
          rw [isValidCoverFrom_of_isValidPart hpart, Bool.true_or, Bool.true_and]
          rw [List.all_eq_true]
          intro c hc
          exact hacc c (List.mem_reverse.mp hc)
      | cons _ _ => simp [forallAdaptivePredGo] at hres
  | succ s ih =>
      cases work with
      | nil =>
          simp only [forallAdaptivePredGo, Option.some.injEq] at hres
          subst hres
          simp only [List.append_nil] at hpart
          unfold coverCertPred isValidCover01
          rw [isValidCoverFrom_of_isValidPart hpart, Bool.true_or, Bool.true_and]
          rw [List.all_eq_true]
          intro c hc
          exact hacc c (List.mem_reverse.mp hc)
      | cons cell rest =>
          rcases cell with ⟨a, b⟩
          unfold forallAdaptivePredGo at hres
          dsimp only at hres
          split at hres
          · rename_i hpass
            have hpart' : isValidPart 0 (BinaryGrid.scale p) (((a, b) :: acc).reverse ++ rest) = true := by
              simpa [List.reverse_cons, List.append_assoc] using hpart
            have hacc' : ∀ c ∈ (a, b) :: acc, pass (cellInterval c.1 c.2) = true := by
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact hpass
              · exact hacc c hc'
            exact ih hpart' hacc' hres
          · split at hres
            · simp at hres
            · split at hres
              · rename_i hsplit
                have hm1 : a ≤ (a + b) / 2 := by omega
                have hm2 : (a + b) / 2 ≤ b := by omega
                exact ih (isValidPart_split_mid hpart hm1 hm2) hacc hres
              · simp at hres

private theorem forallAdaptivePred_cert {p maxSteps : Nat} {pass prune : SInterval → Bool}
    {cells : List (Int × Int)}
    (hres : forallAdaptivePred p maxSteps pass prune = some cells) :
    coverCertPred p cells pass = true := by
  apply forallAdaptivePredGo_cert _ (fun _ hc => by simp at hc) hres
  have hle : (0 : Int) ≤ BinaryGrid.scale p := (BinaryGrid.scale_pos p).le
  simp [isValidPart, hle]

/-- Adaptive subdivision prover for `∀ x ∈ [0, 1], 0 < f x`.
    Produces an auditable certificate cell list when all subintervals satisfy `isPos`,
    and aborts early whenever any subinterval satisfies `hi.isNonpos`. -/
def forall01Adaptive (p maxSteps : Nat) (f : SInterval → SInterval) : Option (List (Int × Int)) :=
  forallAdaptivePred p maxSteps (fun I => (f I).isPos) (fun I => (f I).hi.isNonpos)

/-- Every certificate produced by `forall01Adaptive` passes `forall01Cert`. -/
theorem forall01Adaptive_cert {p maxSteps : Nat} {f : SInterval → SInterval}
    {cells : List (Int × Int)}
    (hres : forall01Adaptive p maxSteps f = some cells) :
    forall01Cert p cells f = true :=
  forallAdaptivePred_cert hres

/-- Soundness of `forall01Adaptive`. -/
theorem forall01Adaptive_sound {p maxSteps : Nat} {fI : SInterval → SInterval} {f : ℝ → ℝ}
    {cells : List (Int × Int)}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hres : forall01Adaptive p maxSteps fI = some cells) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x :=
  forall01Cert_sound hf (forall01Adaptive_cert hres)

/-- Witness checker for existential positivity `∃ x ∈ [0, 1], 0 < f x`:
    verifies `c = (a, b)` is a nonempty grid interval inside `[0, 1]` on which `f c` is positive. -/
def exists01Cert (p : Nat) (c : Int × Int) (f : SInterval → SInterval) : Bool :=
  decide (0 ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ BinaryGrid.scale p) &&
    (f (cellInterval c.1 c.2)).isPos

/-- Soundness of `exists01Cert`: a certified witness cell gives `x ∈ [0, 1]` with `0 < f x`. -/
theorem exists01Cert_sound {p : Nat} {c : Int × Int}
    {fI : SInterval → SInterval} {f : ℝ → ℝ}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hcert : exists01Cert p c fI = true) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x := by
  unfold exists01Cert at hcert
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hbnd, hpos⟩
  simp only [decide_eq_true_eq] at hbnd
  rcases hbnd with ⟨h0, h12, h2⟩
  have hx0 : 0 ≤ BinaryGrid.value p c.1 := by
    simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 c.1).2 h0
  have hx1 : BinaryGrid.value p c.1 ≤ 1 := by
    simpa [BinaryGrid.value_scale] using
      (BinaryGrid.value_le_value_iff p c.1 (BinaryGrid.scale p)).2 (h12.trans h2)
  have hmem : SInterval.mem p (BinaryGrid.value p c.1) (cellInterval c.1 c.2) := by
    rw [mem_cellInterval_iff]
    exact ⟨le_rfl, (BinaryGrid.value_le_value_iff p c.1 c.2).2 h12⟩
  exact ⟨BinaryGrid.value p c.1, ⟨hx0, hx1⟩, SInterval.pos_of_isPos hpos (hf _ _ hmem)⟩

/-- Two-list FIFO queue pop for BFS search. -/
def popQueue (front back : List (Int × Int)) :
    Option ((Int × Int) × List (Int × Int) × List (Int × Int)) :=
  match front with
  | c :: rest => some (c, rest, back)
  | [] =>
      match back.reverse with
      | [] => none
      | c :: rest => some (c, rest, [])

private theorem popQueue_bounds {p : Nat} {front back front' back' : List (Int × Int)}
    {cell : Int × Int}
    (hfront : ∀ q ∈ front, 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ BinaryGrid.scale p)
    (hback : ∀ q ∈ back, 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ BinaryGrid.scale p)
    (hpop : popQueue front back = some (cell, front', back')) :
    (0 ≤ cell.1 ∧ cell.1 ≤ cell.2 ∧ cell.2 ≤ BinaryGrid.scale p) ∧
    (∀ q ∈ front', 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ BinaryGrid.scale p) ∧
    (∀ q ∈ back', 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ BinaryGrid.scale p) := by
  cases front with
  | cons hd tl =>
      simp only [popQueue, Option.some.injEq, Prod.mk.injEq] at hpop
      rcases hpop with ⟨rfl, rfl, rfl⟩
      exact ⟨hfront hd (by simp), fun q hq => hfront q (by simp [hq]), hback⟩
  | nil =>
      simp only [popQueue] at hpop
      cases hrev : back.reverse with
      | nil => simp [hrev] at hpop
      | cons hd tl =>
          rw [hrev] at hpop
          simp only [Option.some.injEq, Prod.mk.injEq] at hpop
          rcases hpop with ⟨rfl, rfl, rfl⟩
          have hrev_bnd : ∀ q ∈ back.reverse, 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ BinaryGrid.scale p :=
            fun q hq => hback q (List.mem_reverse.mp hq)
          exact ⟨hrev_bnd hd (by simp [hrev]), fun q hq => hrev_bnd q (by simp [hrev, hq]),
            fun _ h => by simp at h⟩

/-- Breadth-first branch-and-prune search loop for `pass` on `[0, 1]`. -/
def existsSearchPredGo (pass prune : SInterval → Bool) :
    Nat → List (Int × Int) → List (Int × Int) → Option (Int × Int)
  | 0, _, _ => none
  | steps + 1, front, back =>
      match popQueue front back with
      | none => none
      | some ((a, b), front', back') =>
          if pass (cellInterval a b) then some (a, b)
          else if pass (SInterval.point a) then some (a, a)
          else if pass (SInterval.point b) then some (b, b)
          else if prune (cellInterval a b) then
            existsSearchPredGo pass prune steps front' back'
          else if a + 1 < b then
            let m := (a + b) / 2
            if pass (SInterval.point m) then some (m, m)
            else existsSearchPredGo pass prune steps front' ((m, b) :: (a, m) :: back')
          else
            existsSearchPredGo pass prune steps front' back'

/-- Parameterized BFS search for a witness cell inside `[0, 1]`. -/
def existsSearchPred (p maxSteps : Nat) (pass prune : SInterval → Bool) :
    Option (Int × Int) :=
  existsSearchPredGo pass prune maxSteps [(0, BinaryGrid.scale p)] []

private theorem existsSearchPredGo_cert {p : Nat} {pass prune : SInterval → Bool}
    {steps : Nat} {front back : List (Int × Int)} {c : Int × Int}
    (hfront : ∀ q ∈ front, 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ BinaryGrid.scale p)
    (hback : ∀ q ∈ back, 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ BinaryGrid.scale p)
    (hres : existsSearchPredGo pass prune steps front back = some c) :
    0 ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ BinaryGrid.scale p ∧ pass (cellInterval c.1 c.2) = true := by
  induction steps generalizing front back with
  | zero => simp [existsSearchPredGo] at hres
  | succ s ih =>
      unfold existsSearchPredGo at hres
      cases hpop : popQueue front back with
      | none => rw [hpop] at hres; simp at hres
      | some item =>
          rw [hpop] at hres
          rcases item with ⟨⟨a, b⟩, front', back'⟩
          obtain ⟨hcell, hfront', hback'⟩ := popQueue_bounds hfront hback hpop
          dsimp only at hres
          split at hres
          · rename_i hp
            simp only [Option.some.injEq] at hres; subst hres
            exact ⟨hcell.1, hcell.2.1, hcell.2.2, hp⟩
          · split at hres
            · rename_i hp
              simp only [Option.some.injEq] at hres; subst hres
              exact ⟨hcell.1, le_rfl, hcell.2.1.trans hcell.2.2, hp⟩
            · split at hres
              · rename_i hp
                simp only [Option.some.injEq] at hres; subst hres
                exact ⟨hcell.1.trans hcell.2.1, le_rfl, hcell.2.2, hp⟩
              · split at hres
                · exact ih hfront' hback' hres
                · split at hres
                  · rename_i hsplit
                    let m := (a + b) / 2
                    have hm1 : a ≤ m := by omega
                    have hm2 : m ≤ b := by omega
                    split at hres
                    · rename_i hp
                      simp only [Option.some.injEq] at hres; subst hres
                      exact ⟨hcell.1.trans hm1, le_rfl, hm2.trans hcell.2.2, hp⟩
                    · refine ih hfront' ?_ hres
                      intro q hq
                      rcases List.mem_cons.mp hq with rfl | hq
                      · exact ⟨hcell.1.trans hm1, hm2, hcell.2.2⟩
                      · rcases List.mem_cons.mp hq with rfl | hq
                        · exact ⟨hcell.1, hm1, hm2.trans hcell.2.2⟩
                        · exact hback' q hq
                  · exact ih hfront' hback' hres

private theorem existsSearchPred_cert {p maxSteps : Nat} {pass prune : SInterval → Bool}
    {c : Int × Int}
    (hres : existsSearchPred p maxSteps pass prune = some c) :
    0 ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ BinaryGrid.scale p ∧ pass (cellInterval c.1 c.2) = true := by
  apply existsSearchPredGo_cert _ (fun _ h => by simp at h) hres
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨le_rfl, (BinaryGrid.scale_pos p).le, le_rfl⟩

/-- Breadth-first branch-and-prune search for a positive witness cell `(a, b)` inside `[0, 1]`. -/
def exists01Search (p maxSteps : Nat) (f : SInterval → SInterval) : Option (Int × Int) :=
  existsSearchPred p maxSteps (fun I => (f I).isPos) (fun I => (f I).hi.isNonpos)

/-- Every witness cell found by `exists01Search` passes `exists01Cert`. -/
theorem exists01Search_cert {p maxSteps : Nat} {f : SInterval → SInterval} {c : Int × Int}
    (hres : exists01Search p maxSteps f = some c) :
    exists01Cert p c f = true := by
  obtain ⟨h0, h12, h2, hp⟩ := existsSearchPred_cert hres
  simp [exists01Cert, h0, h12, h2, hp]

/-- Soundness of `exists01Search`. -/
theorem exists01Search_sound {p maxSteps : Nat} {fI : SInterval → SInterval} {f : ℝ → ℝ}
    {c : Int × Int}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hres : exists01Search p maxSteps fI = some c) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x :=
  exists01Cert_sound hf (exists01Search_cert hres)

/-- Branch-and-bound candidate cell carrying grid endpoints and value enclosure. -/
structure MaxCell where
  lo : Int
  hi : Int
  val : SInterval
  deriving DecidableEq

/-- Priority comparison for best-first branch-and-bound: higher `val.hi`, tie-broken by width. -/
def betterCell (a b : MaxCell) : Bool :=
  b.val.hi.blt a.val.hi || (a.val.hi == b.val.hi && b.hi - b.lo < a.hi - a.lo)

/-- Extract the highest-priority cell from `work`. -/
def removeBestCell : List MaxCell → Option (MaxCell × List MaxCell)
  | [] => none
  | [x] => some (x, [])
  | x :: y :: xs =>
      match removeBestCell (y :: xs) with
      | none => some (x, y :: xs)
      | some (b, rest) =>
          if betterCell x b then some (x, y :: xs)
          else some (b, x :: rest)

private theorem removeBestCell_mem_iff {work : List MaxCell} {best : MaxCell}
    {rest : List MaxCell} (h : removeBestCell work = some (best, rest)) :
    ∀ c, c ∈ work ↔ c = best ∨ c ∈ rest := by
  induction work generalizing best rest with
  | nil => simp [removeBestCell] at h
  | cons x tl ih =>
      cases tl with
      | nil =>
          simp only [removeBestCell, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          intro c; simp
      | cons y xs =>
          unfold removeBestCell at h
          cases hrec : removeBestCell (y :: xs) with
          | none =>
              rw [hrec] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              intro c; simp
          | some pair =>
              rw [hrec] at h
              rcases pair with ⟨b, r⟩
              dsimp only at h
              split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                intro c; simp
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                intro c
                have ihc := ih hrec c
                simp only [List.mem_cons] at ihc ⊢
                tauto

private theorem removeBestCell_eq_none {work : List MaxCell}
    (h : removeBestCell work = none) : work = [] := by
  cases work with
  | nil => rfl
  | cons x tl =>
      cases tl with
      | nil => simp [removeBestCell] at h
      | cons y xs =>
          unfold removeBestCell at h
          cases hrec : removeBestCell (y :: xs) with
          | none => rw [hrec] at h; simp at h
          | some pair =>
              rw [hrec] at h
              dsimp only at h
              split at h <;> simp at h

/-- Insert a processed cell into `work` (if splittable) or `done` (if irreducible),
    unless pruned by `val.hi < bestLo`. -/
def insertCellWork (c : MaxCell) (bestLo : EBound) (work done : List MaxCell) :
    List MaxCell × List MaxCell :=
  if c.val.hi.blt bestLo then (work, done)
  else if c.lo + 1 < c.hi then (c :: work, done)
  else (work, c :: done)

private theorem insertCellWork_mem {c : MaxCell} {bestLo : EBound}
    {work done work' done' : List MaxCell}
    (h : insertCellWork c bestLo work done = (work', done')) :
    (∀ q ∈ work' ++ done', q = c ∨ q ∈ work ++ done) ∧
    (∀ q ∈ work ++ done, q ∈ work' ++ done') ∧
    ((c.val.hi.blt bestLo = false) → c ∈ work' ++ done') := by
  unfold insertCellWork at h
  split at h
  · rename_i hlt
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ hq => Or.inr hq, fun _ hq => hq, fun hf => by simp [hlt] at hf⟩
  · rename_i hnlt
    have hnlt' : c.val.hi.blt bestLo = false := by simpa using hnlt
    split at h
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨fun q hq => ?_, fun q hq => ?_, fun _ => by simp⟩
      · simp at hq ⊢; tauto
      · simp at hq ⊢; tauto
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨fun q hq => ?_, fun q hq => ?_, fun _ => by simp⟩
      · simp at hq ⊢; tauto
      · simp at hq ⊢; tauto

/-- Derivative-free best-first branch-and-bound maximization loop over `[0, 1]`. -/
def bnbSup01Go (f : SInterval → SInterval) :
    Nat → EBound → List MaxCell → List MaxCell → EBound × List MaxCell
  | 0, bestLo, work, done =>
      (bestLo, (work ++ done).filter (fun c => !c.val.hi.blt bestLo))
  | steps + 1, bestLo, work, done =>
      match removeBestCell work with
      | none => (bestLo, done.filter (fun c => !c.val.hi.blt bestLo))
      | some (best, rest) =>
          if best.val.hi.blt bestLo then
            bnbSup01Go f steps bestLo rest done
          else if best.lo + 1 < best.hi then
            let m := (best.lo + best.hi) / 2
            let bestLo' := EBound.max bestLo (f (SInterval.point m)).lo
            let (w1, d1) := insertCellWork ⟨best.lo, m, f (cellInterval best.lo m)⟩ bestLo' rest done
            let (w2, d2) := insertCellWork ⟨m, best.hi, f (cellInterval m best.hi)⟩ bestLo' w1 d1
            bnbSup01Go f steps bestLo' w2 d2
          else
            bnbSup01Go f steps bestLo rest (best :: done)

/-- Entry point for derivative-free branch-and-bound supremum enclosure on `[0, 1]`. -/
def bnbSup01 (p maxSteps : Nat) (f : SInterval → SInterval) : EBound × List MaxCell :=
  let bestLo0 := EBound.max (f (SInterval.point 0)).lo (f (SInterval.point (BinaryGrid.scale p))).lo
  let c0 : MaxCell := ⟨0, BinaryGrid.scale p, f (cellInterval 0 (BinaryGrid.scale p))⟩
  let (w0, d0) := insertCellWork c0 bestLo0 [] []
  bnbSup01Go f maxSteps bestLo0 w0 d0

private def SupCellInv (p : Nat) (fI : SInterval → SInterval) (c : MaxCell) : Prop :=
  0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ BinaryGrid.scale p ∧ c.val = fI (cellInterval c.lo c.hi)

private theorem ebound_max_cases (a b : EBound) :
    EBound.max a b = a ∨ EBound.max a b = b := by
  cases a <;> cases b <;> simp [EBound.max]
  exact le_total _ _

private theorem ebound_le_max_left (p : Nat) (a b : EBound) :
    a.toEReal p ≤ (EBound.max a b).toEReal p := by
  rw [EBound.toEReal_max]
  exact le_max_left _ _

private theorem ebound_max_isPos {a b : EBound} (h : (EBound.max a b).isPos = true) :
    a.isPos = true ∨ b.isPos = true := by
  cases a <;> cases b <;> simp [EBound.max, EBound.isPos] at h ⊢ <;> exact h

private theorem bnbSup01Go_sound {p : Nat} {f : ℝ → ℝ} {fI : SInterval → SInterval}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    {steps : Nat} {bestLo : EBound} {work done : List MaxCell}
    (hwit : ∃ z : Int, 0 ≤ z ∧ z ≤ BinaryGrid.scale p ∧
      bestLo.toEReal p ≤ (f (BinaryGrid.value p z) : EReal))
    (hcells : ∀ c ∈ work ++ done, SupCellInv p fI c)
    (hcov : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (f x : EReal) < bestLo.toEReal p ∨
        ∃ c ∈ work ++ done, x ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi)) :
    let res := bnbSup01Go fI steps bestLo work done
    (∃ z : Int, 0 ≤ z ∧ z ≤ BinaryGrid.scale p ∧
      res.1.toEReal p ≤ (f (BinaryGrid.value p z) : EReal)) ∧
    (∀ c ∈ res.2, SupCellInv p fI c) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      (f x : EReal) < res.1.toEReal p ∨
        ∃ c ∈ res.2, x ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi)) := by
  induction steps generalizing bestLo work done with
  | zero =>
      simp only [bnbSup01Go]
      refine ⟨hwit, fun c hc => hcells c (List.mem_filter.mp hc).1, fun x hx => ?_⟩
      rcases hcov x hx with hlt | ⟨c, hc_mem, hxc⟩
      · left; exact hlt
      · by_cases hpr : c.val.hi.blt bestLo = true
        · left
          have hinv := hcells c hc_mem
          have hmem := hf (cellInterval c.lo c.hi) x ((mem_cellInterval_iff p x c.lo c.hi).2 hxc)
          rw [← hinv.2.2.2] at hmem
          exact hmem.2.trans_lt ((EBound.blt_iff p c.val.hi bestLo).1 hpr)
        · right
          exact ⟨c, List.mem_filter.mpr ⟨hc_mem, by simpa using hpr⟩, hxc⟩
  | succ s ih =>
      unfold bnbSup01Go
      cases hrem : removeBestCell work with
      | none =>
          simp only []
          have hwork_nil : work = [] := removeBestCell_eq_none hrem
          subst hwork_nil
          simp only [List.nil_append] at hcells hcov
          refine ⟨hwit, fun c hc => hcells c (List.mem_filter.mp hc).1, fun x hx => ?_⟩
          rcases hcov x hx with hlt | ⟨c, hc_mem, hxc⟩
          · left; exact hlt
          · by_cases hpr : c.val.hi.blt bestLo = true
            · left
              have hinv := hcells c hc_mem
              have hmem := hf (cellInterval c.lo c.hi) x ((mem_cellInterval_iff p x c.lo c.hi).2 hxc)
              rw [← hinv.2.2.2] at hmem
              exact hmem.2.trans_lt ((EBound.blt_iff p c.val.hi bestLo).1 hpr)
            · right
              exact ⟨c, List.mem_filter.mpr ⟨hc_mem, by simpa using hpr⟩, hxc⟩
      | some pair =>
          rcases pair with ⟨best, rest⟩
          dsimp only
          have hperm := removeBestCell_mem_iff hrem
          have hbest_work : best ∈ work := (hperm best).mpr (Or.inl rfl)
          have hbest_inv := hcells best (List.mem_append_left done hbest_work)
          have hrest_inv : ∀ c ∈ rest ++ done, SupCellInv p fI c := fun c hc => by
            rcases List.mem_append.mp hc with hcr | hcd
            · exact hcells c (List.mem_append_left done ((hperm c).mpr (Or.inr hcr)))
            · exact hcells c (List.mem_append_right work hcd)
          by_cases hprune : best.val.hi.blt bestLo = true
          · simp only [hprune, ↓reduceIte]
            apply ih hwit hrest_inv
            intro x hx
            rcases hcov x hx with hlt | ⟨c, hc_mem, hxc⟩
            · left; exact hlt
            · rcases List.mem_append.mp hc_mem with hcw | hcd
              · rcases (hperm c).mp hcw with hcb | hcr
                · subst hcb
                  left
                  have hmem := hf (cellInterval c.lo c.hi) x ((mem_cellInterval_iff p x c.lo c.hi).2 hxc)
                  rw [← hbest_inv.2.2.2] at hmem
                  exact hmem.2.trans_lt ((EBound.blt_iff p c.val.hi bestLo).1 hprune)
                · right; exact ⟨c, List.mem_append_left done hcr, hxc⟩
              · right; exact ⟨c, List.mem_append_right rest hcd, hxc⟩
          · simp only [hprune, Bool.false_eq_true, ↓reduceIte]
            by_cases hsplit : best.lo + 1 < best.hi
            · simp only [hsplit, ↓reduceIte]
              set m := (best.lo + best.hi) / 2
              have hm1 : best.lo ≤ m := by omega
              have hm2 : m ≤ best.hi := by omega
              set bestLo' := EBound.max bestLo (fI (SInterval.point m)).lo
              set c1 : MaxCell := ⟨best.lo, m, fI (cellInterval best.lo m)⟩
              set c2 : MaxCell := ⟨m, best.hi, fI (cellInterval m best.hi)⟩
              rcases hins1 : insertCellWork c1 bestLo' rest done with ⟨w1, d1⟩
              rcases hins2 : insertCellWork c2 bestLo' w1 d1 with ⟨w2, d2⟩
              have him1 := insertCellWork_mem hins1
              have him2 := insertCellWork_mem hins2
              have hwit' : ∃ z : Int, 0 ≤ z ∧ z ≤ BinaryGrid.scale p ∧
                  bestLo'.toEReal p ≤ (f (BinaryGrid.value p z) : EReal) := by
                rcases ebound_max_cases bestLo (fI (SInterval.point m)).lo with heq | heq
                · rcases hwit with ⟨z, hz0, hz1, hfz⟩
                  exact ⟨z, hz0, hz1, by simpa [bestLo', heq] using hfz⟩
                · have hpt := hf (SInterval.point m) (BinaryGrid.value p m)
                    ((SInterval.mem_point_iff p (BinaryGrid.value p m) m).2 rfl)
                  exact ⟨m, hbest_inv.1.trans hm1, hm2.trans hbest_inv.2.2.1,
                    by simpa [bestLo', heq] using hpt.1⟩
              have hc1_inv : SupCellInv p fI c1 :=
                ⟨hbest_inv.1, hm1, hm2.trans hbest_inv.2.2.1, rfl⟩
              have hc2_inv : SupCellInv p fI c2 :=
                ⟨hbest_inv.1.trans hm1, hm2, hbest_inv.2.2.1, rfl⟩
              have hcells' : ∀ c ∈ w2 ++ d2, SupCellInv p fI c := fun c hc => by
                rcases him2.1 c hc with rfl | h1
                · exact hc2_inv
                · rcases him1.1 c h1 with rfl | hrest
                  · exact hc1_inv
                  · exact hrest_inv c hrest
              apply ih hwit' hcells'
              intro x hx
              have hle_best : bestLo.toEReal p ≤ bestLo'.toEReal p :=
                ebound_le_max_left p bestLo _
              rcases hcov x hx with hlt | ⟨c, hc_mem, hxc⟩
              · left; exact lt_of_lt_of_le hlt hle_best
              · rcases List.mem_append.mp hc_mem with hcw | hcd
                · rcases (hperm c).mp hcw with hcb | hcr
                  · subst hcb
                    rcases le_total x (BinaryGrid.value p m) with hxm | hmx
                    · by_cases hpr1 : c1.val.hi.blt bestLo' = true
                      · left
                        have hmem := hf (cellInterval c.lo m) x
                          ((mem_cellInterval_iff p x c.lo m).2 ⟨hxc.1, hxm⟩)
                        exact hmem.2.trans_lt ((EBound.blt_iff p c1.val.hi bestLo').1 hpr1)
                      · right
                        exact ⟨c1, him2.2.1 c1 (him1.2.2 (by simpa using hpr1)), ⟨hxc.1, hxm⟩⟩
                    · by_cases hpr2 : c2.val.hi.blt bestLo' = true
                      · left
                        have hmem := hf (cellInterval m c.hi) x
                          ((mem_cellInterval_iff p x m c.hi).2 ⟨hmx, hxc.2⟩)
                        exact hmem.2.trans_lt ((EBound.blt_iff p c2.val.hi bestLo').1 hpr2)
                      · right
                        exact ⟨c2, him2.2.2 (by simpa using hpr2), ⟨hmx, hxc.2⟩⟩
                  · right; exact ⟨c, him2.2.1 c (him1.2.1 c (List.mem_append_left done hcr)), hxc⟩
                · right; exact ⟨c, him2.2.1 c (him1.2.1 c (List.mem_append_right rest hcd)), hxc⟩
            · simp only [hsplit, ↓reduceIte]
              have hcells' : ∀ c ∈ rest ++ (best :: done), SupCellInv p fI c := fun c hc => by
                rcases List.mem_append.mp hc with hcr | hcd
                · exact hrest_inv c (List.mem_append_left done hcr)
                · rcases List.mem_cons.mp hcd with rfl | hcd'
                  · exact hbest_inv
                  · exact hrest_inv c (List.mem_append_right rest hcd')
              apply ih hwit hcells'
              intro x hx
              rcases hcov x hx with hlt | ⟨c, hc_mem, hxc⟩
              · left; exact hlt
              · rcases List.mem_append.mp hc_mem with hcw | hcd
                · rcases (hperm c).mp hcw with hcb | hcr
                  · subst hcb; right; exact ⟨c, by simp, hxc⟩
                  · right; exact ⟨c, by simp [hcr], hxc⟩
                · right; exact ⟨c, by simp [hcd], hxc⟩

private theorem bnbSup01_sound {p maxSteps : Nat} {f : ℝ → ℝ} {fI : SInterval → SInterval}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I)) :
    let res := bnbSup01 p maxSteps fI
    (∃ z : Int, 0 ≤ z ∧ z ≤ BinaryGrid.scale p ∧
      res.1.toEReal p ≤ (f (BinaryGrid.value p z) : EReal)) ∧
    (∀ c ∈ res.2, SupCellInv p fI c) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      (f x : EReal) < res.1.toEReal p ∨
        ∃ c ∈ res.2, x ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi)) := by
  unfold bnbSup01
  dsimp only
  set bestLo0 := EBound.max (fI (SInterval.point 0)).lo (fI (SInterval.point (BinaryGrid.scale p))).lo
  set c0 : MaxCell := ⟨0, BinaryGrid.scale p, fI (cellInterval 0 (BinaryGrid.scale p))⟩
  rcases hins0 : insertCellWork c0 bestLo0 [] [] with ⟨w0, d0⟩
  have him0 := insertCellWork_mem hins0
  have hwit0 : ∃ z : Int, 0 ≤ z ∧ z ≤ BinaryGrid.scale p ∧
      bestLo0.toEReal p ≤ (f (BinaryGrid.value p z) : EReal) := by
    rcases ebound_max_cases (fI (SInterval.point 0)).lo
        (fI (SInterval.point (BinaryGrid.scale p))).lo with heq | heq
    · have hpt := hf (SInterval.point 0) (BinaryGrid.value p 0)
        ((SInterval.mem_point_iff p (BinaryGrid.value p 0) 0).2 rfl)
      exact ⟨0, le_rfl, (BinaryGrid.scale_pos p).le, by simpa [bestLo0, heq] using hpt.1⟩
    · have hpt := hf (SInterval.point (BinaryGrid.scale p))
        (BinaryGrid.value p (BinaryGrid.scale p))
        ((SInterval.mem_point_iff p (BinaryGrid.value p (BinaryGrid.scale p)) (BinaryGrid.scale p)).2 rfl)
      exact ⟨BinaryGrid.scale p, (BinaryGrid.scale_pos p).le, le_rfl,
        by simpa [bestLo0, heq] using hpt.1⟩
  have hcells0 : ∀ c ∈ w0 ++ d0, SupCellInv p fI c := fun c hc => by
    rcases him0.1 c hc with rfl | hnil
    · exact ⟨le_rfl, (BinaryGrid.scale_pos p).le, le_rfl, rfl⟩
    · simp at hnil
  apply bnbSup01Go_sound hf hwit0 hcells0
  intro x hx
  have hxc0 : x ∈ Set.Icc (BinaryGrid.value p c0.lo) (BinaryGrid.value p c0.hi) := by
    simpa [c0, BinaryGrid.value_zero, BinaryGrid.value_scale] using hx
  by_cases hpr : c0.val.hi.blt bestLo0 = true
  · left
    have hmem := hf (cellInterval 0 (BinaryGrid.scale p)) x
      ((mem_cellInterval_iff p x 0 (BinaryGrid.scale p)).2 hxc0)
    exact hmem.2.trans_lt ((EBound.blt_iff p c0.val.hi bestLo0).1 hpr)
  · right
    exact ⟨c0, him0.2.2 (by simpa using hpr), hxc0⟩

/-- Smooth-boolean wrapper for existential positivity `∃ x ∈ [0, 1], 0 < f x`:
    encloses `sSup (f '' Set.Icc 0 1)` via branch-and-bound so that `isPos` certifies
    `∃ x ∈ [0, 1], 0 < f x` and `isNeg` certifies `∀ x ∈ [0, 1], f x < 0`. -/
def exists01 (p maxSteps : Nat) (f : SInterval → SInterval) : SInterval :=
  let (bestLo, survivors) := bnbSup01 p maxSteps f
  let valHull := survivors.foldl (fun acc c => SInterval.union acc c.val) SInterval.empty
  valHull.join ⟨bestLo, .posInf⟩

/-- Smooth-boolean wrapper for universal positivity `∀ x ∈ [0, 1], 0 < f x` via exact
    negation duality on `exists01`, enclosing `sInf (f '' Set.Icc 0 1)`. -/
def forall01 (p maxSteps : Nat) (f : SInterval → SInterval) : SInterval :=
  SInterval.neg (exists01 p maxSteps (fun I => SInterval.neg (f I)))

theorem exists01_sound_pos {p maxSteps : Nat} {fI : SInterval → SInterval} {f : ℝ → ℝ}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hpos : (exists01 p maxSteps fI).isPos = true) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x := by
  have hbnb := bnbSup01_sound (p := p) (maxSteps := maxSteps) hf
  obtain ⟨⟨z, hz0, hz1, hfz⟩, hcells, hcov⟩ := hbnb
  set res := bnbSup01 p maxSteps fI
  set valHull := res.2.foldl (fun acc c => SInterval.union acc c.val) SInterval.empty
  have hlo : (valHull.lo.max res.1).isPos = true := by
    simpa [exists01, res, valHull, SInterval.join, SInterval.isPos] using hpos
  rcases ebound_max_isPos hlo with hhull_pos | hbest_pos
  · have hz_01 : BinaryGrid.value p z ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 z).2 hz0,
       by simpa [BinaryGrid.value_scale] using (BinaryGrid.value_le_value_iff p z (BinaryGrid.scale p)).2 hz1⟩
    have hnot : ¬ ((f (BinaryGrid.value p z) : EReal) < res.1.toEReal p) := not_lt_of_ge hfz
    obtain ⟨c, hc_mem, hzc⟩ := (hcov _ hz_01).resolve_left hnot
    have hc_inv := hcells c hc_mem
    have hx_01 : BinaryGrid.value p c.lo ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 c.lo).2 hc_inv.1,
       by simpa [BinaryGrid.value_scale] using
         (BinaryGrid.value_le_value_iff p c.lo (BinaryGrid.scale p)).2 (hc_inv.2.1.trans hc_inv.2.2.1)⟩
    have hmem_c : SInterval.mem p (f (BinaryGrid.value p c.lo)) c.val := by
      rw [hc_inv.2.2.2]
      apply hf (cellInterval c.lo c.hi) (BinaryGrid.value p c.lo)
      rw [mem_cellInterval_iff]
      exact ⟨le_rfl, (BinaryGrid.value_le_value_iff p c.lo c.hi).2 hc_inv.2.1⟩
    have hmem_hull : SInterval.mem p (f (BinaryGrid.value p c.lo)) valHull :=
      mem_foldl_union (fun c : MaxCell => c.val) res.2 SInterval.empty (Or.inr ⟨c, hc_mem, hmem_c⟩)
    exact ⟨BinaryGrid.value p c.lo, hx_01, SInterval.pos_of_isPos hhull_pos hmem_hull⟩
  · have hz_01 : BinaryGrid.value p z ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 z).2 hz0,
       by simpa [BinaryGrid.value_scale] using (BinaryGrid.value_le_value_iff p z (BinaryGrid.scale p)).2 hz1⟩
    have hmem : SInterval.mem p (f (BinaryGrid.value p z)) ⟨res.1, .posInf⟩ := ⟨hfz, by simp⟩
    have hisPos : (⟨res.1, .posInf⟩ : SInterval).isPos = true := hbest_pos
    exact ⟨BinaryGrid.value p z, hz_01, SInterval.pos_of_isPos hisPos hmem⟩

/-- Every point `x ∈ [0, 1]` satisfies `f x < 0` when `exists01` returns a negative interval. -/
theorem exists01_sound_neg_strict {p maxSteps : Nat} {fI : SInterval → SInterval} {f : ℝ → ℝ}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hneg : (exists01 p maxSteps fI).isNeg = true) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x < 0 := by
  have hbnb := bnbSup01_sound (p := p) (maxSteps := maxSteps) hf
  obtain ⟨⟨z, hz0, hz1, hfz⟩, hcells, hcov⟩ := hbnb
  set res := bnbSup01 p maxSteps fI
  set valHull := res.2.foldl (fun acc c => SInterval.union acc c.val) SInterval.empty
  have hmin_posInf : valHull.hi.min EBound.posInf = valHull.hi := by
    cases valHull.hi <;> rfl
  have hhull_neg : valHull.isNeg = true := by
    have h := hneg
    simp only [exists01, res, valHull, SInterval.join, SInterval.isNeg, hmin_posInf] at h
    exact h
  have hz_01 : BinaryGrid.value p z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 z).2 hz0,
     by simpa [BinaryGrid.value_scale] using (BinaryGrid.value_le_value_iff p z (BinaryGrid.scale p)).2 hz1⟩
  have hnot : ¬ ((f (BinaryGrid.value p z) : EReal) < res.1.toEReal p) := not_lt_of_ge hfz
  obtain ⟨cStar, hcStar_mem, hzcStar⟩ := (hcov _ hz_01).resolve_left hnot
  have hcStar_inv := hcells cStar hcStar_mem
  have hz_cStar : SInterval.mem p (f (BinaryGrid.value p z)) cStar.val := by
    rw [hcStar_inv.2.2.2]
    exact hf (cellInterval cStar.lo cStar.hi) _ ((mem_cellInterval_iff p _ cStar.lo cStar.hi).2 hzcStar)
  have hz_hull : SInterval.mem p (f (BinaryGrid.value p z)) valHull :=
    mem_foldl_union (fun c : MaxCell => c.val) res.2 SInterval.empty (Or.inr ⟨cStar, hcStar_mem, hz_cStar⟩)
  have hfz_lt0 : f (BinaryGrid.value p z) < 0 := SInterval.neg_of_isNeg hhull_neg hz_hull
  intro x hx
  rcases hcov x hx with hlt | ⟨c, hc_mem, hxc⟩
  · have hltE : (f x : EReal) < (f (BinaryGrid.value p z) : EReal) := lt_of_lt_of_le hlt hfz
    have hltR : f x < f (BinaryGrid.value p z) := by exact_mod_cast hltE
    exact hltR.trans hfz_lt0
  · have hc_inv := hcells c hc_mem
    have hx_c : SInterval.mem p (f x) c.val := by
      rw [hc_inv.2.2.2]
      exact hf (cellInterval c.lo c.hi) x ((mem_cellInterval_iff p x c.lo c.hi).2 hxc)
    have hx_hull : SInterval.mem p (f x) valHull :=
      mem_foldl_union (fun c : MaxCell => c.val) res.2 SInterval.empty (Or.inr ⟨c, hc_mem, hx_c⟩)
    exact SInterval.neg_of_isNeg hhull_neg hx_hull

theorem exists01_sound_neg {p maxSteps : Nat} {fI : SInterval → SInterval} {f : ℝ → ℝ}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hneg : (exists01 p maxSteps fI).isNeg = true) :
    ¬ (∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) := by
  rintro ⟨x, hx, hfx⟩
  exact not_lt_of_gt hfx (exists01_sound_neg_strict hf hneg x hx)

private theorem ebound_neg_isPos_iff (b : EBound) : b.neg.isPos = true ↔ b.isNeg = true := by
  cases b <;> simp [EBound.neg, EBound.isPos, EBound.isNeg]

private theorem ebound_neg_isNeg_iff (b : EBound) : b.neg.isNeg = true ↔ b.isPos = true := by
  cases b <;> simp [EBound.neg, EBound.isPos, EBound.isNeg]

theorem forall01_sound_pos {p maxSteps : Nat} {fI : SInterval → SInterval} {f : ℝ → ℝ}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hpos : (forall01 p maxSteps fI).isPos = true) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x := by
  have hneg : (exists01 p maxSteps (fun I => SInterval.neg (fI I))).isNeg = true := by
    change (exists01 p maxSteps (fun I => SInterval.neg (fI I))).hi.neg.isPos = true at hpos
    exact (ebound_neg_isPos_iff _).mp hpos
  have hlt := exists01_sound_neg_strict (f := fun x => -f x) (fun I x hx => SInterval.mem_neg (hf I x hx)) hneg
  intro x hx
  exact neg_lt_zero.mp (hlt x hx)

/-- Soundness of negative `forall01`: not every `x ∈ [0, 1]` satisfies `0 < f x`. -/
theorem forall01_sound_neg {p maxSteps : Nat} {fI : SInterval → SInterval} {f : ℝ → ℝ}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hneg : (forall01 p maxSteps fI).isNeg = true) :
    ¬ (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) := by
  have hpos : (exists01 p maxSteps (fun I => SInterval.neg (fI I))).isPos = true := by
    change (exists01 p maxSteps (fun I => SInterval.neg (fI I))).lo.neg.isNeg = true at hneg
    exact (ebound_neg_isNeg_iff _).mp hneg
  obtain ⟨x, hx, hfx⟩ := exists01_sound_pos (f := fun x => -f x) (fun I x hx => SInterval.mem_neg (hf I x hx)) hpos
  intro hall
  exact not_lt_of_gt (hall x hx) (neg_pos.mp hfx)

/-! ### Global Optimization on `[0, 1]` (`max01`, `min01`, `argmax01`, `argmin01`) -/

private theorem monotoneOn_of_soundAt_nonneg {p : Nat} {a b : Int} {j : Carrier [1]} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hj : ∀ t₀ ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
      SoundAt p [1] j (t₀, ()) (fun (t, _) => f t))
    (hsm : j.smooth = true)
    (hnn : (j.get ⟨1, by omega⟩).lo.isNonneg = true) :
    MonotoneOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
  · intro x hx
    have hx_icc := interior_subset hx
    have hcd : ContDiffAt ℝ 1 f x := ((hj x hx_icc).2 hsm).2.1.self_of_nhds
    exact (hcd.differentiableAt one_ne_zero).differentiableWithinAt
  · intro x hx
    have hx_icc := interior_subset hx
    have hd : SInterval.mem p (deriv f x) (j.get ⟨1, by omega⟩) := by
      simpa [SoundAt, taylorCoeff_one] using ((hj x hx_icc).2 hsm).2.2 ⟨1, by omega⟩
    exact nonneg_of_lo_isNonneg hnn hd

private theorem antitoneOn_of_soundAt_nonpos {p : Nat} {a b : Int} {j : Carrier [1]} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hj : ∀ t₀ ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
      SoundAt p [1] j (t₀, ()) (fun (t, _) => f t))
    (hsm : j.smooth = true)
    (hnp : (j.get ⟨1, by omega⟩).hi.isNonpos = true) :
    AntitoneOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
  · intro x hx
    have hx_icc := interior_subset hx
    have hcd : ContDiffAt ℝ 1 f x := ((hj x hx_icc).2 hsm).2.1.self_of_nhds
    exact (hcd.differentiableAt one_ne_zero).differentiableWithinAt
  · intro x hx
    have hx_icc := interior_subset hx
    have hd : SInterval.mem p (deriv f x) (j.get ⟨1, by omega⟩) := by
      simpa [SoundAt, taylorCoeff_one] using ((hj x hx_icc).2 hsm).2.2 ⟨1, by omega⟩
    exact nonpos_of_hi_isNonpos hnp hd

private theorem strictMonoOn_of_soundAt_pos {p : Nat} {a b : Int} {j : Carrier [1]} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hj : ∀ t₀ ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
      SoundAt p [1] j (t₀, ()) (fun (t, _) => f t))
    (hsm : j.smooth = true)
    (hpos : (j.get ⟨1, by omega⟩).isPos = true) :
    StrictMonoOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
  intro x hx
  have hx_icc := interior_subset hx
  have hd : SInterval.mem p (deriv f x) (j.get ⟨1, by omega⟩) := by
    simpa [SoundAt, taylorCoeff_one] using ((hj x hx_icc).2 hsm).2.2 ⟨1, by omega⟩
  exact SInterval.pos_of_isPos hpos hd

private theorem strictAntiOn_of_soundAt_neg {p : Nat} {a b : Int} {j : Carrier [1]} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)))
    (hj : ∀ t₀ ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
      SoundAt p [1] j (t₀, ()) (fun (t, _) => f t))
    (hsm : j.smooth = true)
    (hneg : (j.get ⟨1, by omega⟩).isNeg = true) :
    StrictAntiOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
  intro x hx
  have hx_icc := interior_subset hx
  have hd : SInterval.mem p (deriv f x) (j.get ⟨1, by omega⟩) := by
    simpa [SoundAt, taylorCoeff_one] using ((hj x hx_icc).2 hsm).2.2 ⟨1, by omega⟩
  exact SInterval.neg_of_isNeg hneg hd

/-- Pointwise enclosure joining `f` and order-0 jet value at grid point `z`. -/
def pointEval (f : SInterval → SInterval) (f1 : SInterval → Carrier [1]) (z : Int) :
    SInterval :=
  let pt := SInterval.point z
  (f pt).join ((f1 pt).get ⟨0, Nat.zero_lt_succ 1⟩)

private theorem mem_pointEval {p : Nat} {f : ℝ → ℝ} {fI : SInterval → SInterval}
    {f1 : SInterval → Carrier [1]}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f t))
    (z : Int) :
    SInterval.mem p (f (BinaryGrid.value p z)) (pointEval fI f1 z) := by
  have hpt : SInterval.mem p (BinaryGrid.value p z) (SInterval.point z) := by
    rw [SInterval.mem_point_iff]
  exact SInterval.mem_join (hfI _ _ hpt) (hf1 _ _ hpt).1

/-- Evaluate a cell `[a, b]` with monotonicity collapse and best-known lower bound update. -/
def processCell (strictCollapse : Bool) (f : SInterval → SInterval)
    (f1 : SInterval → Carrier [1]) (bestLo : EBound) (a b : Int) : EBound × MaxCell :=
  if a = b then
    let va := pointEval f f1 a
    (EBound.max bestLo va.lo, ⟨a, a, va⟩)
  else
    let I := cellInterval a b
    let j := f1 I
    let valRaw := (f I).join (j.get ⟨0, Nat.zero_lt_succ 1⟩)
    let d1 := j.get ⟨1, by omega⟩
    if j.smooth && d1.isPos then
      let vb := pointEval f f1 b
      (EBound.max bestLo vb.lo, ⟨b, b, vb.join valRaw⟩)
    else if j.smooth && d1.isNeg then
      let va := pointEval f f1 a
      (EBound.max bestLo va.lo, ⟨a, a, va.join valRaw⟩)
    else if j.smooth && d1.lo.isNonneg then
      let vb := pointEval f f1 b
      let bestLo' := EBound.max bestLo vb.lo
      if !strictCollapse then
        (bestLo', ⟨b, b, vb.join valRaw⟩)
      else
        (bestLo', ⟨a, b, ⟨valRaw.lo, valRaw.hi.min vb.hi⟩⟩)
    else if j.smooth && d1.hi.isNonpos then
      let va := pointEval f f1 a
      let bestLo' := EBound.max bestLo va.lo
      if !strictCollapse then
        (bestLo', ⟨a, a, va.join valRaw⟩)
      else
        (bestLo', ⟨a, b, ⟨valRaw.lo, valRaw.hi.min va.hi⟩⟩)
    else
      let m := (a + b) / 2
      let vm := pointEval f f1 m
      (EBound.max bestLo vm.lo, ⟨a, b, valRaw⟩)

private def CellValid (p : Nat) (f : ℝ → ℝ) (c : MaxCell) : Prop :=
  0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ BinaryGrid.scale p ∧
    ∀ x ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi),
      SInterval.mem p (f x) c.val

private theorem processCell_sound {strictCollapse : Bool} {p : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {f1 : SInterval → Carrier [1]}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f t))
    (hcont : ContinuousOn f (Set.Icc 0 1))
    {M : ℝ} (hM_max : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ M)
    {bestLo : EBound} (hbest : bestLo.toEReal p ≤ (M : EReal))
    {a b : Int} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ BinaryGrid.scale p) :
    let res := processCell strictCollapse fI f1 bestLo a b
    res.1.toEReal p ≤ (M : EReal) ∧
    CellValid p f res.2 ∧
    (∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b), f x = M →
      (strictCollapse = true →
        x ∈ Set.Icc (BinaryGrid.value p res.2.lo) (BinaryGrid.value p res.2.hi)) ∧
      (strictCollapse = false →
        ∃ y ∈ Set.Icc (BinaryGrid.value p res.2.lo) (BinaryGrid.value p res.2.hi), f y = M)) := by
  have ha_01 : BinaryGrid.value p a ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 a).2 ha0,
           by simpa [BinaryGrid.value_scale] using (BinaryGrid.value_le_value_iff p a (BinaryGrid.scale p)).2 (hab.trans hb1)⟩
  have hb_01 : BinaryGrid.value p b ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 b).2 (ha0.trans hab),
           by simpa [BinaryGrid.value_scale] using (BinaryGrid.value_le_value_iff p b (BinaryGrid.scale p)).2 hb1⟩
  have hsub_01 : Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc ha_01.1 hb_01.2
  have hcont_ab : ContinuousOn f (Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b)) :=
    hcont.mono hsub_01
  have hfa_M : f (BinaryGrid.value p a) ≤ M := hM_max _ ha_01
  have hfb_M : f (BinaryGrid.value p b) ≤ M := hM_max _ hb_01
  unfold processCell
  by_cases heq : a = b
  · subst heq
    simp only [↓reduceIte]
    have hva := mem_pointEval hfI hf1 a
    refine ⟨?_, ?_, ?_⟩
    · rw [EBound.toEReal_max]
      exact max_le hbest (hva.1.trans (by exact_mod_cast hfa_M))
    · refine ⟨ha0, le_rfl, hb1, fun x hx => ?_⟩
      have hx_eq : x = BinaryGrid.value p a := le_antisymm hx.2 hx.1
      simpa [hx_eq] using hva
    · intro x hx hfx
      exact ⟨fun _ => hx, fun _ => ⟨x, hx, hfx⟩⟩
  · simp only [heq, ↓reduceIte]
    set I := cellInterval a b
    set j := f1 I
    set valRaw := (fI I).join (j.get ⟨0, Nat.zero_lt_succ 1⟩)
    set d1 := j.get ⟨1, by omega⟩
    have hvalRaw : ∀ x ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
        SInterval.mem p (f x) valRaw := fun x hx => by
      have hmemI : SInterval.mem p x I := (mem_cellInterval_iff p x a b).2 hx
      exact SInterval.mem_join (hfI I x hmemI) (hf1 I x hmemI).1
    have hj_mem : ∀ t₀ ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b),
        SoundAt p [1] j (t₀, ()) (fun (t, _) => f t) := fun t₀ ht₀ =>
      hf1 I t₀ ((mem_cellInterval_iff p t₀ a b).2 ht₀)
    have hvb := mem_pointEval hfI hf1 b
    have hva := mem_pointEval hfI hf1 a
    have hbest_b : (EBound.max bestLo (pointEval fI f1 b).lo).toEReal p ≤ (M : EReal) := by
      rw [EBound.toEReal_max]
      exact max_le hbest (hvb.1.trans (by exact_mod_cast hfb_M))
    have hbest_a : (EBound.max bestLo (pointEval fI f1 a).lo).toEReal p ≤ (M : EReal) := by
      rw [EBound.toEReal_max]
      exact max_le hbest (hva.1.trans (by exact_mod_cast hfa_M))
    by_cases hpos : (j.smooth && d1.isPos) = true
    · simp only [hpos, ↓reduceIte]
      rcases Bool.and_eq_true_iff.1 hpos with ⟨hsm, hdpos⟩
      have hsmono := strictMonoOn_of_soundAt_pos hcont_ab hj_mem hsm hdpos
      have hb_mem_ab : BinaryGrid.value p b ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) :=
        ⟨(BinaryGrid.value_le_value_iff p a b).2 hab, le_rfl⟩
      refine ⟨hbest_b, ⟨ha0.trans hab, le_rfl, hb1, fun x hx => ?_⟩, fun x hx hfx => ?_⟩
      · have hx_eq : x = BinaryGrid.value p b := le_antisymm hx.2 hx.1
        rw [hx_eq]
        exact SInterval.mem_join hvb (hvalRaw _ hb_mem_ab)
      · have hxb : x = BinaryGrid.value p b := by
          by_contra hne
          have hlt : x < BinaryGrid.value p b := lt_of_le_of_ne hx.2 hne
          have hfl : f x < f (BinaryGrid.value p b) := hsmono hx hb_mem_ab hlt
          linarith
        subst hxb
        exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨_, ⟨le_rfl, le_rfl⟩, hfx⟩⟩
    · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
      by_cases hneg : (j.smooth && d1.isNeg) = true
      · simp only [hneg, ↓reduceIte]
        rcases Bool.and_eq_true_iff.1 hneg with ⟨hsm, hdneg⟩
        have hsanti := strictAntiOn_of_soundAt_neg hcont_ab hj_mem hsm hdneg
        have ha_mem_ab : BinaryGrid.value p a ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) :=
          ⟨le_rfl, (BinaryGrid.value_le_value_iff p a b).2 hab⟩
        refine ⟨hbest_a, ⟨ha0, le_rfl, hab.trans hb1, fun x hx => ?_⟩, fun x hx hfx => ?_⟩
        · have hx_eq : x = BinaryGrid.value p a := le_antisymm hx.2 hx.1
          rw [hx_eq]
          exact SInterval.mem_join hva (hvalRaw _ ha_mem_ab)
        · have hxa : x = BinaryGrid.value p a := by
            by_contra hne
            have hlt : BinaryGrid.value p a < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
            have hfl : f x < f (BinaryGrid.value p a) := hsanti ha_mem_ab hx hlt
            linarith
          subst hxa
          exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨_, ⟨le_rfl, le_rfl⟩, hfx⟩⟩
      · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
        by_cases hnn : (j.smooth && d1.lo.isNonneg) = true
        · simp only [hnn, ↓reduceIte]
          rcases Bool.and_eq_true_iff.1 hnn with ⟨hsm, hdnn⟩
          have hmono := monotoneOn_of_soundAt_nonneg hcont_ab hj_mem hsm hdnn
          have hb_mem_ab : BinaryGrid.value p b ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) :=
            ⟨(BinaryGrid.value_le_value_iff p a b).2 hab, le_rfl⟩
          cases strictCollapse
          · simp only [Bool.not_false, ↓reduceIte]
            refine ⟨hbest_b, ⟨ha0.trans hab, le_rfl, hb1, fun x hx => ?_⟩, fun x hx hfx => ?_⟩
            · have hx_eq : x = BinaryGrid.value p b := le_antisymm hx.2 hx.1
              rw [hx_eq]
              exact SInterval.mem_join hvb (hvalRaw _ hb_mem_ab)
            · refine ⟨fun h => by simp at h, fun _ => ⟨BinaryGrid.value p b, ⟨le_rfl, le_rfl⟩, ?_⟩⟩
              have hle : f x ≤ f (BinaryGrid.value p b) := hmono hx hb_mem_ab hx.2
              linarith
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hbest_b, ⟨ha0, hab, hb1, fun x hx => ?_⟩, fun x hx _ => ⟨fun _ => hx, fun h => by simp at h⟩⟩
            have hmem_x := hvalRaw x hx
            have hle_b : (f x : EReal) ≤ (pointEval fI f1 b).hi.toEReal p := by
              have hle : f x ≤ f (BinaryGrid.value p b) := hmono hx hb_mem_ab hx.2
              exact (by exact_mod_cast hle : (f x : EReal) ≤ (f (BinaryGrid.value p b) : EReal)).trans hvb.2
            exact ⟨hmem_x.1, by rw [EBound.toEReal_min]; exact le_min hmem_x.2 hle_b⟩
        · simp only [hnn, Bool.false_eq_true, ↓reduceIte]
          by_cases hnp : (j.smooth && d1.hi.isNonpos) = true
          · simp only [hnp, ↓reduceIte]
            rcases Bool.and_eq_true_iff.1 hnp with ⟨hsm, hdnp⟩
            have hanti := antitoneOn_of_soundAt_nonpos hcont_ab hj_mem hsm hdnp
            have ha_mem_ab : BinaryGrid.value p a ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) :=
              ⟨le_rfl, (BinaryGrid.value_le_value_iff p a b).2 hab⟩
            cases strictCollapse
            · simp only [Bool.not_false, ↓reduceIte]
              refine ⟨hbest_a, ⟨ha0, le_rfl, hab.trans hb1, fun x hx => ?_⟩, fun x hx hfx => ?_⟩
              · have hx_eq : x = BinaryGrid.value p a := le_antisymm hx.2 hx.1
                rw [hx_eq]
                exact SInterval.mem_join hva (hvalRaw _ ha_mem_ab)
              · refine ⟨fun h => by simp at h, fun _ => ⟨BinaryGrid.value p a, ⟨le_rfl, le_rfl⟩, ?_⟩⟩
                have hle : f x ≤ f (BinaryGrid.value p a) := hanti ha_mem_ab hx hx.1
                linarith
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine ⟨hbest_a, ⟨ha0, hab, hb1, fun x hx => ?_⟩, fun x hx _ => ⟨fun _ => hx, fun h => by simp at h⟩⟩
              have hmem_x := hvalRaw x hx
              have hle_a : (f x : EReal) ≤ (pointEval fI f1 a).hi.toEReal p := by
                have hle : f x ≤ f (BinaryGrid.value p a) := hanti ha_mem_ab hx hx.1
                exact (by exact_mod_cast hle : (f x : EReal) ≤ (f (BinaryGrid.value p a) : EReal)).trans hva.2
              exact ⟨hmem_x.1, by rw [EBound.toEReal_min]; exact le_min hmem_x.2 hle_a⟩
          · simp only [hnp, Bool.false_eq_true, ↓reduceIte]
            let m := (a + b) / 2
            have hm1 : a ≤ m := by omega
            have hm2 : m ≤ b := by omega
            have hm_01 : BinaryGrid.value p m ∈ Set.Icc (0 : ℝ) 1 := by
              exact ⟨by simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 m).2 (ha0.trans hm1),
                     by simpa [BinaryGrid.value_scale] using (BinaryGrid.value_le_value_iff p m (BinaryGrid.scale p)).2 (hm2.trans hb1)⟩
            have hvm := mem_pointEval hfI hf1 m
            have hbest_m : (EBound.max bestLo (pointEval fI f1 m).lo).toEReal p ≤ (M : EReal) := by
              rw [EBound.toEReal_max]
              exact max_le hbest (hvm.1.trans (by exact_mod_cast hM_max _ hm_01))
            exact ⟨hbest_m, ⟨ha0, hab, hb1, hvalRaw⟩, fun x hx hfx => ⟨fun _ => hx, fun _ => ⟨x, hx, hfx⟩⟩⟩

/-- Best-first branch-and-bound maximization loop over `[0, 1]`. -/
def bnbMax01Go (strictCollapse : Bool) (f : SInterval → SInterval)
    (f1 : SInterval → Carrier [1]) :
    Nat → EBound → List MaxCell → List MaxCell → EBound × List MaxCell
  | 0, bestLo, work, done =>
      (bestLo, (work ++ done).filter (fun c => !c.val.hi.blt bestLo))
  | steps + 1, bestLo, work, done =>
      match removeBestCell work with
      | none => (bestLo, done.filter (fun c => !c.val.hi.blt bestLo))
      | some (best, rest) =>
          if best.val.hi.blt bestLo then
            bnbMax01Go strictCollapse f f1 steps bestLo rest done
          else if best.lo + 1 < best.hi then
            let m := (best.lo + best.hi) / 2
            let (bestLo1, c1) := processCell strictCollapse f f1 bestLo best.lo m
            let (bestLo2, c2) := processCell strictCollapse f f1 bestLo1 m best.hi
            let (w1, d1) := insertCellWork c1 bestLo2 rest done
            let (w2, d2) := insertCellWork c2 bestLo2 w1 d1
            bnbMax01Go strictCollapse f f1 steps bestLo2 w2 d2
          else
            bnbMax01Go strictCollapse f f1 steps bestLo rest (best :: done)

/-- Entry point for branch-and-bound maximization on `[0, 1]`. -/
def bnbMax01 (strictCollapse : Bool) (p maxSteps : Nat) (f : SInterval → SInterval)
    (f1 : SInterval → Carrier [1]) : EBound × List MaxCell :=
  let v0 := pointEval f f1 0
  let v1 := pointEval f f1 (BinaryGrid.scale p)
  let bestLo0 := EBound.max v0.lo v1.lo
  let (bestLo1, c0) := processCell strictCollapse f f1 bestLo0 0 (BinaryGrid.scale p)
  let (w0, d0) := insertCellWork c0 bestLo1 [] []
  bnbMax01Go strictCollapse f f1 maxSteps bestLo1 w0 d0

private theorem prune_preserves_cells {p : Nat} {f : ℝ → ℝ} {M : ℝ}
    {bestLo : EBound} (hbest : bestLo.toEReal p ≤ (M : EReal))
    {c : MaxCell} (hc : CellValid p f c) (hlt : c.val.hi.blt bestLo = true) :
    ∀ x ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi), f x ≠ M := by
  intro x hx hfx
  have hmem := (hc.2.2.2 x hx).2
  have hltE : c.val.hi.toEReal p < bestLo.toEReal p := (EBound.blt_iff p c.val.hi bestLo).1 hlt
  have hcontra : (M : EReal) < (M : EReal) :=
    calc (M : EReal) = (f x : EReal) := by rw [hfx]
      _ ≤ c.val.hi.toEReal p := hmem
      _ < bestLo.toEReal p := hltE
      _ ≤ (M : EReal) := hbest
  exact lt_irrefl _ hcontra

private theorem bnbMax01Go_sound {strictCollapse : Bool} {p : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {f1 : SInterval → Carrier [1]}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f t))
    (hcont : ContinuousOn f (Set.Icc 0 1))
    {M : ℝ} (hM_max : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ M)
    {steps : Nat} {bestLo : EBound} {work done : List MaxCell}
    (hbest : bestLo.toEReal p ≤ (M : EReal))
    (hcells : ∀ c ∈ work ++ done, CellValid p f c)
    (hall : strictCollapse = true →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = M →
        ∃ c ∈ work ++ done, x ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi))
    (hhas : strictCollapse = false →
      ∃ c ∈ work ++ done, ∃ x ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi),
        f x = M) :
    let res := bnbMax01Go strictCollapse fI f1 steps bestLo work done
    res.1.toEReal p ≤ (M : EReal) ∧
    (∀ c ∈ res.2, CellValid p f c) ∧
    (strictCollapse = true →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = M →
        ∃ c ∈ res.2, x ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi)) ∧
    (strictCollapse = false →
      ∃ c ∈ res.2, ∃ x ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi),
        f x = M) := by
  induction steps generalizing bestLo work done with
  | zero =>
      simp only [bnbMax01Go]
      refine ⟨hbest, fun c hc => hcells c (List.mem_filter.mp hc).1, ?_, ?_⟩
      · intro hsc x hx hfx
        obtain ⟨c, hc_mem, hxc⟩ := hall hsc x hx hfx
        refine ⟨c, List.mem_filter.mpr ⟨hc_mem, ?_⟩, hxc⟩
        by_contra hnot
        have hlt : c.val.hi.blt bestLo = true := by simpa using hnot
        exact prune_preserves_cells hbest (hcells c hc_mem) hlt x hxc hfx
      · intro hsc
        obtain ⟨c, hc_mem, x, hxc, hfx⟩ := hhas hsc
        refine ⟨c, List.mem_filter.mpr ⟨hc_mem, ?_⟩, x, hxc, hfx⟩
        by_contra hnot
        have hlt : c.val.hi.blt bestLo = true := by simpa using hnot
        exact prune_preserves_cells hbest (hcells c hc_mem) hlt x hxc hfx
  | succ s ih =>
      unfold bnbMax01Go
      cases hrem : removeBestCell work with
      | none =>
          simp only []
          have hwork_nil : work = [] := removeBestCell_eq_none hrem
          subst hwork_nil
          simp only [List.nil_append] at hcells hall hhas
          refine ⟨hbest, fun c hc => hcells c (List.mem_filter.mp hc).1, ?_, ?_⟩
          · intro hsc x hx hfx
            obtain ⟨c, hc_mem, hxc⟩ := hall hsc x hx hfx
            refine ⟨c, List.mem_filter.mpr ⟨hc_mem, ?_⟩, hxc⟩
            by_contra hnot
            have hlt : c.val.hi.blt bestLo = true := by simpa using hnot
            exact prune_preserves_cells hbest (hcells c hc_mem) hlt x hxc hfx
          · intro hsc
            obtain ⟨c, hc_mem, x, hxc, hfx⟩ := hhas hsc
            refine ⟨c, List.mem_filter.mpr ⟨hc_mem, ?_⟩, x, hxc, hfx⟩
            by_contra hnot
            have hlt : c.val.hi.blt bestLo = true := by simpa using hnot
            exact prune_preserves_cells hbest (hcells c hc_mem) hlt x hxc hfx
      | some pair =>
          rcases pair with ⟨best, rest⟩
          dsimp only
          have hperm := removeBestCell_mem_iff hrem
          have hbest_work : best ∈ work := (hperm best).mpr (Or.inl rfl)
          have hbest_valid : CellValid p f best := hcells best (List.mem_append_left done hbest_work)
          have hrest_valid : ∀ c ∈ rest ++ done, CellValid p f c := fun c hc => by
            rcases List.mem_append.mp hc with hcr | hcd
            · exact hcells c (List.mem_append_left done ((hperm c).mpr (Or.inr hcr)))
            · exact hcells c (List.mem_append_right work hcd)
          by_cases hprune : best.val.hi.blt bestLo = true
          · simp only [hprune, ↓reduceIte]
            apply ih hbest hrest_valid
            · intro hsc x hx hfx
              obtain ⟨c, hc_mem, hxc⟩ := hall hsc x hx hfx
              rcases List.mem_append.mp hc_mem with hcw | hcd
              · rcases (hperm c).mp hcw with hcb | hcr
                · subst hcb
                  exact False.elim (prune_preserves_cells hbest hbest_valid hprune x hxc hfx)
                · exact ⟨c, List.mem_append_left done hcr, hxc⟩
              · exact ⟨c, List.mem_append_right rest hcd, hxc⟩
            · intro hsc
              obtain ⟨c, hc_mem, x, hxc, hfx⟩ := hhas hsc
              rcases List.mem_append.mp hc_mem with hcw | hcd
              · rcases (hperm c).mp hcw with hcb | hcr
                · subst hcb
                  exact False.elim (prune_preserves_cells hbest hbest_valid hprune x hxc hfx)
                · exact ⟨c, List.mem_append_left done hcr, x, hxc, hfx⟩
              · exact ⟨c, List.mem_append_right rest hcd, x, hxc, hfx⟩
          · simp only [hprune, Bool.false_eq_true, ↓reduceIte]
            by_cases hsplit : best.lo + 1 < best.hi
            · simp only [hsplit, ↓reduceIte]
              set m := (best.lo + best.hi) / 2
              have hm1 : best.lo ≤ m := by omega
              have hm2 : m ≤ best.hi := by omega
              have hp1 := processCell_sound (strictCollapse := strictCollapse) hfI hf1 hcont hM_max
                hbest hbest_valid.1 hm1 (hm2.trans hbest_valid.2.2.1)
              set bestLo1 := (processCell strictCollapse fI f1 bestLo best.lo m).1
              set c1 := (processCell strictCollapse fI f1 bestLo best.lo m).2
              have hp2 := processCell_sound (strictCollapse := strictCollapse) hfI hf1 hcont hM_max
                hp1.1 (hbest_valid.1.trans hm1) hm2 hbest_valid.2.2.1
              set bestLo2 := (processCell strictCollapse fI f1 bestLo1 m best.hi).1
              set c2 := (processCell strictCollapse fI f1 bestLo1 m best.hi).2
              rcases hins1 : insertCellWork c1 bestLo2 rest done with ⟨w1, d1⟩
              rcases hins2 : insertCellWork c2 bestLo2 w1 d1 with ⟨w2, d2⟩
              have him1 := insertCellWork_mem hins1
              have him2 := insertCellWork_mem hins2
              have hcells' : ∀ c ∈ w2 ++ d2, CellValid p f c := fun c hc => by
                rcases him2.1 c hc with rfl | h1
                · exact hp2.2.1
                · rcases him1.1 c h1 with rfl | hrest
                  · exact hp1.2.1
                  · exact hrest_valid c hrest
              have hM12 : bestLo2.toEReal p ≤ (M : EReal) := hp2.1
              have hc1_or_hc2 : ∀ x ∈ Set.Icc (BinaryGrid.value p best.lo) (BinaryGrid.value p best.hi),
                  f x = M →
                  (strictCollapse = true →
                    (∃ c ∈ w2 ++ d2, x ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi))) ∧
                  (strictCollapse = false →
                    (∃ c ∈ w2 ++ d2, ∃ y ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi), f y = M)) := by
                intro x hx hfx
                have hsplit_x : x ∈ Set.Icc (BinaryGrid.value p best.lo) (BinaryGrid.value p m) ∨
                    x ∈ Set.Icc (BinaryGrid.value p m) (BinaryGrid.value p best.hi) := by
                  rcases le_total x (BinaryGrid.value p m) with hxm | hmx
                  · left; exact ⟨hx.1, hxm⟩
                  · right; exact ⟨hmx, hx.2⟩
                rcases hsplit_x with hx1 | hx2
                · constructor
                  · intro hsc
                    have hx_c1 := (hp1.2.2 x hx1 hfx).1 hsc
                    refine ⟨c1, ?_, hx_c1⟩
                    have hnot : c1.val.hi.blt bestLo2 = false := by
                      by_contra hlt
                      have hlt' : c1.val.hi.blt bestLo2 = true := by simpa using hlt
                      exact prune_preserves_cells hM12 hp1.2.1 hlt' x hx_c1 hfx
                    exact him2.2.1 c1 (him1.2.2 hnot)
                  · intro hsc
                    obtain ⟨y, hy_c1, hfy⟩ := (hp1.2.2 x hx1 hfx).2 hsc
                    refine ⟨c1, ?_, y, hy_c1, hfy⟩
                    have hnot : c1.val.hi.blt bestLo2 = false := by
                      by_contra hlt
                      have hlt' : c1.val.hi.blt bestLo2 = true := by simpa using hlt
                      exact prune_preserves_cells hM12 hp1.2.1 hlt' y hy_c1 hfy
                    exact him2.2.1 c1 (him1.2.2 hnot)
                · constructor
                  · intro hsc
                    have hx_c2 := (hp2.2.2 x hx2 hfx).1 hsc
                    refine ⟨c2, ?_, hx_c2⟩
                    have hnot : c2.val.hi.blt bestLo2 = false := by
                      by_contra hlt
                      have hlt' : c2.val.hi.blt bestLo2 = true := by simpa using hlt
                      exact prune_preserves_cells hM12 hp2.2.1 hlt' x hx_c2 hfx
                    exact him2.2.2 hnot
                  · intro hsc
                    obtain ⟨y, hy_c2, hfy⟩ := (hp2.2.2 x hx2 hfx).2 hsc
                    refine ⟨c2, ?_, y, hy_c2, hfy⟩
                    have hnot : c2.val.hi.blt bestLo2 = false := by
                      by_contra hlt
                      have hlt' : c2.val.hi.blt bestLo2 = true := by simpa using hlt
                      exact prune_preserves_cells hM12 hp2.2.1 hlt' y hy_c2 hfy
                    exact him2.2.2 hnot
              have hkeep_rest : ∀ c ∈ rest ++ done, c ∈ w2 ++ d2 := fun c hc =>
                him2.2.1 c (him1.2.1 c hc)
              apply ih hM12 hcells'
              · intro hsc x hx hfx
                obtain ⟨c, hc_mem, hxc⟩ := hall hsc x hx hfx
                rcases List.mem_append.mp hc_mem with hcw | hcd
                · rcases (hperm c).mp hcw with hcb | hcr
                  · subst hcb
                    exact (hc1_or_hc2 x hxc hfx).1 hsc
                  · exact ⟨c, hkeep_rest c (List.mem_append_left done hcr), hxc⟩
                · exact ⟨c, hkeep_rest c (List.mem_append_right rest hcd), hxc⟩
              · intro hsc
                obtain ⟨c, hc_mem, x, hxc, hfx⟩ := hhas hsc
                rcases List.mem_append.mp hc_mem with hcw | hcd
                · rcases (hperm c).mp hcw with hcb | hcr
                  · subst hcb
                    exact (hc1_or_hc2 x hxc hfx).2 hsc
                  · exact ⟨c, hkeep_rest c (List.mem_append_left done hcr), x, hxc, hfx⟩
                · exact ⟨c, hkeep_rest c (List.mem_append_right rest hcd), x, hxc, hfx⟩
            · simp only [hsplit, ↓reduceIte]
              have hcells' : ∀ c ∈ rest ++ (best :: done), CellValid p f c := fun c hc => by
                rcases List.mem_append.mp hc with hcr | hcd
                · exact hrest_valid c (List.mem_append_left done hcr)
                · rcases List.mem_cons.mp hcd with rfl | hcd'
                  · exact hbest_valid
                  · exact hrest_valid c (List.mem_append_right rest hcd')
              apply ih hbest hcells'
              · intro hsc x hx hfx
                obtain ⟨c, hc_mem, hxc⟩ := hall hsc x hx hfx
                rcases List.mem_append.mp hc_mem with hcw | hcd
                · rcases (hperm c).mp hcw with hcb | hcr
                  · subst hcb
                    exact ⟨c, by simp, hxc⟩
                  · exact ⟨c, by simp [hcr], hxc⟩
                · exact ⟨c, by simp [hcd], hxc⟩
              · intro hsc
                obtain ⟨c, hc_mem, x, hxc, hfx⟩ := hhas hsc
                rcases List.mem_append.mp hc_mem with hcw | hcd
                · rcases (hperm c).mp hcw with hcb | hcr
                  · subst hcb
                    exact ⟨c, by simp, x, hxc, hfx⟩
                  · exact ⟨c, by simp [hcr], x, hxc, hfx⟩
                · exact ⟨c, by simp [hcd], x, hxc, hfx⟩

private theorem bnbMax01_sound {strictCollapse : Bool} {p maxSteps : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {f1 : SInterval → Carrier [1]}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f t))
    (hcont : ContinuousOn f (Set.Icc 0 1))
    {M : ℝ} (hM_max : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ M)
    (hM_att : ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = M) :
    let res := bnbMax01 strictCollapse p maxSteps fI f1
    res.1.toEReal p ≤ (M : EReal) ∧
    (∀ c ∈ res.2, CellValid p f c) ∧
    (strictCollapse = true →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = M →
        ∃ c ∈ res.2, x ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi)) ∧
    (strictCollapse = false →
      ∃ c ∈ res.2, ∃ x ∈ Set.Icc (BinaryGrid.value p c.lo) (BinaryGrid.value p c.hi),
        f x = M) := by
  have hv0 := mem_pointEval hfI hf1 0
  have hv1 := mem_pointEval hfI hf1 (BinaryGrid.scale p)
  have hf0' : f (BinaryGrid.value p 0) ≤ M := by
    have h0mem : BinaryGrid.value p 0 ∈ Set.Icc (0 : ℝ) 1 := by simp [BinaryGrid.value_zero]
    exact hM_max _ h0mem
  have hf1' : f (BinaryGrid.value p (BinaryGrid.scale p)) ≤ M := by
    have h1mem : BinaryGrid.value p (BinaryGrid.scale p) ∈ Set.Icc (0 : ℝ) 1 := by
      simp [BinaryGrid.value_scale]
    exact hM_max _ h1mem
  have hbest0 : (EBound.max (pointEval fI f1 0).lo (pointEval fI f1 (BinaryGrid.scale p)).lo).toEReal p ≤
      (M : EReal) := by
    rw [EBound.toEReal_max]
    exact max_le (hv0.1.trans (by exact_mod_cast hf0')) (hv1.1.trans (by exact_mod_cast hf1'))
  have hp0 := processCell_sound (strictCollapse := strictCollapse) hfI hf1 hcont hM_max hbest0
    le_rfl (BinaryGrid.scale_pos p).le le_rfl
  set bestLo1 := (processCell strictCollapse fI f1
    (EBound.max (pointEval fI f1 0).lo (pointEval fI f1 (BinaryGrid.scale p)).lo)
    0 (BinaryGrid.scale p)).1
  set c0 := (processCell strictCollapse fI f1
    (EBound.max (pointEval fI f1 0).lo (pointEval fI f1 (BinaryGrid.scale p)).lo)
    0 (BinaryGrid.scale p)).2
  unfold bnbMax01
  dsimp only
  rcases hins0 : insertCellWork c0 bestLo1 [] [] with ⟨w0, d0⟩
  have him0 := insertCellWork_mem hins0
  have hcells0 : ∀ c ∈ w0 ++ d0, CellValid p f c := fun c hc => by
    rcases him0.1 c hc with rfl | hnil
    · exact hp0.2.1
    · simp at hnil
  apply bnbMax01Go_sound hfI hf1 hcont hM_max hp0.1 hcells0
  · intro hsc x hx hfx
    have hx' : x ∈ Set.Icc (BinaryGrid.value p 0) (BinaryGrid.value p (BinaryGrid.scale p)) := by
      simpa [BinaryGrid.value_zero, BinaryGrid.value_scale] using hx
    have hx_c0 := (hp0.2.2 x hx' hfx).1 hsc
    refine ⟨c0, him0.2.2 ?_, hx_c0⟩
    by_contra hlt
    have hlt' : c0.val.hi.blt bestLo1 = true := by simpa using hlt
    exact prune_preserves_cells hp0.1 hp0.2.1 hlt' x hx_c0 hfx
  · intro hsc
    obtain ⟨x, hx, hfx⟩ := hM_att
    have hx' : x ∈ Set.Icc (BinaryGrid.value p 0) (BinaryGrid.value p (BinaryGrid.scale p)) := by
      simpa [BinaryGrid.value_zero, BinaryGrid.value_scale] using hx
    obtain ⟨y, hy_c0, hfy⟩ := (hp0.2.2 x hx' hfx).2 hsc
    refine ⟨c0, him0.2.2 ?_, y, hy_c0, hfy⟩
    by_contra hlt
    have hlt' : c0.val.hi.blt bestLo1 = true := by simpa using hlt
    exact prune_preserves_cells hp0.1 hp0.2.1 hlt' y hy_c0 hfy

/-- Verified global maximum of `f` on `[0, 1]` using branch-and-bound + monotonicity collapse. -/
def max01 (p maxSteps : Nat) (f : SInterval → SInterval) (f1 : SInterval → Carrier [1]) :
    SInterval :=
  let (bestLo, survivors) := bnbMax01 false p maxSteps f f1
  let valHull := survivors.foldl (fun acc c => SInterval.union acc c.val) SInterval.empty
  valHull.join ⟨bestLo, .posInf⟩

private theorem sSup_eq_of_isMaxOn {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hmax : IsMaxOn f (Set.Icc 0 1) x) :
    sSup (f '' Set.Icc (0 : ℝ) 1) = f x := by
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.image f ⟨x, hx⟩)
    rintro y ⟨z, hz, rfl⟩
    exact hmax hz
  · exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨x, hx, rfl⟩

/-- `max01` soundly encloses `sSup (f '' Set.Icc 0 1)` for any continuous `f` on `[0, 1]`. -/
theorem mem_max01 {p maxSteps : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {f1 : SInterval → Carrier [1]}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f t))
    (hcont : ContinuousOn f (Set.Icc 0 1)) :
    SInterval.mem p (sSup (f '' Set.Icc (0 : ℝ) 1)) (max01 p maxSteps fI f1) := by
  obtain ⟨xMax, hxMax, hIsMax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩ hcont
  have hM_eq : sSup (f '' Set.Icc (0 : ℝ) 1) = f xMax := sSup_eq_of_isMaxOn hcont hxMax hIsMax
  set M := sSup (f '' Set.Icc (0 : ℝ) 1)
  have hM_max : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ M := fun x hx => by
    rw [hM_eq]; exact hIsMax hx
  have hM_att : ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = M := ⟨xMax, hxMax, hM_eq.symm⟩
  have hbnb := bnbMax01_sound (strictCollapse := false) (p := p) (maxSteps := maxSteps)
    hfI hf1 hcont hM_max hM_att
  obtain ⟨hbest, hcells, _, hhas⟩ := hbnb
  obtain ⟨c, hc_mem, x, hxc, hfx⟩ := hhas rfl
  have hc_val : SInterval.mem p M c.val := by
    rw [← hfx]
    exact (hcells c hc_mem).2.2.2 x hxc
  have hhull : SInterval.mem p M
      ((bnbMax01 false p maxSteps fI f1).2.foldl (fun acc c => SInterval.union acc c.val) SInterval.empty) :=
    mem_foldl_union (fun c : MaxCell => c.val) _ SInterval.empty (Or.inr ⟨c, hc_mem, hc_val⟩)
  have hlo : SInterval.mem p M ⟨(bnbMax01 false p maxSteps fI f1).1, .posInf⟩ := ⟨hbest, by simp⟩
  exact SInterval.mem_join hhull hlo

/-- Verified interval hull containing every global maximizer of `f` on `[0, 1]`. -/
def argmax01 (p maxSteps : Nat) (f : SInterval → SInterval) (f1 : SInterval → Carrier [1]) :
    SInterval :=
  let (_, survivors) := bnbMax01 true p maxSteps f f1
  survivors.foldl (fun acc c => SInterval.union acc (cellInterval c.lo c.hi)) SInterval.empty

/-- Every global maximizer (`IsMaxOn`) on `[0, 1]` lies in `argmax01`. -/
theorem mem_argmax01_isMaxOn {p maxSteps : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {f1 : SInterval → Carrier [1]}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f t))
    (hcont : ContinuousOn f (Set.Icc 0 1)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, IsMaxOn f (Set.Icc 0 1) x →
      SInterval.mem p x (argmax01 p maxSteps fI f1) := by
  obtain ⟨xMax, hxMax, hIsMax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩ hcont
  set M := f xMax
  have hM_max : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ M := fun x hx => hIsMax hx
  have hM_att : ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = M := ⟨xMax, hxMax, rfl⟩
  have hbnb := bnbMax01_sound (strictCollapse := true) (p := p) (maxSteps := maxSteps)
    hfI hf1 hcont hM_max hM_att
  obtain ⟨_, _, hall, _⟩ := hbnb
  intro x hx hmax_x
  have hfx : f x = M := le_antisymm (hIsMax hx) (hmax_x hxMax)
  obtain ⟨c, hc_mem, hxc⟩ := hall rfl x hx hfx
  exact mem_foldl_union (fun c : MaxCell => cellInterval c.lo c.hi) _ SInterval.empty
    (Or.inr ⟨c, hc_mem, (mem_cellInterval_iff p x c.lo c.hi).2 hxc⟩)

/-- Every global maximizer (`f x = sSup (f '' Set.Icc 0 1)`) lies in `argmax01`. -/
theorem mem_argmax01 {p maxSteps : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {f1 : SInterval → Carrier [1]}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f t))
    (hcont : ContinuousOn f (Set.Icc 0 1)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = sSup (f '' Set.Icc (0 : ℝ) 1) →
      SInterval.mem p x (argmax01 p maxSteps fI f1) := by
  intro x hx hfx
  apply mem_argmax01_isMaxOn hfI hf1 hcont x hx
  intro y hy
  rw [hfx]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨y, hy, rfl⟩

/-- Verified global minimum of `f` on `[0, 1]` via exact negation duality. -/
def min01 (p maxSteps : Nat) (f : SInterval → SInterval) (f1 : SInterval → Carrier [1]) :
    SInterval :=
  SInterval.neg (max01 p maxSteps (fun I => SInterval.neg (f I)) (fun I => Carrier.neg [1] (f1 I)))

/-- Verified interval hull containing every global minimizer of `f` on `[0, 1]`. -/
def argmin01 (p maxSteps : Nat) (f : SInterval → SInterval) (f1 : SInterval → Carrier [1]) :
    SInterval :=
  argmax01 p maxSteps (fun I => SInterval.neg (f I)) (fun I => Carrier.neg [1] (f1 I))

private theorem sInf_eq_neg_sSup_neg {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    sInf (f '' Set.Icc (0 : ℝ) 1) = -sSup ((fun x => -f x) '' Set.Icc (0 : ℝ) 1) := by
  obtain ⟨xMin, hxMin, hIsMin⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), by norm_num⟩ hcont
  have hIsMaxNeg : IsMaxOn (fun x => -f x) (Set.Icc 0 1) xMin := fun y hy => neg_le_neg (hIsMin hy)
  have hsSup : sSup ((fun x => -f x) '' Set.Icc (0 : ℝ) 1) = -f xMin :=
    sSup_eq_of_isMaxOn hcont.neg hxMin hIsMaxNeg
  have hsInf : sInf (f '' Set.Icc (0 : ℝ) 1) = f xMin := by
    apply le_antisymm
    · exact csInf_le (isCompact_Icc.image_of_continuousOn hcont).bddBelow ⟨xMin, hxMin, rfl⟩
    · apply le_csInf (Set.Nonempty.image f ⟨xMin, hxMin⟩)
      rintro y ⟨z, hz, rfl⟩
      exact hIsMin hz
  rw [hsSup, neg_neg, hsInf]

/-- `min01` soundly encloses `sInf (f '' Set.Icc 0 1)` for any continuous `f` on `[0, 1]`. -/
theorem mem_min01 {p maxSteps : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {f1 : SInterval → Carrier [1]}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f t))
    (hcont : ContinuousOn f (Set.Icc 0 1)) :
    SInterval.mem p (sInf (f '' Set.Icc (0 : ℝ) 1)) (min01 p maxSteps fI f1) := by
  rw [sInf_eq_neg_sSup_neg hcont]
  exact SInterval.mem_neg <| mem_max01 (f := fun x => -f x)
    (fun I x hx => SInterval.mem_neg (hfI I x hx))
    (fun I t₀ ht₀ => Carrier.soundAt_neg (hf1 I t₀ ht₀))
    hcont.neg

/-- Every global minimizer (`IsMinOn`) on `[0, 1]` lies in `argmin01`. -/
theorem mem_argmin01_isMinOn {p maxSteps : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {f1 : SInterval → Carrier [1]}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f t))
    (hcont : ContinuousOn f (Set.Icc 0 1)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, IsMinOn f (Set.Icc 0 1) x →
      SInterval.mem p x (argmin01 p maxSteps fI f1) := by
  intro x hx hmin
  apply mem_argmax01_isMaxOn (f := fun x => -f x)
    (fun I y hy => SInterval.mem_neg (hfI I y hy))
    (fun I t₀ ht₀ => Carrier.soundAt_neg (hf1 I t₀ ht₀))
    hcont.neg x hx
  intro y hy
  exact neg_le_neg (hmin hy)

/-- Every global minimizer (`f x = sInf (f '' Set.Icc 0 1)`) lies in `argmin01`. -/
theorem mem_argmin01 {p maxSteps : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {f1 : SInterval → Carrier [1]}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f t))
    (hcont : ContinuousOn f (Set.Icc 0 1)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = sInf (f '' Set.Icc (0 : ℝ) 1) →
      SInterval.mem p x (argmin01 p maxSteps fI f1) := by
  intro x hx hfx
  apply mem_argmin01_isMinOn hfI hf1 hcont x hx
  intro y hy
  rw [hfx]
  exact csInf_le (isCompact_Icc.image_of_continuousOn hcont).bddBelow ⟨y, hy, rfl⟩

/-- `exists01` soundly encloses `sSup (f '' Set.Icc 0 1)` for any continuous `f` on `[0, 1]`. -/
theorem mem_exists01 {p maxSteps : Nat} {f : ℝ → ℝ} {fI : SInterval → SInterval}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hcont : ContinuousOn f (Set.Icc 0 1)) :
    SInterval.mem p (sSup (f '' Set.Icc (0 : ℝ) 1)) (exists01 p maxSteps fI) := by
  obtain ⟨xMax, hxMax, hIsMax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩ hcont
  have hM_eq : sSup (f '' Set.Icc (0 : ℝ) 1) = f xMax := sSup_eq_of_isMaxOn hcont hxMax hIsMax
  set M := sSup (f '' Set.Icc (0 : ℝ) 1)
  have hbnb := bnbSup01_sound (p := p) (maxSteps := maxSteps) hfI
  obtain ⟨⟨z, hz0, hz1, hfz⟩, hcells, hcov⟩ := hbnb
  have hz_01 : BinaryGrid.value p z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 z).2 hz0,
     by simpa [BinaryGrid.value_scale] using (BinaryGrid.value_le_value_iff p z (BinaryGrid.scale p)).2 hz1⟩
  have hbest : (bnbSup01 p maxSteps fI).1.toEReal p ≤ (M : EReal) :=
    hfz.trans (by exact_mod_cast (show f (BinaryGrid.value p z) ≤ M by rw [hM_eq]; exact hIsMax hz_01))
  have hnot : ¬ ((f xMax : EReal) < (bnbSup01 p maxSteps fI).1.toEReal p) := by
    apply not_lt_of_ge
    simpa [← hM_eq] using hbest
  obtain ⟨c, hc_mem, hxc⟩ := (hcov xMax hxMax).resolve_left hnot
  have hc_val : SInterval.mem p M c.val := by
    rw [hM_eq, (hcells c hc_mem).2.2.2]
    exact hfI (cellInterval c.lo c.hi) xMax ((mem_cellInterval_iff p xMax c.lo c.hi).2 hxc)
  have hhull : SInterval.mem p M
      ((bnbSup01 p maxSteps fI).2.foldl (fun acc c => SInterval.union acc c.val) SInterval.empty) :=
    mem_foldl_union (fun c : MaxCell => c.val) _ SInterval.empty (Or.inr ⟨c, hc_mem, hc_val⟩)
  have hlo : SInterval.mem p M ⟨(bnbSup01 p maxSteps fI).1, .posInf⟩ := ⟨hbest, by simp⟩
  exact SInterval.mem_join hhull hlo

/-- `forall01` soundly encloses `sInf (f '' Set.Icc 0 1)` for any continuous `f` on `[0, 1]`. -/
theorem mem_forall01 {p maxSteps : Nat} {f : ℝ → ℝ} {fI : SInterval → SInterval}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hcont : ContinuousOn f (Set.Icc 0 1)) :
    SInterval.mem p (sInf (f '' Set.Icc (0 : ℝ) 1)) (forall01 p maxSteps fI) := by
  rw [sInf_eq_neg_sSup_neg hcont]
  exact SInterval.mem_neg <| mem_exists01 (f := fun x => -f x)
    (fun I x hx => SInterval.mem_neg (hfI I x hx)) hcont.neg

/-- The least global maximizer `sInf {x ∈ [0, 1] | ∀ y ∈ [0, 1], f y ≤ f x}` lies in `argmax01`. -/
theorem mem_sInf_argmax01 {p maxSteps : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {f1 : SInterval → Carrier [1]}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f t))
    (hcont : ContinuousOn f (Set.Icc 0 1)) :
    SInterval.mem p (sInf { x ∈ Set.Icc (0 : ℝ) 1 | ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ f x })
      (argmax01 p maxSteps fI f1) := by
  set S : Set ℝ := { x ∈ Set.Icc (0 : ℝ) 1 | ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ f x }
  obtain ⟨xMax, hxMax, hIsMax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩ hcont
  have hS_ne : S.Nonempty := ⟨xMax, hxMax, fun y hy => hIsMax hy⟩
  have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hs_01 : sInf S ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csInf hS_ne fun x hx => hx.1.1,
     (csInf_le hS_bdd ⟨hxMax, fun y hy => hIsMax hy⟩).trans hxMax.2⟩
  apply mem_argmax01_isMaxOn hfI hf1 hcont (sInf S) hs_01
  intro y hy
  by_contra hlt
  have hlt' : f (sInf S) < f xMax := (lt_of_not_ge hlt).trans_le (hIsMax hy)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hcont (sInf S) hs_01)
    (f xMax - f (sInf S)) (sub_pos.2 hlt')
  have hex : ∃ x ∈ S, x < sInf S + δ := by
    by_contra hnone
    have hge : sInf S + δ ≤ sInf S := le_csInf hS_ne fun x hx =>
      not_lt.1 fun hlt_x => hnone ⟨x, hx, hlt_x⟩
    linarith
  obtain ⟨x, hxS, hxlt⟩ := hex
  have hdist : dist x (sInf S) < δ := by
    rw [Real.dist_eq, abs_lt]
    have hsle : sInf S ≤ x := csInf_le hS_bdd hxS
    constructor <;> linarith
  have hfx := hball hxS.1 hdist
  rw [Real.dist_eq, abs_lt] at hfx
  have hfx_max : f xMax ≤ f x := hxS.2 xMax hxMax
  linarith

/-- The least global minimizer `sInf {x ∈ [0, 1] | ∀ y ∈ [0, 1], f x ≤ f y}` lies in `argmin01`. -/
theorem mem_sInf_argmin01 {p maxSteps : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {f1 : SInterval → Carrier [1]}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f t))
    (hcont : ContinuousOn f (Set.Icc 0 1)) :
    SInterval.mem p (sInf { x ∈ Set.Icc (0 : ℝ) 1 | ∀ y ∈ Set.Icc (0 : ℝ) 1, f x ≤ f y })
      (argmin01 p maxSteps fI f1) := by
  have hset : { x ∈ Set.Icc (0 : ℝ) 1 | ∀ y ∈ Set.Icc (0 : ℝ) 1, f x ≤ f y } =
      { x ∈ Set.Icc (0 : ℝ) 1 | ∀ y ∈ Set.Icc (0 : ℝ) 1, -f y ≤ -f x } := by
    ext x; simp [neg_le_neg_iff]
  rw [hset]
  exact mem_sInf_argmax01 (f := fun x => -f x)
    (fun I x hx => SInterval.mem_neg (hfI I x hx))
    (fun I t₀ ht₀ => Carrier.soundAt_neg (hf1 I t₀ ht₀))
    hcont.neg

/-! ### Envelope Theorem and `Carrier s` Lifting (`max01Carrier`, `min01Carrier`) -/

/-- Non-smooth scalar value carrier at arbitrary shape `s` (`smooth := false` at every level). -/
def nonsmoothValue : (s : Shape) → SInterval → Carrier s
  | [], I => I
  | _ :: ds, I => Jet.ofFn false fun k =>
      if k.1 = 0 then nonsmoothValue ds I else Carrier.realLine ds

/-- Outermost smoothness flag of a `Carrier s` (`true` for scalar `s = []`). -/
def carrierIsSmooth : (s : Shape) → Carrier s → Bool
  | [], _ => true
  | _ :: _, j => j.smooth

private theorem valInterval_neg (s : Shape) (a : Carrier s) :
    Carrier.valInterval s (Carrier.neg s a) = SInterval.neg (Carrier.valInterval s a) := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
      simp only [Carrier.valInterval, Carrier.neg, Jet.get_ofFn]
      exact ih _

theorem soundAt_nonsmoothValue {p : Nat} {s : Shape} {I : SInterval} {y₀ : DomPoint s}
    {g : DomPoint s → ℝ} (hg : SInterval.mem p (g y₀) I) :
    SoundAt p s (nonsmoothValue s I) y₀ g := by
  induction s with
  | nil => exact hg
  | cons d ds ih =>
      rcases y₀ with ⟨t₀, y'⟩
      refine ⟨by simpa [nonsmoothValue] using ih hg, fun h => by simp [nonsmoothValue] at h⟩

/-- Parametric regularity and unique-maximizer predicate on `Set.Icc 0 1 ×ˢ U` around `t₀`
    supporting the Milgrom–Segal order-1 Envelope Theorem. -/
def EnvelopeSmoothOn (f f_t : ℝ × ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ U ∈ nhds t₀,
    ContinuousOn f (Set.Icc (0 : ℝ) 1 ×ˢ U) ∧
    ContinuousOn f_t (Set.Icc (0 : ℝ) 1 ×ˢ U) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ U, HasDerivAt (fun σ => f (x, σ)) (f_t (x, τ)) τ) ∧
    (∀ τ ∈ U, ∃! x, x ∈ Set.Icc (0 : ℝ) 1 ∧ IsMaxOn (fun x => f (x, τ)) (Set.Icc 0 1) x)

/-- Convenience constructor for `EnvelopeSmoothOn` when `f (·, τ)` is strictly concave on `[0, 1]`
    for all `τ` near `t₀`. -/
theorem envelopeSmoothOn_of_strictConcave {f f_t : ℝ × ℝ → ℝ} {t₀ : ℝ} {U : Set ℝ}
    (hU : U ∈ nhds t₀)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1 ×ˢ U))
    (hft : ContinuousOn f_t (Set.Icc (0 : ℝ) 1 ×ˢ U))
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ U, HasDerivAt (fun σ => f (x, σ)) (f_t (x, τ)) τ)
    (hconc : ∀ τ ∈ U, StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => f (x, τ))) :
    EnvelopeSmoothOn f f_t t₀ := by
  refine ⟨U, hU, hf, hft, hderiv, fun τ hτ => ?_⟩
  have hcont_τ : ContinuousOn (fun x => f (x, τ)) (Set.Icc (0 : ℝ) 1) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hτ⟩)
  obtain ⟨x0, hx0, hmax0⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩ hcont_τ
  refine ⟨x0, ⟨hx0, hmax0⟩, fun x1 ⟨hx1, hmax1⟩ => ?_⟩
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • x1 ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
  have hlt := (hconc τ hτ).2 hx0 hx1 (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : f (x0, τ) = f (x1, τ) := le_antisymm (hmax1 hx0) (hmax0 hx1)
  have hle : f ((1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • x1, τ) ≤ f (x0, τ) := hmax0 hmid_mem
  simp only [smul_eq_mul] at hlt hle
  linarith

/-- Convenience constructor for `EnvelopeSmoothOn` when `f (·, τ)` is strictly monotone
    (or strictly antitone) on `[0, 1]` near `t₀`, isolating the boundary maximizer `1` (or `0`). -/
theorem envelopeSmoothOn_of_boundary_mono {f f_t : ℝ × ℝ → ℝ} {t₀ : ℝ} {U : Set ℝ}
    (hU : U ∈ nhds t₀)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1 ×ˢ U))
    (hft : ContinuousOn f_t (Set.Icc (0 : ℝ) 1 ×ˢ U))
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ U, HasDerivAt (fun σ => f (x, σ)) (f_t (x, τ)) τ)
    (hmono : (∀ τ ∈ U, StrictMonoOn (fun x => f (x, τ)) (Set.Icc (0 : ℝ) 1)) ∨
             (∀ τ ∈ U, StrictAntiOn (fun x => f (x, τ)) (Set.Icc (0 : ℝ) 1))) :
    EnvelopeSmoothOn f f_t t₀ := by
  refine ⟨U, hU, hf, hft, hderiv, fun τ hτ => ?_⟩
  rcases hmono with hinc | hdec
  · refine ⟨1, ⟨⟨by norm_num, le_rfl⟩, fun x hx => (hinc τ hτ).monotoneOn hx ⟨by norm_num, le_rfl⟩ hx.2⟩,
      fun x ⟨hx, hmax⟩ => ?_⟩
    by_contra hne
    have hlt := hinc τ hτ hx ⟨by norm_num, le_rfl⟩ (lt_of_le_of_ne hx.2 hne)
    exact not_lt_of_ge (hmax ⟨by norm_num, le_rfl⟩) hlt
  · refine ⟨0, ⟨⟨le_rfl, by norm_num⟩, fun x hx => (hdec τ hτ).antitoneOn ⟨le_rfl, by norm_num⟩ hx hx.1⟩,
      fun x ⟨hx, hmax⟩ => ?_⟩
    by_contra hne
    have hlt := hdec τ hτ ⟨le_rfl, by norm_num⟩ hx (lt_of_le_of_ne hx.1 (Ne.symm hne))
    exact not_lt_of_ge (hmax ⟨le_rfl, le_rfl.trans (by norm_num)⟩) hlt

/-- Milgrom–Segal order-1 Envelope Theorem: under `EnvelopeSmoothOn f f_t t₀`,
    `V(τ) := sSup ((fun x => f (x, τ)) '' Set.Icc 0 1)` is `C¹` (`ContDiffAt ℝ 1 V t₀`)
    with `deriv V t₀ = f_t (x*(t₀), t₀)`. -/
theorem envelope_contDiffAt_one {f f_t : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (henv : EnvelopeSmoothOn f f_t t₀) :
    ContDiffAt ℝ 1 (fun τ => sSup ((fun x => f (x, τ)) '' Set.Icc (0 : ℝ) 1)) t₀ ∧
    ∃ xStar ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (fun x => f (x, t₀)) (Set.Icc 0 1) xStar ∧
      deriv (fun τ => sSup ((fun x => f (x, τ)) '' Set.Icc (0 : ℝ) 1)) t₀ = f_t (xStar, t₀) := by
  classical
  rcases henv with ⟨U, hU, hf, hft, hderiv, huniq⟩
  set V : ℝ → ℝ := fun τ => sSup ((fun x => f (x, τ)) '' Set.Icc (0 : ℝ) 1)
  let O := interior U
  have hO_open : IsOpen O := isOpen_interior
  have hO_sub : O ⊆ U := interior_subset
  have ht₀_O : t₀ ∈ O := mem_interior_iff_mem_nhds.mpr hU
  let xStar : ℝ → ℝ := fun τ =>
    if h : τ ∈ U then Classical.choose (huniq τ h).exists else 0
  have hxStar_spec : ∀ τ ∈ U,
      xStar τ ∈ Set.Icc (0 : ℝ) 1 ∧ IsMaxOn (fun x => f (x, τ)) (Set.Icc 0 1) (xStar τ) := by
    intro τ hτ
    simpa [xStar, hτ] using Classical.choose_spec (huniq τ hτ).exists
  have hxStar_uniq : ∀ τ ∈ U, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (fun y => f (y, τ)) (Set.Icc 0 1) x → x = xStar τ := by
    intro τ hτ x hx hmax
    exact (huniq τ hτ).unique ⟨hx, hmax⟩ (hxStar_spec τ hτ)
  have hV_eq : ∀ τ ∈ U, V τ = f (xStar τ, τ) := fun τ hτ => by
    have hcont_τ : ContinuousOn (fun x => f (x, τ)) (Set.Icc (0 : ℝ) 1) :=
      hf.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hτ⟩)
    exact sSup_eq_of_isMaxOn hcont_τ (hxStar_spec τ hτ).1 (hxStar_spec τ hτ).2
  have hxStar_cont : ContinuousOn xStar O := by
    intro τ₀ hτ₀
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt]
    have hτ₀U : τ₀ ∈ U := hO_sub hτ₀
    have hO_nhds : O ∈ nhds τ₀ := hO_open.mem_nhds hτ₀
    have hmem_Icc : ∀ᶠ τ in nhds τ₀, xStar τ ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hO_nhds] with τ hτ
      exact (hxStar_spec τ (hO_sub hτ)).1
    apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hmem_Icc
    intro c hc_Icc hc
    have hne_flt : (nhds τ₀ ⊓ Filter.comap xStar (nhds c)).NeBot := by
      rw [MapClusterPt, ClusterPt, ← Filter.push_pull', Filter.map_neBot_iff, inf_comm] at hc
      exact hc
    have h_tau : Filter.Tendsto (fun τ : ℝ => τ) (nhds τ₀ ⊓ Filter.comap xStar (nhds c)) (nhds τ₀) :=
      Filter.tendsto_inf_left Filter.tendsto_id
    have h_x : Filter.Tendsto xStar (nhds τ₀ ⊓ Filter.comap xStar (nhds c)) (nhds c) :=
      Filter.tendsto_inf_right Filter.tendsto_comap
    have h_pair : Filter.Tendsto (fun τ => (xStar τ, τ))
        (nhds τ₀ ⊓ Filter.comap xStar (nhds c)) (nhdsWithin (c, τ₀) (Set.Icc (0 : ℝ) 1 ×ˢ U)) := by
      rw [nhdsWithin, nhds_prod_eq]
      refine Filter.tendsto_inf.mpr ⟨h_x.prodMk h_tau, Filter.tendsto_principal.mpr ?_⟩
      filter_upwards [Filter.mem_inf_of_left hO_nhds] with τ hτ
      exact ⟨(hxStar_spec τ (hO_sub hτ)).1, hO_sub hτ⟩
    have hmax_c : IsMaxOn (fun x => f (x, τ₀)) (Set.Icc 0 1) c := by
      intro x hx
      have hle_ev : ∀ᶠ τ in nhds τ₀ ⊓ Filter.comap xStar (nhds c), f (x, τ) ≤ f (xStar τ, τ) := by
        filter_upwards [Filter.mem_inf_of_left hO_nhds] with τ hτ
        exact (hxStar_spec τ (hO_sub hτ)).2 hx
      have ht_x : Filter.Tendsto (fun τ => f (x, τ))
          (nhds τ₀ ⊓ Filter.comap xStar (nhds c)) (nhds (f (x, τ₀))) := by
        have hfc := (hf (x, τ₀) ⟨hx, hτ₀U⟩).tendsto
        refine hfc.comp (Filter.tendsto_inf.mpr ⟨?_, Filter.tendsto_principal.mpr ?_⟩)
        · rw [nhds_prod_eq]
          exact Filter.Tendsto.prodMk tendsto_const_nhds h_tau
        · filter_upwards [Filter.mem_inf_of_left hO_nhds] with τ hτ
          exact ⟨hx, hO_sub hτ⟩
      have ht_star : Filter.Tendsto (fun τ => f (xStar τ, τ))
          (nhds τ₀ ⊓ Filter.comap xStar (nhds c)) (nhds (f (c, τ₀))) :=
        (hf (c, τ₀) ⟨hc_Icc, hτ₀U⟩).tendsto.comp h_pair
      exact le_of_tendsto_of_tendsto ht_x ht_star hle_ev
    exact hxStar_uniq τ₀ hτ₀U c hc_Icc hmax_c
  have hV_deriv : ∀ τ₀ ∈ O, HasDerivAt V (f_t (xStar τ₀, τ₀)) τ₀ := by
    intro τ₀ hτ₀
    have hτ₀U : τ₀ ∈ U := hO_sub hτ₀
    have hx₀_Icc : xStar τ₀ ∈ Set.Icc (0 : ℝ) 1 := (hxStar_spec τ₀ hτ₀U).1
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hft_cont := (hft (xStar τ₀, τ₀) ⟨hx₀_Icc, hτ₀U⟩).tendsto
    rw [Metric.tendsto_nhdsWithin_nhds] at hft_cont
    obtain ⟨η, hη_pos, hη_ball⟩ := hft_cont (ε / 2) (half_pos hε)
    obtain ⟨rO, hrO_pos, hrO_sub⟩ := Metric.isOpen_iff.mp hO_open τ₀ hτ₀
    have hx_cont_at : ContinuousAt xStar τ₀ := (hxStar_cont τ₀ hτ₀).continuousAt (hO_open.mem_nhds hτ₀)
    obtain ⟨rX, hrX_pos, hrX_ball⟩ := Metric.continuousAt_iff.mp hx_cont_at η hη_pos
    refine ⟨min (min rO rX) η, lt_min (lt_min hrO_pos hrX_pos) hη_pos, fun t ht_ne ht_dist => ?_⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht_ne
    rw [Real.dist_eq, sub_zero] at ht_dist
    set τ := τ₀ + t
    have hτ_dist : dist τ τ₀ < min (min rO rX) η := by
      simpa [τ, Real.dist_eq] using ht_dist
    have hτ_O : τ ∈ O := hrO_sub (hτ_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hτ_U : τ ∈ U := hO_sub hτ_O
    have hxτ_dist : dist (xStar τ) (xStar τ₀) < η :=
      hrX_ball (hτ_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hsub_O : Set.uIcc τ₀ τ ⊆ O := fun σ hσ => by
      apply hrO_sub
      have hd : dist σ τ₀ ≤ dist τ τ₀ := by
        rw [Real.dist_eq, Real.dist_eq]
        rcases Set.mem_uIcc.mp hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          exact sub_le_sub_right h2 τ₀
        · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
          linarith
      exact hd.trans_lt (hτ_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hsub_U : Set.uIcc τ₀ τ ⊆ U := hsub_O.trans hO_sub
    have hft_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, dist x (xStar τ₀) < η →
        ∀ σ ∈ Set.uIcc τ₀ τ, |f_t (x, σ) - f_t (xStar τ₀, τ₀)| < ε / 2 := by
      intro x hx hxd σ hσ
      have hσ_dist : dist σ τ₀ < η := by
        have hd : dist σ τ₀ ≤ dist τ τ₀ := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases Set.mem_uIcc.mp hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
            exact sub_le_sub_right h2 τ₀
          · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
            linarith
        exact hd.trans_lt (hτ_dist.trans_le (min_le_right _ _))
      have hpdist : dist (x, σ) (xStar τ₀, τ₀) < η := max_lt hxd hσ_dist
      simpa [Real.dist_eq] using hη_ball ⟨hx, hsub_U hσ⟩ hpdist
    have hmvt : ∀ x ∈ Set.Icc (0 : ℝ) 1, dist x (xStar τ₀) < η →
        |(f (x, τ) - f (x, τ₀)) - f_t (xStar τ₀, τ₀) * t| ≤ (ε / 2) * |t| := by
      intro x hx hxd
      rcases lt_trichotomy τ₀ τ with hlt | heq | hgt
      · have hcd : ContinuousOn (fun σ => f (x, σ)) (Set.Icc τ₀ τ) := fun σ hσ =>
          (hderiv x hx σ (hsub_U (Set.Icc_subset_uIcc hσ))).continuousAt.continuousWithinAt
        have hhd : ∀ σ ∈ Set.Ioo τ₀ τ, HasDerivAt (fun σ => f (x, σ)) (f_t (x, σ)) σ := fun σ hσ =>
          hderiv x hx σ (hsub_U (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hσ)))
        obtain ⟨σ, hσ_oo, hslope⟩ := exists_hasDerivAt_eq_slope (fun σ => f (x, σ))
          (fun σ => f_t (x, σ)) hlt hcd hhd
        have ht_pos : 0 < t := by linarith
        have hdiff_eq : f (x, τ) - f (x, τ₀) = f_t (x, σ) * t := by
          rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
          have hsub_t : τ - τ₀ = t := by simp [τ]
          linarith
        rw [hdiff_eq, ← sub_mul, abs_mul, abs_of_pos ht_pos]
        have hσ_u : σ ∈ Set.uIcc τ₀ τ := Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hσ_oo)
        exact mul_le_mul_of_nonneg_right (hft_bound x hx hxd σ hσ_u).le ht_pos.le
      · exfalso; apply ht_ne; linarith
      · have hcd : ContinuousOn (fun σ => f (x, σ)) (Set.Icc τ τ₀) := fun σ hσ =>
          (hderiv x hx σ (hsub_U (Set.Icc_subset_uIcc' hσ))).continuousAt.continuousWithinAt
        have hhd : ∀ σ ∈ Set.Ioo τ τ₀, HasDerivAt (fun σ => f (x, σ)) (f_t (x, σ)) σ := fun σ hσ =>
          hderiv x hx σ (hsub_U (Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hσ)))
        obtain ⟨σ, hσ_oo, hslope⟩ := exists_hasDerivAt_eq_slope (fun σ => f (x, σ))
          (fun σ => f_t (x, σ)) hgt hcd hhd
        have hdiff_eq : f (x, τ) - f (x, τ₀) = f_t (x, σ) * t := by
          rw [eq_div_iff (ne_of_gt (sub_pos.mpr hgt))] at hslope
          have hsub_t : τ₀ - τ = -t := by simp [τ]
          linarith
        rw [hdiff_eq, ← sub_mul, abs_mul]
        have hσ_u : σ ∈ Set.uIcc τ₀ τ := Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hσ_oo)
        exact mul_le_mul_of_nonneg_right (hft_bound x hx hxd σ hσ_u).le (abs_nonneg t)
    have hb0 := hmvt (xStar τ₀) hx₀_Icc (by simpa using hη_pos)
    have hb1 := hmvt (xStar τ) (hxStar_spec τ hτ_U).1 hxτ_dist
    have hV_lo : f (xStar τ₀, τ) - f (xStar τ₀, τ₀) ≤ V τ - V τ₀ := by
      rw [hV_eq τ hτ_U, hV_eq τ₀ hτ₀U]
      exact sub_le_sub_right ((hxStar_spec τ hτ_U).2 hx₀_Icc) _
    have hV_hi : V τ - V τ₀ ≤ f (xStar τ, τ) - f (xStar τ, τ₀) := by
      rw [hV_eq τ hτ_U, hV_eq τ₀ hτ₀U]
      exact sub_le_sub_left ((hxStar_spec τ₀ hτ₀U).2 (hxStar_spec τ hτ_U).1) _
    have hdiff_abs : |(V (τ₀ + t) - V τ₀) - f_t (xStar τ₀, τ₀) * t| ≤ (ε / 2) * |t| := by
      rw [abs_le] at hb0 hb1 ⊢
      refine ⟨?_, ?_⟩
      · change -((ε / 2) * |t|) ≤ (V τ - V τ₀) - f_t (xStar τ₀, τ₀) * t
        linarith [hb0.1, hV_lo]
      · change (V τ - V τ₀) - f_t (xStar τ₀, τ₀) * t ≤ (ε / 2) * |t|
        linarith [hb1.2, hV_hi]
    have hsl : |t⁻¹ * (V (τ₀ + t) - V τ₀) - f_t (xStar τ₀, τ₀)| =
        |(V (τ₀ + t) - V τ₀) - f_t (xStar τ₀, τ₀) * t| / |t| := by
      have h_eq : t⁻¹ * (V (τ₀ + t) - V τ₀) - f_t (xStar τ₀, τ₀) =
          ((V (τ₀ + t) - V τ₀) - f_t (xStar τ₀, τ₀) * t) / t := by
        field_simp [ht_ne]
      rw [h_eq, abs_div]
    rw [smul_eq_mul, Real.dist_eq, hsl]
    have hle_half : |(V (τ₀ + t) - V τ₀) - f_t (xStar τ₀, τ₀) * t| / |t| ≤ ε / 2 := by
      rw [div_le_iff₀ (abs_pos.mpr ht_ne)]
      exact hdiff_abs
    exact hle_half.trans_lt (half_lt_self hε)
  have hderiv_O : ∀ τ ∈ O, deriv V τ = f_t (xStar τ, τ) := fun τ hτ =>
    (hV_deriv τ hτ).deriv
  have hcont_deriv : ContinuousOn (deriv V) O := by
    have hcomp : ContinuousOn (fun τ => f_t (xStar τ, τ)) O := by
      refine hft.comp (hxStar_cont.prodMk continuousOn_id) (fun τ hτ => ?_)
      exact ⟨(hxStar_spec τ (hO_sub hτ)).1, hO_sub hτ⟩
    exact hcomp.congr (fun τ hτ => hderiv_O τ hτ)
  have hdiff_O : DifferentiableOn ℝ V O := fun τ hτ =>
    (hV_deriv τ hτ).differentiableAt.differentiableWithinAt
  have hcd_O : ContDiffOn ℝ 1 V O := by
    rw [contDiffOn_one_iff_derivWithin hO_open.uniqueDiffOn]
    exact ⟨hdiff_O, hcont_deriv.congr (fun τ hτ => derivWithin_of_isOpen hO_open hτ)⟩
  exact ⟨hcd_O.contDiffAt (hO_open.mem_nhds ht₀_O), xStar t₀,
    (hxStar_spec t₀ (hO_sub ht₀_O)).1, (hxStar_spec t₀ (hO_sub ht₀_O)).2,
    hderiv_O t₀ ht₀_O⟩

/-- Check whether `I` isolates a single boundary point or narrow candidate region on `[0, 1]`. -/
def isIsolatedHull (p : Nat) (I : SInterval) : Bool :=
  match I with
  | ⟨.finite a, .finite b⟩ =>
      a == b || (2 * (b - a) < BinaryGrid.scale p &&
        b - a ≤ Max.max (2 : Int) (BinaryGrid.scale p >>> 3))
  | _ => false

/-- Lift parametric optimization `max_{x ∈ [0, 1]} f(x, y)` to `Carrier s`:
    - `s = []`: scalar `max01`.
    - `s = [1]`: when a unique interior/boundary maximizer cell is isolated and `(f argHull).smooth`,
      lifts with `smooth := true` and order-1 envelope derivative; otherwise falls back to
      `smooth := false` via `nonsmoothValue`.
    - Any other `s`: tight value enclosure via `nonsmoothValue s` (`smooth := false`). -/
def max01Carrier (p maxSteps : Nat) : (s : Shape) →
    (SInterval → Carrier s) → (SInterval → Carrier [1]) → Carrier s
  | [], f, f1 => max01 p maxSteps (fun I => Carrier.valInterval [] (f I)) f1
  | [1], f, f1 =>
      let v0 := max01 p maxSteps (fun I => Carrier.valInterval [1] (f I)) f1
      let argHull := argmax01 p maxSteps (fun I => Carrier.valInterval [1] (f I)) f1
      let jCand := f argHull
      if isIsolatedHull p argHull && jCand.smooth then
        let val0 := v0.join (jCand.get ⟨0, Nat.zero_lt_succ 1⟩)
        Jet.ofFn true fun k => if k.1 = 0 then val0 else jCand.get k
      else
        nonsmoothValue [1] v0
  | 0 :: ds, f, f1 =>
      nonsmoothValue (0 :: ds) (max01 p maxSteps (fun I => Carrier.valInterval (0 :: ds) (f I)) f1)
  | (d + 2) :: ds, f, f1 =>
      nonsmoothValue ((d + 2) :: ds) (max01 p maxSteps (fun I => Carrier.valInterval ((d + 2) :: ds) (f I)) f1)
  | 1 :: d' :: ds', f, f1 =>
      nonsmoothValue (1 :: d' :: ds') (max01 p maxSteps (fun I => Carrier.valInterval (1 :: d' :: ds') (f I)) f1)

/-- Value enclosure of `max01Carrier` is unconditionally sound for any `s : Shape` and any
    continuous `x ↦ f (x, y₀)` on `[0, 1]`. -/
theorem mem_valInterval_max01Carrier {p maxSteps : Nat} {s : Shape}
    {f : ℝ × DomPoint s → ℝ} {fI : SInterval → Carrier s} {f1 : SInterval → Carrier [1]}
    {y₀ : DomPoint s}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p s (fI I) y₀ (fun y => f (x, y)))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f (t, y₀)))
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (0 : ℝ) 1)) :
    SInterval.mem p (sSup ((fun x => f (x, y₀)) '' Set.Icc (0 : ℝ) 1))
      (Carrier.valInterval s (max01Carrier p maxSteps s fI f1)) := by
  have hv0 : SInterval.mem p (sSup ((fun x => f (x, y₀)) '' Set.Icc (0 : ℝ) 1))
      (max01 p maxSteps (fun I => Carrier.valInterval s (fI I)) f1) :=
    mem_max01 (f := fun x => f (x, y₀))
      (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
  have hval_nonsmooth : ∀ (s : Shape) (I : SInterval),
      Carrier.valInterval s (nonsmoothValue s I) = I := by
    intro s I
    induction s with
    | nil => rfl
    | cons d ds ih =>
        simp only [Carrier.valInterval, nonsmoothValue, Jet.get_ofFn, ↓reduceIte]
        exact ih
  cases s with
  | nil => exact hv0
  | cons d ds =>
      cases d with
      | zero =>
          simp only [max01Carrier, hval_nonsmooth]
          exact hv0
      | succ d' =>
          cases d' with
          | zero =>
              cases ds with
              | nil =>
                  unfold max01Carrier
                  dsimp only
                  by_cases hiso : (isIsolatedHull p (argmax01 p maxSteps
                      (fun I => Carrier.valInterval [1] (fI I)) f1) &&
                      (fI (argmax01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1)).smooth) = true
                  · simp only [hiso, ↓reduceIte]
                    have harg : ∀ x ∈ Set.Icc (0 : ℝ) 1,
                        f (x, y₀) = sSup ((fun z => f (z, y₀)) '' Set.Icc (0 : ℝ) 1) →
                        SInterval.mem p x
                          (argmax01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1) :=
                      mem_argmax01 (f := fun x => f (x, y₀))
                        (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
                    obtain ⟨xMax, hxMax, hIsMax⟩ :=
                      isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩ hcont
                    have hsup_eq : sSup ((fun z => f (z, y₀)) '' Set.Icc (0 : ℝ) 1) = f (xMax, y₀) :=
                      sSup_eq_of_isMaxOn hcont hxMax hIsMax
                    have hx_arg := harg xMax hxMax hsup_eq.symm
                    have hcand : SInterval.mem p (f (xMax, y₀))
                        ((fI (argmax01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1)).get
                          ⟨0, Nat.zero_lt_succ 1⟩) :=
                      (hfI _ xMax hx_arg).1
                    simp only [Carrier.valInterval, Jet.get_ofFn, ↓reduceIte]
                    rw [hsup_eq] at hv0 ⊢
                    exact SInterval.mem_join hv0 hcand
                  · simp only [hiso, Bool.false_eq_true, ↓reduceIte]
                    rw [hval_nonsmooth]
                    exact hv0
              | cons d'' ds'' =>
                  simp only [max01Carrier, hval_nonsmooth]
                  exact hv0
          | succ n =>
              simp only [max01Carrier, hval_nonsmooth]
              exact hv0

/-- Unconditional soundness of `max01Carrier` whenever it takes the `smooth = false` fallback
    (or `s = []`). -/
theorem soundAt_max01Carrier_nonsmooth {p maxSteps : Nat} {s : Shape}
    {f : ℝ × DomPoint s → ℝ} {fI : SInterval → Carrier s} {f1 : SInterval → Carrier [1]}
    {y₀ : DomPoint s}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p s (fI I) y₀ (fun y => f (x, y)))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f (t, y₀)))
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (0 : ℝ) 1))
    (hnsm : s ≠ [] → carrierIsSmooth s (max01Carrier p maxSteps s fI f1) = false) :
    SoundAt p s (max01Carrier p maxSteps s fI f1) y₀
      (fun y => sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) := by
  have hv := mem_valInterval_max01Carrier (maxSteps := maxSteps) hfI hf1 hcont
  cases s with
  | nil => exact hv
  | cons d ds =>
      have hsm : (max01Carrier p maxSteps (d :: ds) fI f1).smooth = false :=
        hnsm (by simp)
      rcases y₀ with ⟨t₀, y'⟩
      refine ⟨?_, fun h => by simp [hsm] at h⟩
      have hv0 : SInterval.mem p (sSup ((fun x => f (x, (t₀, y'))) '' Set.Icc (0 : ℝ) 1))
          (max01 p maxSteps (fun I => Carrier.valInterval (d :: ds) (fI I)) f1) :=
        mem_max01 (f := fun x => f (x, (t₀, y')))
          (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
      cases d with
      | zero =>
          simp only [max01Carrier, nonsmoothValue, Jet.get_ofFn, ↓reduceIte]
          exact soundAt_nonsmoothValue (g := fun y =>
            sSup ((fun x => f (x, (t₀, y))) '' Set.Icc (0 : ℝ) 1)) hv0
      | succ d' =>
          cases d' with
          | zero =>
              cases ds with
              | nil =>
                  cases y'
                  cases hmax : max01Carrier p maxSteps [1] fI f1 with
                  | mk coeffs sz sm =>
                      rw [hmax] at hv
                      simp only [Carrier.valInterval] at hv
                      simpa [SoundAt] using hv
              | cons d'' ds'' =>
                  simp only [max01Carrier, nonsmoothValue, Jet.get_ofFn, ↓reduceIte]
                  exact soundAt_nonsmoothValue (g := fun y =>
                    sSup ((fun x => f (x, (t₀, y))) '' Set.Icc (0 : ℝ) 1)) hv0
          | succ n =>
              simp only [max01Carrier, nonsmoothValue, Jet.get_ofFn, ↓reduceIte]
              exact soundAt_nonsmoothValue (g := fun y =>
                sSup ((fun x => f (x, (t₀, y))) '' Set.Icc (0 : ℝ) 1)) hv0

/-- Full `SoundAt` soundness theorem for `max01Carrier` on `s = [1]` (with `EnvelopeSmoothOn`
    certifying the order-1 envelope derivative when `smooth = true`, and unconditional fallback
    when `smooth = false`), as well as unconditional value soundness for any other `s : Shape`. -/
theorem soundAt_max01Carrier {p maxSteps : Nat} {s : Shape}
    {f : ℝ × DomPoint s → ℝ} {fI : SInterval → Carrier s} {f1 : SInterval → Carrier [1]}
    {y₀ : DomPoint s}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p s (fI I) y₀ (fun y => f (x, y)))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f (t, y₀)))
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (0 : ℝ) 1))
    (henv : match s, y₀ with
      | [1], (t₀, ()) =>
          (max01Carrier p maxSteps [1] fI f1).smooth = true →
          ∃ f_t : ℝ × ℝ → ℝ,
            EnvelopeSmoothOn (fun (x, t) => f (x, (t, ()))) f_t t₀
      | _, _ => True) :
    SoundAt p s (max01Carrier p maxSteps s fI f1) y₀
      (fun y => sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) := by
  have hv := mem_valInterval_max01Carrier (maxSteps := maxSteps) hfI hf1 hcont
  cases s with
  | nil => exact hv
  | cons d ds =>
      cases d with
      | zero =>
          rcases y₀ with ⟨t₀, y'⟩
          have hv0 : SInterval.mem p (sSup ((fun x => f (x, (t₀, y'))) '' Set.Icc (0 : ℝ) 1))
              (max01 p maxSteps (fun I => Carrier.valInterval (0 :: ds) (fI I)) f1) :=
            mem_max01 (f := fun x => f (x, (t₀, y')))
              (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
          simp only [max01Carrier]
          exact soundAt_nonsmoothValue (g := fun y =>
            sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) hv0
      | succ d' =>
          cases d' with
          | zero =>
              cases ds with
              | nil =>
                  rcases y₀ with ⟨t₀, u⟩
                  cases u
                  unfold max01Carrier
                  dsimp only
                  by_cases hcond : (isIsolatedHull p (argmax01 p maxSteps
                      (fun I => Carrier.valInterval [1] (fI I)) f1) &&
                      (fI (argmax01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1)).smooth) = true
                  · simp only [hcond, ↓reduceIte]
                    rcases Bool.and_eq_true_iff.1 hcond with ⟨_, hcand_sm⟩
                    have hsm_res : (max01Carrier p maxSteps [1] fI f1).smooth = true := by
                      simp [max01Carrier, hcond]
                    obtain ⟨f_t, henv'⟩ := henv hsm_res
                    obtain ⟨hcd_V, xStar, hxStar_Icc, hxStar_max, hderiv_V⟩ :=
                      envelope_contDiffAt_one henv'
                    set argHull := argmax01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1
                    have hxStar_arg : SInterval.mem p xStar argHull := by
                      apply mem_argmax01_isMaxOn (f := fun x => f (x, (t₀, ())))
                        (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont xStar hxStar_Icc
                      exact hxStar_max
                    have hcand_sound := hfI argHull xStar hxStar_arg
                    have hv0 : SInterval.mem p (sSup ((fun x => f (x, (t₀, ()))) '' Set.Icc (0 : ℝ) 1))
                        (max01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1) :=
                      mem_max01 (f := fun x => f (x, (t₀, ())))
                        (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
                    have hV0_mem : SInterval.mem p (sSup ((fun x => f (x, (t₀, ()))) '' Set.Icc (0 : ℝ) 1))
                        ((max01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1).join
                          ((fI argHull).get ⟨0, Nat.zero_lt_succ 1⟩)) := by
                      have hsup_eq : sSup ((fun x => f (x, (t₀, ()))) '' Set.Icc (0 : ℝ) 1) =
                          f (xStar, (t₀, ())) :=
                        sSup_eq_of_isMaxOn hcont hxStar_Icc hxStar_max
                      have h0' : SInterval.mem p (f (xStar, (t₀, ())))
                          ((fI argHull).get ⟨0, Nat.zero_lt_succ 1⟩) := hcand_sound.1
                      rw [← hsup_eq] at h0'
                      exact SInterval.mem_join hv0 h0'
                    refine ⟨by simpa [SoundAt] using hV0_mem, fun _ => ?_⟩
                    have hcont_V : ContinuousAt (fun q : ℝ × DomPoint [] =>
                        sSup ((fun x => f (x, q)) '' Set.Icc (0 : ℝ) 1)) (t₀, ()) := by
                      have hcd_prod : ContinuousAt (fun τ =>
                          sSup ((fun x => f (x, (τ, ()))) '' Set.Icc (0 : ℝ) 1)) t₀ := by
                        simpa only using hcd_V.continuousAt
                      have hcomp_eq : (fun q : ℝ × DomPoint [] =>
                          sSup ((fun x => f (x, q)) '' Set.Icc (0 : ℝ) 1)) =
                          (fun τ => sSup ((fun x => f (x, (τ, ()))) '' Set.Icc (0 : ℝ) 1)) ∘ Prod.fst := by
                        funext ⟨τ, u⟩
                        cases u
                        rfl
                      rw [hcomp_eq]
                      exact hcd_prod.comp continuousAt_fst
                    refine ⟨hcont_V, Filter.Eventually.of_forall fun _ => hcd_V, fun k => ?_⟩
                    rcases k with ⟨k, hk⟩
                    cases k with
                    | zero =>
                        simpa [SoundAt, Jet.get_ofFn, taylorCoeff_zero] using hV0_mem
                    | succ k' =>
                        have hk0 : k' = 0 := by omega
                        subst hk0
                        simp only [Jet.get_ofFn, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                          ↓reduceIte, SoundAt]
                        change SInterval.mem p (taylorCoeff 1
                          (fun τ => sSup ((fun x => f (x, (τ, ()))) '' Set.Icc (0 : ℝ) 1)) t₀)
                          ((fI argHull).get ⟨1, by omega⟩)
                        rw [taylorCoeff_one]
                        dsimp only at hderiv_V
                        rcases henv' with ⟨U, hU, _, _, hderiv_f, _⟩
                        dsimp only at hderiv_f
                        have hft_eq : deriv (fun τ => f (xStar, (τ, ()))) t₀ = f_t (xStar, t₀) :=
                          (hderiv_f xStar hxStar_Icc t₀ (mem_of_mem_nhds hU)).deriv
                        have hd_mem : SInterval.mem p (deriv (fun τ => f (xStar, (τ, ()))) t₀)
                            ((fI argHull).get ⟨1, by omega⟩) := by
                          simpa [taylorCoeff_one, SoundAt] using (hcand_sound.2 hcand_sm).2.2 ⟨1, by omega⟩
                        rw [hderiv_V, ← hft_eq]
                        exact hd_mem
                  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, nonsmoothValue]
                    have hv0 : SInterval.mem p (sSup ((fun x => f (x, (t₀, ()))) '' Set.Icc (0 : ℝ) 1))
                        (max01 p maxSteps (fun I => Carrier.valInterval [1] (fI I)) f1) :=
                      mem_max01 (f := fun x => f (x, (t₀, ())))
                        (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
                    exact ⟨by simpa [SoundAt] using hv0, fun h => by simp at h⟩
              | cons d'' ds'' =>
                  rcases y₀ with ⟨t₀, y'⟩
                  have hv0 : SInterval.mem p (sSup ((fun x => f (x, (t₀, y'))) '' Set.Icc (0 : ℝ) 1))
                      (max01 p maxSteps (fun I => Carrier.valInterval (1 :: d'' :: ds'') (fI I)) f1) :=
                    mem_max01 (f := fun x => f (x, (t₀, y')))
                      (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
                  simp only [max01Carrier]
                  exact soundAt_nonsmoothValue (g := fun y =>
                    sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) hv0
          | succ n =>
              rcases y₀ with ⟨t₀, y'⟩
              have hv0 : SInterval.mem p (sSup ((fun x => f (x, (t₀, y'))) '' Set.Icc (0 : ℝ) 1))
                  (max01 p maxSteps (fun I => Carrier.valInterval ((n + 2) :: ds) (fI I)) f1) :=
                mem_max01 (f := fun x => f (x, (t₀, y')))
                  (fun I x hx => Carrier.mem_valInterval (hfI I x hx)) hf1 hcont
              simp only [max01Carrier]
              exact soundAt_nonsmoothValue (g := fun y =>
                sSup ((fun x => f (x, y)) '' Set.Icc (0 : ℝ) 1)) hv0

/-- Parametric minimum lifted to `Carrier s` via exact negation duality. -/
def min01Carrier (p maxSteps : Nat) (s : Shape)
    (f : SInterval → Carrier s) (f1 : SInterval → Carrier [1]) : Carrier s :=
  Carrier.neg s (max01Carrier p maxSteps s (fun I => Carrier.neg s (f I))
    (fun I => Carrier.neg [1] (f1 I)))

/-- Value enclosure of `min01Carrier` is unconditionally sound for any `s : Shape` and
    any continuous `x ↦ f (x, y₀)` on `[0, 1]`. -/
theorem mem_valInterval_min01Carrier {p maxSteps : Nat} {s : Shape}
    {f : ℝ × DomPoint s → ℝ} {fI : SInterval → Carrier s} {f1 : SInterval → Carrier [1]}
    {y₀ : DomPoint s}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p s (fI I) y₀ (fun y => f (x, y)))
    (hf1 : ∀ (I : SInterval) (t₀ : ℝ), SInterval.mem p t₀ I →
      SoundAt p [1] (f1 I) (t₀, ()) (fun (t, _) => f (t, y₀)))
    (hcont : ContinuousOn (fun x => f (x, y₀)) (Set.Icc (0 : ℝ) 1)) :
    SInterval.mem p (sInf ((fun x => f (x, y₀)) '' Set.Icc (0 : ℝ) 1))
      (Carrier.valInterval s (min01Carrier p maxSteps s fI f1)) := by
  have hm := mem_valInterval_max01Carrier (p := p) (maxSteps := maxSteps) (s := s)
    (f := fun q => -f q) (fI := fun I => Carrier.neg s (fI I))
    (f1 := fun I => Carrier.neg [1] (f1 I)) (y₀ := y₀)
    (fun I x hx => Carrier.soundAt_neg (hfI I x hx))
    (fun I t₀ ht₀ => Carrier.soundAt_neg (hf1 I t₀ ht₀))
    hcont.neg
  rw [sInf_eq_neg_sSup_neg hcont, min01Carrier, valInterval_neg]
  exact SInterval.mem_neg hm

/-! ### Dedekind Cut Bisection (`dedekindCut`, `dedekindCut01`) -/

/-- Probe left subintervals `(a + m) / 2, ...` when the midpoint cut value is indeterminate. -/
def probeLeft (cut : SInterval → SInterval) : Nat → Int → Int → Int
  | 0, a, _ => a
  | k + 1, a, m =>
      if a + 1 < m then
        let q := (a + m) / 2
        if (cut (SInterval.point q)).isNeg then q
        else probeLeft cut k a q
      else a

/-- Probe right subintervals `(m + b) / 2, ...` when the midpoint cut value is indeterminate. -/
def probeRight (cut : SInterval → SInterval) : Nat → Int → Int → Int
  | 0, _, b => b
  | k + 1, m, b =>
      if m + 1 < b then
        let q := (m + b) / 2
        if (cut (SInterval.point q)).isPos then q
        else probeRight cut k q b
      else b

private theorem probeLeft_spec {p : Nat} {cut : SInterval → SInterval} {r : ℝ}
    {lo0 hi0 : Int}
    (hleft : ∀ z : Int, lo0 ≤ z → z ≤ hi0 →
      (cut (SInterval.point z)).isNeg = true → BinaryGrid.value p z ≤ r)
    (k : Nat) {a m : Int} (hlo0 : lo0 ≤ a) (hhi0 : m ≤ hi0)
    (ham : a ≤ m) (har : BinaryGrid.value p a ≤ r) :
    let a' := probeLeft cut k a m
    a ≤ a' ∧ a' ≤ m ∧ BinaryGrid.value p a' ≤ r := by
  induction k generalizing a m with
  | zero => exact ⟨le_rfl, ham, har⟩
  | succ k ih =>
      unfold probeLeft
      split
      · rename_i hlt
        dsimp only
        let q := (a + m) / 2
        have hq1 : a ≤ q := by omega
        have hq2 : q ≤ m := by omega
        split
        · rename_i hneg
          exact ⟨hq1, hq2, hleft q (hlo0.trans hq1) (hq2.trans hhi0) hneg⟩
        · have ih' := ih hlo0 (hq2.trans hhi0) hq1 har
          exact ⟨ih'.1, ih'.2.1.trans hq2, ih'.2.2⟩
      · exact ⟨le_rfl, ham, har⟩

private theorem probeRight_spec {p : Nat} {cut : SInterval → SInterval} {r : ℝ}
    {lo0 hi0 : Int}
    (hright : ∀ z : Int, lo0 ≤ z → z ≤ hi0 →
      (cut (SInterval.point z)).isPos = true → r ≤ BinaryGrid.value p z)
    (k : Nat) {m b : Int} (hlo0 : lo0 ≤ m) (hhi0 : b ≤ hi0)
    (hmb : m ≤ b) (hbr : r ≤ BinaryGrid.value p b) :
    let b' := probeRight cut k m b
    m ≤ b' ∧ b' ≤ b ∧ r ≤ BinaryGrid.value p b' := by
  induction k generalizing m b with
  | zero => exact ⟨hmb, le_rfl, hbr⟩
  | succ k ih =>
      unfold probeRight
      split
      · rename_i hlt
        dsimp only
        let q := (m + b) / 2
        have hq1 : m ≤ q := by omega
        have hq2 : q ≤ b := by omega
        split
        · rename_i hpos
          exact ⟨hq1, hq2, hright q (hlo0.trans hq1) (hq2.trans hhi0) hpos⟩
        · have ih' := ih (hlo0.trans hq1) hhi0 hq2 hbr
          exact ⟨hq1.trans ih'.1, ih'.2.1, ih'.2.2⟩
      · exact ⟨hmb, le_rfl, hbr⟩

/-- Bisection loop for monotone Dedekind cuts on `[a, b]`. -/
def dedekindCutGo (cut : SInterval → SInterval) : Nat → Int → Int → SInterval
  | 0, a, b => cellInterval a b
  | steps + 1, a, b =>
      if a + 1 < b then
        let m := (a + b) / 2
        let cm := cut (SInterval.point m)
        if cm.isNeg then
          dedekindCutGo cut steps m b
        else if cm.isPos then
          dedekindCutGo cut steps a m
        else
          let a' := probeLeft cut 4 a m
          let b' := probeRight cut 4 m b
          if a < a' || b' < b then
            dedekindCutGo cut steps a' b'
          else
            cellInterval a b
      else
        cellInterval a b

/-- Monotone Dedekind-cut bisection on `[lo, hi]` (with indeterminate-center probing). -/
def dedekindCut (maxSteps : Nat) (lo hi : Int) (cut : SInterval → SInterval) : SInterval :=
  if lo ≤ hi then dedekindCutGo cut maxSteps lo hi else SInterval.empty

private theorem mem_dedekindCutGo {p steps : Nat} {lo0 hi0 lo hi : Int}
    {cut : SInterval → SInterval} {r : ℝ}
    (hlo0 : lo0 ≤ lo) (hhi0 : hi ≤ hi0)
    (hlo : BinaryGrid.value p lo ≤ r) (hhi : r ≤ BinaryGrid.value p hi)
    (hleft : ∀ z : Int, lo0 ≤ z → z ≤ hi0 →
      (cut (SInterval.point z)).isNeg = true → BinaryGrid.value p z ≤ r)
    (hright : ∀ z : Int, lo0 ≤ z → z ≤ hi0 →
      (cut (SInterval.point z)).isPos = true → r ≤ BinaryGrid.value p z) :
    SInterval.mem p r (dedekindCutGo cut steps lo hi) := by
  induction steps generalizing lo hi with
  | zero => exact (mem_cellInterval_iff p r lo hi).2 ⟨hlo, hhi⟩
  | succ s ih =>
      unfold dedekindCutGo
      split
      · rename_i hlt
        dsimp only
        let m := (lo + hi) / 2
        have hm1 : lo ≤ m := by omega
        have hm2 : m ≤ hi := by omega
        split
        · rename_i hneg
          exact ih (hlo0.trans hm1) hhi0 (hleft m (hlo0.trans hm1) (hm2.trans hhi0) hneg) hhi
        · split
          · rename_i hpos
            exact ih hlo0 (hm2.trans hhi0) hlo (hright m (hlo0.trans hm1) (hm2.trans hhi0) hpos)
          · have hL := probeLeft_spec hleft 4 hlo0 (hm2.trans hhi0) hm1 hlo
            have hR := probeRight_spec hright 4 (hlo0.trans hm1) hhi0 hm2 hhi
            split
            · exact ih (hlo0.trans hL.1) (hR.2.1.trans hhi0) hL.2.2 hR.2.2
            · exact (mem_cellInterval_iff p r lo hi).2 ⟨hlo, hhi⟩
      · exact (mem_cellInterval_iff p r lo hi).2 ⟨hlo, hhi⟩

/-- Soundness of `dedekindCut`: if `r ∈ [lo, hi]` and `cut` separates left (`isNeg ⇒ z ≤ r`)
    from right (`isPos ⇒ r ≤ z`) on `[lo, hi]`, then `r ∈ dedekindCut maxSteps lo hi cut`. -/
theorem mem_dedekindCut {p maxSteps : Nat} {lo hi : Int}
    {cut : SInterval → SInterval} {r : ℝ}
    (hlo : BinaryGrid.value p lo ≤ r) (hhi : r ≤ BinaryGrid.value p hi)
    (hleft : ∀ z : Int, lo ≤ z → z ≤ hi →
      (cut (SInterval.point z)).isNeg = true → BinaryGrid.value p z ≤ r)
    (hright : ∀ z : Int, lo ≤ z → z ≤ hi →
      (cut (SInterval.point z)).isPos = true → r ≤ BinaryGrid.value p z) :
    SInterval.mem p r (dedekindCut maxSteps lo hi cut) := by
  have hle : lo ≤ hi := (BinaryGrid.value_le_value_iff p lo hi).1 (hlo.trans hhi)
  simp only [dedekindCut, hle, ↓reduceIte]
  exact mem_dedekindCutGo le_rfl le_rfl hlo hhi hleft hright

/-- Dedekind cut soundness for any monotone function `g : ℝ → ℝ` (not necessarily continuous)
    satisfying `g r = 0` and enclosed by `cut`. -/
theorem mem_dedekindCut_of_monotone {p maxSteps : Nat} {lo hi : Int}
    {cut : SInterval → SInterval} {g : ℝ → ℝ} {r : ℝ}
    (hlo : BinaryGrid.value p lo ≤ r) (hhi : r ≤ BinaryGrid.value p hi)
    (hg : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (g x) (cut I))
    (hmono : MonotoneOn g (Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi)))
    (hroot : g r = 0) :
    SInterval.mem p r (dedekindCut maxSteps lo hi cut) := by
  apply mem_dedekindCut hlo hhi
  · intro z hzlo hzhi hz
    have hgz : g (BinaryGrid.value p z) < 0 :=
      SInterval.neg_of_isNeg hz (hg _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p z) z).2 rfl))
    by_contra hlt
    have hz_gt : r < BinaryGrid.value p z := lt_of_not_ge hlt
    have hmem_z : BinaryGrid.value p z ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi) :=
      ⟨(BinaryGrid.value_le_value_iff p lo z).2 hzlo, (BinaryGrid.value_le_value_iff p z hi).2 hzhi⟩
    have := hmono ⟨hlo, hhi⟩ hmem_z hz_gt.le
    linarith
  · intro z hzlo hzhi hz
    have hgz : 0 < g (BinaryGrid.value p z) :=
      SInterval.pos_of_isPos hz (hg _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p z) z).2 rfl))
    by_contra hlt
    have hz_lt : BinaryGrid.value p z < r := lt_of_not_ge hlt
    have hmem_z : BinaryGrid.value p z ∈ Set.Icc (BinaryGrid.value p lo) (BinaryGrid.value p hi) :=
      ⟨(BinaryGrid.value_le_value_iff p lo z).2 hzlo, (BinaryGrid.value_le_value_iff p z hi).2 hzhi⟩
    have := hmono hmem_z ⟨hlo, hhi⟩ hz_lt.le
    linarith

/-- Dedekind cut on `[0, 1]` at binary grid precision `p`. -/
def dedekindCut01 (p maxSteps : Nat) (cut : SInterval → SInterval) : SInterval :=
  dedekindCut maxSteps 0 (BinaryGrid.scale p) cut

theorem mem_dedekindCut01 {p maxSteps : Nat} {cut : SInterval → SInterval} {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hleft : ∀ z : Int, 0 ≤ z → z ≤ BinaryGrid.scale p →
      (cut (SInterval.point z)).isNeg = true → BinaryGrid.value p z ≤ r)
    (hright : ∀ z : Int, 0 ≤ z → z ≤ BinaryGrid.scale p →
      (cut (SInterval.point z)).isPos = true → r ≤ BinaryGrid.value p z) :
    SInterval.mem p r (dedekindCut01 p maxSteps cut) :=
  mem_dedekindCut (by simpa [BinaryGrid.value_zero] using h0)
    (by simpa [BinaryGrid.value_scale] using h1) hleft hright

end Smooth.Optimize
