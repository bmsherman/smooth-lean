module

public import Smooth.Core.JetElementary

@[expose] public section

/-!
# Compact Quantification and Cover Verification (`Smooth.Primitives.Optimize.Quantify`)

Grid cell helpers, self-contained cover verification, adaptive predicates on `[0, 1]` and
`[lo, hi]`, branch-and-bound supremum engine (`bnbSup01`), and `forall01`/`exists01`.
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

theorem nonpos_of_hi_isNonpos {p : Nat} {x : ℝ} {I : SInterval}
    (hn : I.hi.isNonpos = true) (hx : SInterval.mem p x I) : x ≤ 0 :=
  SInterval.nonpos_of_isNonpos hn hx

theorem nonneg_of_lo_isNonneg {p : Nat} {x : ℝ} {I : SInterval}
    (hn : I.lo.isNonneg = true) (hx : SInterval.mem p x I) : 0 ≤ x :=
  SInterval.nonneg_of_isNonneg hn hx

theorem mem_foldl_union {α : Type} {p : Nat} {v : ℝ} (g : α → SInterval)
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

theorem isValidCoverFrom_sound {p : Nat} {cur hi : Int} {cells : List (Int × Int)}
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

/-- Parameterized adaptive cover prover on `[lo, hi]`. -/
def forallAdaptivePredBetween (lo hi : Int) (maxSteps : Nat) (pass prune : SInterval → Bool) :
    Option (List (Int × Int)) :=
  if lo ≤ hi then
    forallAdaptivePredGo pass prune maxSteps [(lo, hi)] []
  else none

/-- Parameterized adaptive cover prover on `[0, 1]`. -/
def forallAdaptivePred (p maxSteps : Nat) (pass prune : SInterval → Bool) :
    Option (List (Int × Int)) :=
  forallAdaptivePredGo pass prune maxSteps [(0, BinaryGrid.scale p)] []

private theorem forallAdaptivePredGo_cover {lo hi : Int} {pass prune : SInterval → Bool}
    {steps : Nat} {work acc cells : List (Int × Int)}
    (hpart : isValidPart lo hi (acc.reverse ++ work) = true)
    (hacc : ∀ c ∈ acc, pass (cellInterval c.1 c.2) = true)
    (hres : forallAdaptivePredGo pass prune steps work acc = some cells) :
    isValidCoverFrom lo hi cells = true ∧
      cells.all (fun c => pass (cellInterval c.1 c.2)) = true := by
  induction steps generalizing work acc with
  | zero =>
      cases work with
      | nil =>
          simp only [forallAdaptivePredGo, Option.some.injEq] at hres
          subst hres
          simp only [List.append_nil] at hpart
          refine ⟨isValidCoverFrom_of_isValidPart hpart, ?_⟩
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
          refine ⟨isValidCoverFrom_of_isValidPart hpart, ?_⟩
          rw [List.all_eq_true]
          intro c hc
          exact hacc c (List.mem_reverse.mp hc)
      | cons cell rest =>
          rcases cell with ⟨a, b⟩
          unfold forallAdaptivePredGo at hres
          dsimp only at hres
          split at hres
          · rename_i hpass
            have hpart' : isValidPart lo hi (((a, b) :: acc).reverse ++ rest) = true := by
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

theorem forallAdaptivePredBetween_sound {lo hi : Int} {maxSteps : Nat}
    {pass prune : SInterval → Bool} {cells : List (Int × Int)}
    (hres : forallAdaptivePredBetween lo hi maxSteps pass prune = some cells) :
    lo ≤ hi ∧ isValidCoverFrom lo hi cells = true ∧
      cells.all (fun c => pass (cellInterval c.1 c.2)) = true := by
  unfold forallAdaptivePredBetween at hres
  split at hres
  · rename_i hle
    have hpart0 : isValidPart lo hi (List.reverse [] ++ [(lo, hi)]) = true := by
      simp [isValidPart, hle]
    obtain ⟨hcov, hall⟩ := forallAdaptivePredGo_cover hpart0 (fun _ hc => by simp at hc) hres
    exact ⟨hle, hcov, hall⟩
  · simp at hres

private theorem forallAdaptivePred_cert {p maxSteps : Nat} {pass prune : SInterval → Bool}
    {cells : List (Int × Int)}
    (hres : forallAdaptivePred p maxSteps pass prune = some cells) :
    coverCertPred p cells pass = true := by
  have hle : (0 : Int) ≤ BinaryGrid.scale p := (BinaryGrid.scale_pos p).le
  obtain ⟨hcov, hall⟩ := forallAdaptivePredGo_cover (lo := 0) (hi := BinaryGrid.scale p)
    (by simp [isValidPart, hle]) (fun _ hc => by simp at hc) hres
  simp [coverCertPred, isValidCover01, hcov, hall]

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

theorem removeBestCell_mem_iff {work : List MaxCell} {best : MaxCell}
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

theorem removeBestCell_eq_none {work : List MaxCell}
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

theorem insertCellWork_mem {c : MaxCell} {bestLo : EBound}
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

def SupCellInv (p : Nat) (fI : SInterval → SInterval) (c : MaxCell) : Prop :=
  0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ BinaryGrid.scale p ∧ c.val = fI (cellInterval c.lo c.hi)

private theorem ebound_max_cases (a b : EBound) :
    EBound.max a b = a ∨ EBound.max a b = b := by
  cases a <;> cases b <;> simp [EBound.max, FloatLib.Numerics.Kernel.Z.max_eq]
  exact le_total _ _

private theorem ebound_le_max_left (p : Nat) (a b : EBound) :
    a.toEReal p ≤ (EBound.max a b).toEReal p := by
  rw [EBound.toEReal_max]
  exact le_max_left _ _

private theorem ebound_max_isPos {a b : EBound} (h : (EBound.max a b).isPos = true) :
    a.isPos = true ∨ b.isPos = true := by
  cases a <;> cases b <;>
    simp [EBound.max, EBound.isPos, FloatLib.Numerics.Kernel.Z.max_eq, Int.blt'_eq_true] at h ⊢ <;>
    exact h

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

theorem bnbSup01_sound {p maxSteps : Nat} {f : ℝ → ℝ} {fI : SInterval → SInterval}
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
  cases b <;> simp [EBound.neg, EBound.isPos, EBound.isNeg, FloatLib.Numerics.Kernel.Z.neg_eq, Int.blt'_eq_true]

private theorem ebound_neg_isNeg_iff (b : EBound) : b.neg.isNeg = true ↔ b.isPos = true := by
  cases b <;> simp [EBound.neg, EBound.isPos, EBound.isNeg, FloatLib.Numerics.Kernel.Z.neg_eq, Int.blt'_eq_true]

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


end Smooth.Optimize
