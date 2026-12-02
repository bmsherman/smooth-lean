module

public import Smooth.Cert.Basic

@[expose] public section

/-!
# Adaptive Certificate Generators (`Smooth.Cert.Generate`)

Synthesizes compact, kernel-verifiable certificates (`Smooth.Cert.Basic`) by driving the
verified adaptive solvers in `Smooth.Optimize`, `Smooth.Integral`, `Smooth.Root`, and
`Smooth.Carrier`:

- `genForall01Cert` (`Smooth.Optimize.forall01Adaptive`)
- `genExists01Cert` (`Smooth.Optimize.exists01Search`)
- `genIntegral01RiemannCert` (`adaptiveRiemannPartition` via `Smooth.Integral.adaptiveLoop`)
- `genIntegral01TaylorCert` (`Smooth.Integral.adaptiveTaylorPartition`)
- `genMax01Cert` (`Smooth.Optimize.max01`, `argmax01`, `exists01`)
- `genCutRootCert` (`Smooth.Root.cutRootOn`)
- `genFirstRootCert` (`Smooth.Root.firstRoot`)
- `genNthDerivBoundCert` (`Carrier.extractDeriv`)

Provides round-trip check theorems (`gen..._check`) and end-to-end Mathlib `ℝ` soundness
theorems (`gen..._sound`), plus kernel-checked generate-then-check examples.
-/

namespace Smooth.Cert

open Smooth
open FloatLib.Numerics.Interval
open FloatLib.Numerics.Kernel

/-! ### Adaptive Partition & Cover Helpers -/

private theorem isValidPartition_bisectAt {lo hi : Int} {cells : List (Int × Int)} (idx : Nat)
    (hpart : Smooth.Integral.isValidPartition lo hi cells = true) :
    Smooth.Integral.isValidPartition lo hi (Smooth.Integral.bisectAt idx cells) = true := by
  induction cells generalizing lo idx with
  | nil => simpa [Smooth.Integral.bisectAt] using hpart
  | cons c rest ih =>
      rcases c with ⟨a, b⟩
      simp only [Smooth.Integral.isValidPartition, Bool.and_eq_true, decide_eq_true_eq] at hpart
      cases idx with
      | zero =>
          simp only [Smooth.Integral.bisectAt, Smooth.Integral.isValidPartition,
            Bool.and_eq_true, decide_eq_true_eq, true_and]
          have h1 : a ≤ (a + b) / 2 := by omega
          have h2 : (a + b) / 2 ≤ b := by omega
          exact ⟨⟨hpart.1.1, h1⟩, h2, hpart.2⟩
      | succ i =>
          simp only [Smooth.Integral.bisectAt, Smooth.Integral.isValidPartition,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hpart.1, ih i hpart.2⟩

private theorem map_fst_bisectScoredAt (scoreFn : Int × Int → Bool × Nat × Nat)
    (idx : Nat) (items : List ((Int × Int) × (Bool × Nat × Nat))) :
    (Smooth.Integral.bisectScoredAt scoreFn idx items).map Prod.fst =
      Smooth.Integral.bisectAt idx (items.map Prod.fst) := by
  induction items generalizing idx with
  | nil => simp [Smooth.Integral.bisectScoredAt, Smooth.Integral.bisectAt]
  | cons item rest ih =>
      rcases item with ⟨⟨a, b⟩, _⟩
      cases idx with
      | zero => simp [Smooth.Integral.bisectScoredAt, Smooth.Integral.bisectAt]
      | succ i => simp [Smooth.Integral.bisectScoredAt, Smooth.Integral.bisectAt, ih i]

private theorem isValidPartition_adaptiveLoop (scoreFn : Int × Int → Bool × Nat × Nat) (tol : Nat)
    (steps : Nat) {lo hi : Int} (items : List ((Int × Int) × (Bool × Nat × Nat)))
    (hpart : Smooth.Integral.isValidPartition lo hi (items.map Prod.fst) = true) :
    Smooth.Integral.isValidPartition lo hi (Smooth.Integral.adaptiveLoop scoreFn tol steps items) = true := by
  induction steps generalizing items with
  | zero => exact hpart
  | succ s ih =>
      cases items with
      | nil => exact hpart
      | cons hd rest =>
          rcases hd with ⟨c0, sc0⟩
          simp only [Smooth.Integral.adaptiveLoop]
          split
          · exact hpart
          · apply ih
            rw [map_fst_bisectScoredAt]
            exact isValidPartition_bisectAt _ hpart

private theorem isValidPart_split_mid {lo hi a b : Int} {pfx rest : List (Int × Int)}
    (h : Smooth.Optimize.isValidPart lo hi (pfx ++ (a, b) :: rest) = true)
    (hm1 : a ≤ (a + b) / 2) (hm2 : (a + b) / 2 ≤ b) :
    Smooth.Optimize.isValidPart lo hi (pfx ++ (a, (a + b) / 2) :: ((a + b) / 2, b) :: rest) = true := by
  induction pfx generalizing lo with
  | nil =>
      simp only [List.nil_append, Smooth.Optimize.isValidPart,
        Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨h.1.1, hm1⟩, ⟨trivial, hm2⟩, h.2⟩
  | cons c tl ih =>
      rcases c with ⟨u, v⟩
      simp only [List.cons_append, Smooth.Optimize.isValidPart,
        Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, ih h.2⟩

private theorem isValidCoverFrom_of_isValidPart {cur hi : Int} {cells : List (Int × Int)}
    (hp : Smooth.Optimize.isValidPart cur hi cells = true) :
    Smooth.Optimize.isValidCoverFrom cur hi cells = true := by
  induction cells generalizing cur with
  | nil =>
      simp only [Smooth.Optimize.isValidPart, decide_eq_true_eq] at hp
      simp [Smooth.Optimize.isValidCoverFrom, hp]
  | cons cell rest ih =>
      rcases cell with ⟨a, b⟩
      simp only [Smooth.Optimize.isValidPart, Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ⟨⟨rfl, hab⟩, hrest⟩
      unfold Smooth.Optimize.isValidCoverFrom
      have h1 : (a ≤ a && a ≤ b) = true := by simp [hab]
      simp only [h1, ↓reduceIte]
      exact ih hrest

/-- Adaptive DFS cover builder on `[lo, hi]` for a cell predicate `pred`. -/
def adaptiveCoverBetweenGo (pred : SInterval → Bool) :
    Nat → List (Int × Int) → List (Int × Int) → Option (List (Int × Int))
  | _, [], acc => some acc.reverse
  | 0, _, _ => none
  | steps + 1, (a, b) :: rest, acc =>
      let cell := Smooth.Optimize.cellInterval a b
      if pred cell then
        adaptiveCoverBetweenGo pred steps rest ((a, b) :: acc)
      else if a + 1 < b then
        let m := (a + b) / 2
        adaptiveCoverBetweenGo pred steps ((a, m) :: (m, b) :: rest) acc
      else
        none

/-- Synthesize a verified cover of `[lo, hi]` whose every cell satisfies `pred`. -/
def adaptiveCoverBetween (lo hi maxSteps : Int) (pred : SInterval → Bool) :
    Option (List (Int × Int)) :=
  if lo ≤ hi then
    adaptiveCoverBetweenGo pred maxSteps.toNat [(lo, hi)] []
  else none

private theorem adaptiveCoverBetweenGo_sound {lo hi : Int} {pred : SInterval → Bool}
    {steps : Nat} {work acc cells : List (Int × Int)}
    (hpart : Smooth.Optimize.isValidPart lo hi (acc.reverse ++ work) = true)
    (hacc : ∀ c ∈ acc, pred (Smooth.Optimize.cellInterval c.1 c.2) = true)
    (hres : adaptiveCoverBetweenGo pred steps work acc = some cells) :
    Smooth.Optimize.isValidCoverFrom lo hi cells = true ∧
      cells.all (fun c => pred (Smooth.Optimize.cellInterval c.1 c.2)) = true := by
  induction steps generalizing work acc with
  | zero =>
      cases work with
      | nil =>
          simp only [adaptiveCoverBetweenGo, Option.some.injEq] at hres
          subst hres
          simp only [List.append_nil] at hpart
          refine ⟨isValidCoverFrom_of_isValidPart hpart, ?_⟩
          rw [List.all_eq_true]
          intro c hc
          exact hacc c (List.mem_reverse.mp hc)
      | cons _ _ => simp [adaptiveCoverBetweenGo] at hres
  | succ s ih =>
      cases work with
      | nil =>
          simp only [adaptiveCoverBetweenGo, Option.some.injEq] at hres
          subst hres
          simp only [List.append_nil] at hpart
          refine ⟨isValidCoverFrom_of_isValidPart hpart, ?_⟩
          rw [List.all_eq_true]
          intro c hc
          exact hacc c (List.mem_reverse.mp hc)
      | cons cell rest =>
          rcases cell with ⟨a, b⟩
          unfold adaptiveCoverBetweenGo at hres
          dsimp only at hres
          split at hres
          · rename_i hpass
            have hpart' : Smooth.Optimize.isValidPart lo hi (((a, b) :: acc).reverse ++ rest) = true := by
              simpa [List.reverse_cons, List.append_assoc] using hpart
            have hacc' : ∀ c ∈ (a, b) :: acc, pred (Smooth.Optimize.cellInterval c.1 c.2) = true := by
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact hpass
              · exact hacc c hc'
            exact ih hpart' hacc' hres
          · split at hres
            · have hm1 : a ≤ (a + b) / 2 := by omega
              have hm2 : (a + b) / 2 ≤ b := by omega
              exact ih (isValidPart_split_mid hpart hm1 hm2) hacc hres
            · simp at hres

theorem adaptiveCoverBetween_sound {lo hi maxSteps : Int} {pred : SInterval → Bool}
    {cells : List (Int × Int)}
    (hres : adaptiveCoverBetween lo hi maxSteps pred = some cells) :
    lo ≤ hi ∧ Smooth.Optimize.isValidCoverFrom lo hi cells = true ∧
      cells.all (fun c => pred (Smooth.Optimize.cellInterval c.1 c.2)) = true := by
  unfold adaptiveCoverBetween at hres
  split at hres
  · rename_i hle
    have hpart0 : Smooth.Optimize.isValidPart lo hi (List.reverse [] ++ [(lo, hi)]) = true := by
      simp [Smooth.Optimize.isValidPart, hle]
    obtain ⟨hcov, hall⟩ := adaptiveCoverBetweenGo_sound hpart0 (fun _ hc => by simp at hc) hres
    exact ⟨hle, hcov, hall⟩
  · simp at hres

/-! ### 1. Quantification Certificate Generators (`Forall01Cert`, `Exists01Cert`) -/

/-- Generate a `Forall01Cert` via `Smooth.Optimize.forall01Adaptive`. -/
def genForall01Cert (p maxSteps : Nat) (fI : SInterval → SInterval) : Option Forall01Cert :=
  (Smooth.Optimize.forall01Adaptive p maxSteps fI).map fun cells => ⟨p, cells⟩

theorem genForall01Cert_check {p maxSteps : Nat} {fI : SInterval → SInterval} {cert : Forall01Cert}
    (hgen : genForall01Cert p maxSteps fI = some cert) :
    checkForall01Cert cert fI = true := by
  unfold genForall01Cert at hgen
  cases h : Smooth.Optimize.forall01Adaptive p maxSteps fI with
  | none => simp [h] at hgen
  | some cells =>
      simp only [h, Option.map_some, Option.some.injEq] at hgen
      subst hgen
      exact Smooth.Optimize.forall01Adaptive_cert h

theorem genForall01Cert_sound {p maxSteps : Nat} {fI : SInterval → SInterval} {f : ℝ → ℝ}
    {cert : Forall01Cert}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hgen : genForall01Cert p maxSteps fI = some cert) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x := by
  have hp : cert.p = p := by
    unfold genForall01Cert at hgen
    cases h : Smooth.Optimize.forall01Adaptive p maxSteps fI with
    | none => simp [h] at hgen
    | some cells =>
        simp only [h, Option.map_some, Option.some.injEq] at hgen
        rw [← hgen]
  have hf' : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I → SInterval.mem cert.p (f x) (fI I) := by
    simpa [hp] using hf
  exact checkForall01Cert_sound hf' (genForall01Cert_check hgen)

/-- Generate an `Exists01Cert` via `Smooth.Optimize.exists01Search`. -/
def genExists01Cert (p maxSteps : Nat) (fI : SInterval → SInterval) : Option Exists01Cert :=
  (Smooth.Optimize.exists01Search p maxSteps fI).map fun cell => ⟨p, cell⟩

theorem genExists01Cert_check {p maxSteps : Nat} {fI : SInterval → SInterval} {cert : Exists01Cert}
    (hgen : genExists01Cert p maxSteps fI = some cert) :
    checkExists01Cert cert fI = true := by
  unfold genExists01Cert at hgen
  cases h : Smooth.Optimize.exists01Search p maxSteps fI with
  | none => simp [h] at hgen
  | some cell =>
      simp only [h, Option.map_some, Option.some.injEq] at hgen
      subst hgen
      exact Smooth.Optimize.exists01Search_cert h

theorem genExists01Cert_sound {p maxSteps : Nat} {fI : SInterval → SInterval} {f : ℝ → ℝ}
    {cert : Exists01Cert}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hgen : genExists01Cert p maxSteps fI = some cert) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x := by
  have hp : cert.p = p := by
    unfold genExists01Cert at hgen
    cases h : Smooth.Optimize.exists01Search p maxSteps fI with
    | none => simp [h] at hgen
    | some cell =>
        simp only [h, Option.map_some, Option.some.injEq] at hgen
        rw [← hgen]
  have hf' : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I → SInterval.mem cert.p (f x) (fI I) := by
    simpa [hp] using hf
  exact checkExists01Cert_sound hf' (genExists01Cert_check hgen)

/-! ### 2. Integration Certificate Generators (`Integral01Cert`) -/

/-- Compute uncertainty score `(isUnbounded, estWidth, gridSpan)` from a cell and its enclosure. -/
def scoreOfCellEst (c : Int × Int) (est : SInterval) : Bool × Nat × Nat :=
  if c.1 + 1 < c.2 then
    let span := (c.2 - c.1).toNat
    if est.isEmpty then (false, 0, span)
    else
      match est with
      | ⟨.finite l, .finite u⟩ => (false, (u - l).toNat, span)
      | _ => (true, span, span)
  else
    (false, 0, 0)

def bestCellValIdxAux (curIdx curBestIdx : Nat) (curBestScore : Bool × Nat × Nat) :
    List ((Int × Int) × SInterval × (Bool × Nat × Nat)) → Nat × (Bool × Nat × Nat)
  | [] => (curBestIdx, curBestScore)
  | (_, _, sc) :: rest =>
      if Smooth.Integral.scoreGt sc curBestScore then
        bestCellValIdxAux (curIdx + 1) curIdx sc rest
      else
        bestCellValIdxAux (curIdx + 1) curBestIdx curBestScore rest

def bisectValScoredAt (evalCell : Int → Int → SInterval) :
    Nat → List ((Int × Int) × SInterval × (Bool × Nat × Nat)) →
      List ((Int × Int) × SInterval × (Bool × Nat × Nat))
  | _, [] => []
  | 0, ((a, b), _, _) :: rest =>
      let m := (a + b) / 2
      let v1 := evalCell a m
      let v2 := evalCell m b
      ((a, m), v1, scoreOfCellEst (a, m) v1) ::
        ((m, b), v2, scoreOfCellEst (m, b) v2) :: rest
  | i + 1, item :: rest => item :: bisectValScoredAt evalCell i rest

/-- Single-pass adaptive quadrature loop caching each cell's enclosure alongside its score so
    certificate generation evaluates every cell once instead of twice. -/
def adaptiveLoopWithVal (evalCell : Int → Int → SInterval) (tol : Nat) :
    Nat → List ((Int × Int) × SInterval × (Bool × Nat × Nat)) →
      List ((Int × Int) × SInterval × (Bool × Nat × Nat))
  | 0, items => items
  | steps + 1, items =>
      match items with
      | [] => []
      | (_, _, sc0) :: rest =>
          let (idx, bestSc) := bestCellValIdxAux 1 0 sc0 rest
          if bestSc.2.2 = 0 || (!bestSc.1 && bestSc.2.1 ≤ tol) then
            items
          else
            adaptiveLoopWithVal evalCell tol steps (bisectValScoredAt evalCell idx items)

private theorem bisectValScoredAt_inv (evalCell : Int → Int → SInterval) (idx : Nat)
    {lo hi : Int} (items : List ((Int × Int) × SInterval × (Bool × Nat × Nat)))
    (hpart : Smooth.Integral.isValidPartition lo hi (items.map Prod.fst) = true)
    (heval : ∀ it ∈ items, it.2.1 = evalCell it.1.1 it.1.2) :
    Smooth.Integral.isValidPartition lo hi
        ((bisectValScoredAt evalCell idx items).map Prod.fst) = true ∧
      ∀ it ∈ bisectValScoredAt evalCell idx items, it.2.1 = evalCell it.1.1 it.1.2 := by
  induction items generalizing lo idx with
  | nil => exact ⟨by simpa [bisectValScoredAt] using hpart, fun _ h => by simp [bisectValScoredAt] at h⟩
  | cons item rest ih =>
      rcases item with ⟨⟨a, b⟩, v, sc⟩
      simp only [List.map_cons, Smooth.Integral.isValidPartition, Bool.and_eq_true,
        decide_eq_true_eq] at hpart
      cases idx with
      | zero =>
          simp only [bisectValScoredAt, List.map_cons, Smooth.Integral.isValidPartition,
            Bool.and_eq_true, decide_eq_true_eq, true_and]
          refine ⟨⟨⟨hpart.1.1, by omega⟩, by omega, hpart.2⟩, ?_⟩
          intro it hit
          simp only [List.mem_cons] at hit
          rcases hit with rfl | rfl | hmem
          · rfl
          · rfl
          · exact heval it (by simp [hmem])
      | succ i =>
          obtain ⟨hpart', heval'⟩ := ih i hpart.2 (fun it h => heval it (by simp [h]))
          refine ⟨?_, ?_⟩
          · simp only [bisectValScoredAt, List.map_cons, Smooth.Integral.isValidPartition,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hpart.1, hpart'⟩
          · intro it hit
            simp only [bisectValScoredAt, List.mem_cons] at hit
            rcases hit with rfl | hmem
            · exact heval _ (by simp)
            · exact heval' it hmem

private theorem adaptiveLoopWithVal_inv (evalCell : Int → Int → SInterval) (tol steps : Nat)
    {lo hi : Int} (items : List ((Int × Int) × SInterval × (Bool × Nat × Nat)))
    (hpart : Smooth.Integral.isValidPartition lo hi (items.map Prod.fst) = true)
    (heval : ∀ it ∈ items, it.2.1 = evalCell it.1.1 it.1.2) :
    let out := adaptiveLoopWithVal evalCell tol steps items
    Smooth.Integral.isValidPartition lo hi (out.map Prod.fst) = true ∧
      ∀ it ∈ out, it.2.1 = evalCell it.1.1 it.1.2 := by
  induction steps generalizing items with
  | zero => exact ⟨hpart, heval⟩
  | succ s ih =>
      cases items with
      | nil => exact ⟨hpart, heval⟩
      | cons hd rest =>
          rcases hd with ⟨c0, v0, sc0⟩
          simp only [adaptiveLoopWithVal]
          split
          · exact ⟨hpart, heval⟩
          · obtain ⟨hpart', heval'⟩ := bisectValScoredAt_inv evalCell _ _ hpart heval
            exact ih _ hpart' heval'

private theorem foldl_cached_eq_foldl_eval (evalCell : Int → Int → SInterval)
    (items : List ((Int × Int) × SInterval × (Bool × Nat × Nat)))
    (heval : ∀ it ∈ items, it.2.1 = evalCell it.1.1 it.1.2) (acc : SInterval) :
    items.foldl (fun a it => SInterval.add a it.2.1) acc =
      (items.map Prod.fst).foldl (fun a c => SInterval.add a (evalCell c.1 c.2)) acc := by
  induction items generalizing acc with
  | nil => rfl
  | cons it rest ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [heval it (by simp)]
      exact ih (fun x hx => heval x (by simp [hx])) _

/-- Uncertainty score `(isUnbounded, estWidth, gridSpan)` for adaptive Riemann cell selection. -/
def riemannCellScore (p : Nat) (fI : SInterval → SInterval) (c : Int × Int) : Bool × Nat × Nat :=
  if c.1 + 1 < c.2 then
    scoreOfCellEst c (Smooth.Integral.riemannCell p c.1 c.2 (fI ⟨.finite c.1, .finite c.2⟩))
  else
    (false, 0, 0)

/-- Adaptive Riemann quadrature partition on `[lo, hi]` up to `maxCells` cells. -/
def adaptiveRiemannPartition (p : Nat) (fI : SInterval → SInterval)
    (lo hi : Int) (maxCells : Nat) (tol : Nat := 0) : List (Int × Int) :=
  let scoreFn := riemannCellScore p fI
  Smooth.Integral.adaptiveLoop scoreFn tol (maxCells - 1) [((lo, hi), scoreFn (lo, hi))]

theorem isValidPartition_adaptiveRiemannPartition (p : Nat) (fI : SInterval → SInterval)
    {lo hi : Int} (h : lo ≤ hi) (maxCells : Nat) (tol : Nat := 0) :
    Smooth.Integral.isValidPartition lo hi
      (adaptiveRiemannPartition p fI lo hi maxCells tol) = true := by
  apply isValidPartition_adaptiveLoop
  simp [Smooth.Integral.isValidPartition, h]

/-- Generate a compact adaptive Riemann quadrature certificate on `[0, 1]` evaluating each cell once. -/
def genIntegral01RiemannCert (p maxCells : Nat) (fI : SInterval → SInterval)
    (tol : Nat := 0) : Option Integral01Cert :=
  let evalCell := fun a b => Smooth.Integral.riemannCell p a b (fI ⟨.finite a, .finite b⟩)
  let hi := BinaryGrid.scale p
  let v0 := evalCell 0 hi
  let out := adaptiveLoopWithVal evalCell tol (maxCells - 1) [((0, hi), v0, scoreOfCellEst (0, hi) v0)]
  let cells := out.map Prod.fst
  let valI := out.foldl (fun acc it => SInterval.add acc it.2.1) SInterval.zero
  match valI with
  | ⟨.finite a, .finite b⟩ =>
      if a ≤ b then
        some ⟨p, 0, cells, BinaryGrid.toRat p a, BinaryGrid.toRat p b⟩
      else none
  | _ => none

private theorem genIntegral01RiemannCert_p_and_check {p maxCells : Nat}
    {fI : SInterval → SInterval} {tol : Nat} {cert : Integral01Cert}
    (hgen : genIntegral01RiemannCert p maxCells fI tol = some cert) :
    cert.p = p ∧ checkIntegral01RiemannCert cert fI = true := by
  unfold genIntegral01RiemannCert at hgen
  dsimp only at hgen
  set evalCell : Int → Int → SInterval := fun a b =>
    Smooth.Integral.riemannCell p a b (fI ⟨.finite a, .finite b⟩)
  set hi := BinaryGrid.scale p
  set v0 := evalCell 0 hi
  set out := adaptiveLoopWithVal evalCell tol (maxCells - 1) [((0, hi), v0, scoreOfCellEst (0, hi) v0)]
  have hinv := adaptiveLoopWithVal_inv evalCell tol (maxCells - 1) (lo := 0) (hi := hi)
    [((0, hi), v0, scoreOfCellEst (0, hi) v0)]
    (by simp [Smooth.Integral.isValidPartition, hi, (BinaryGrid.scale_pos p).le])
    (by intro it hit; simp only [List.mem_singleton] at hit; subst hit; rfl)
  obtain ⟨hpart, heval⟩ := hinv
  have hfold_eq := foldl_cached_eq_foldl_eval evalCell out heval SInterval.zero
  set valI := out.foldl (fun acc it => SInterval.add acc it.2.1) SInterval.zero
  cases hval : valI with
  | mk vlo vhi =>
    rw [hval] at hgen
    cases vlo with
    | negInf => simp at hgen
    | posInf => simp at hgen
    | finite a =>
      cases vhi with
      | negInf => simp at hgen
      | posInf => simp at hgen
      | finite b =>
        dsimp only at hgen
        split at hgen
        · rename_i hab
          simp only [Option.some.injEq] at hgen
          subst hgen
          refine ⟨rfl, ?_⟩
          unfold checkIntegral01RiemannCert
          have hsum : sumValidPartition 0 hi (out.map Prod.fst) evalCell SInterval.zero = some valI :=
            sumValidPartition_eq_some_iff.mpr ⟨hpart, hfold_eq⟩
          change (match sumValidPartition 0 hi (out.map Prod.fst) evalCell SInterval.zero with
            | some total => checkRealBound p total (BinaryGrid.toRat p a) (BinaryGrid.toRat p b)
            | none => false) = true
          rw [hsum, hval]
          exact checkRealBound_self hab
        · simp at hgen

theorem genIntegral01RiemannCert_check {p maxCells : Nat} {fI : SInterval → SInterval}
    {tol : Nat} {cert : Integral01Cert}
    (hgen : genIntegral01RiemannCert p maxCells fI tol = some cert) :
    checkIntegral01RiemannCert cert fI = true :=
  (genIntegral01RiemannCert_p_and_check hgen).2

theorem genIntegral01RiemannCert_sound {p maxCells : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {tol : Nat} {cert : Integral01Cert}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hgen : genIntegral01RiemannCert p maxCells fI tol = some cert) :
    (∫ x in (0 : ℝ)..1, f x) ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  obtain ⟨hp, hchk⟩ := genIntegral01RiemannCert_p_and_check hgen
  have hfI' : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I → SInterval.mem cert.p (f x) (fI I) := by
    simpa [hp] using hfI
  exact checkIntegral01RiemannCert_sound hfI' hcont hchk

/-- Generate a compact adaptive order-`n` Taylor quadrature certificate on `[0, 1]`, evaluating
    each cell once via `adaptiveLoopWithVal`. -/
def genIntegral01TaylorCert (p n maxCells : Nat)
    (fMid : SInterval → Carrier [n]) (fCell : SInterval → Carrier [n + 1])
    (tol : Nat := 0) : Option Integral01Cert :=
  let evalCell := fun a b => Smooth.Integral.taylorQuadCell p n a b
    (fMid (Smooth.Integral.midInterval a b)) (fCell ⟨.finite a, .finite b⟩)
  let hi := BinaryGrid.scale p
  let v0 := evalCell 0 hi
  let out := adaptiveLoopWithVal evalCell tol (maxCells - 1) [((0, hi), v0, scoreOfCellEst (0, hi) v0)]
  let cells := out.map Prod.fst
  let valI := out.foldl (fun acc it => SInterval.add acc it.2.1) SInterval.zero
  match valI with
  | ⟨.finite a, .finite b⟩ =>
      if a ≤ b then
        some ⟨p, n, cells, BinaryGrid.toRat p a, BinaryGrid.toRat p b⟩
      else none
  | _ => none

theorem genIntegral01TaylorCert_check_eq {p n maxCells : Nat}
    {fMid : SInterval → Carrier [n]} {fCell : SInterval → Carrier [n + 1]}
    {tol : Nat} {cells : List (Int × Int)} {lo hi : Rat}
    (hgen : genIntegral01TaylorCert p n maxCells fMid fCell tol = some ⟨p, n, cells, lo, hi⟩) :
    checkIntegral01TaylorCert ⟨p, n, cells, lo, hi⟩ fMid fCell = true := by
  unfold genIntegral01TaylorCert at hgen
  dsimp only at hgen
  set evalCell : Int → Int → SInterval := fun a b => Smooth.Integral.taylorQuadCell p n a b
    (fMid (Smooth.Integral.midInterval a b)) (fCell ⟨.finite a, .finite b⟩)
  set hiG := BinaryGrid.scale p
  set v0 := evalCell 0 hiG
  set out := adaptiveLoopWithVal evalCell tol (maxCells - 1) [((0, hiG), v0, scoreOfCellEst (0, hiG) v0)]
  have hinv := adaptiveLoopWithVal_inv evalCell tol (maxCells - 1) (lo := 0) (hi := hiG)
    [((0, hiG), v0, scoreOfCellEst (0, hiG) v0)]
    (by simp [Smooth.Integral.isValidPartition, hiG, (BinaryGrid.scale_pos p).le])
    (by intro it hit; simp only [List.mem_singleton] at hit; subst hit; rfl)
  obtain ⟨hpart, heval⟩ := hinv
  have hfold_eq := foldl_cached_eq_foldl_eval evalCell out heval SInterval.zero
  set valI := out.foldl (fun acc it => SInterval.add acc it.2.1) SInterval.zero
  cases hval : valI with
  | mk vlo vhi =>
    rw [hval] at hgen
    cases vlo with
    | negInf => simp at hgen
    | posInf => simp at hgen
    | finite a =>
      cases vhi with
      | negInf => simp at hgen
      | posInf => simp at hgen
      | finite b =>
        dsimp only at hgen
        split at hgen
        · rename_i hab
          simp only [Option.some.injEq, Integral01Cert.mk.injEq] at hgen
          rcases hgen with ⟨_, _, hcells, hlo, hhi⟩
          subst hcells
          subst hlo
          subst hhi
          unfold checkIntegral01TaylorCert
          have hsum : sumValidPartition 0 hiG (out.map Prod.fst) evalCell SInterval.zero = some valI :=
            sumValidPartition_eq_some_iff.mpr ⟨hpart, hfold_eq⟩
          change (match sumValidPartition 0 hiG (out.map Prod.fst) evalCell SInterval.zero with
            | some total => checkRealBound p total (BinaryGrid.toRat p a) (BinaryGrid.toRat p b)
            | none => false) = true
          rw [hsum, hval]
          exact checkRealBound_self hab
        · simp at hgen

private theorem genIntegral01TaylorCert_eq {p n maxCells : Nat}
    {fMid : SInterval → Carrier [n]} {fCell : SInterval → Carrier [n + 1]}
    {tol : Nat} {cert : Integral01Cert}
    (hgen : genIntegral01TaylorCert p n maxCells fMid fCell tol = some cert) :
    cert.p = p ∧ cert.order = n := by
  unfold genIntegral01TaylorCert at hgen
  dsimp only at hgen
  cases hval : (adaptiveLoopWithVal
      (fun a b => Smooth.Integral.taylorQuadCell p n a b
        (fMid (Smooth.Integral.midInterval a b)) (fCell ⟨.finite a, .finite b⟩))
      tol (maxCells - 1)
      [((0, BinaryGrid.scale p),
        Smooth.Integral.taylorQuadCell p n 0 (BinaryGrid.scale p)
          (fMid (Smooth.Integral.midInterval 0 (BinaryGrid.scale p)))
          (fCell ⟨.finite 0, .finite (BinaryGrid.scale p)⟩),
        scoreOfCellEst (0, BinaryGrid.scale p)
          (Smooth.Integral.taylorQuadCell p n 0 (BinaryGrid.scale p)
            (fMid (Smooth.Integral.midInterval 0 (BinaryGrid.scale p)))
            (fCell ⟨.finite 0, .finite (BinaryGrid.scale p)⟩)))])
      |>.foldl (fun acc it => SInterval.add acc it.2.1) SInterval.zero with
  | mk vlo vhi =>
    rw [hval] at hgen
    cases vlo with
    | negInf => simp at hgen
    | posInf => simp at hgen
    | finite a =>
      cases vhi with
      | negInf => simp at hgen
      | posInf => simp at hgen
      | finite b =>
        dsimp only at hgen
        split at hgen
        · simp only [Option.some.injEq] at hgen; subst hgen; exact ⟨rfl, rfl⟩
        · simp at hgen

theorem genIntegral01TaylorCert_check {p n maxCells : Nat}
    {fMid : SInterval → Carrier [n]} {fCell : SInterval → Carrier [n + 1]}
    {tol : Nat} {cert : Integral01Cert}
    (hgen : genIntegral01TaylorCert p n maxCells fMid fCell tol = some cert) :
    ∃ hord : cert.order = n,
      checkIntegral01TaylorCert cert (hord ▸ fMid) (by rw [hord]; exact fCell) = true := by
  have heq := genIntegral01TaylorCert_eq hgen
  rcases cert with ⟨cp, corder, ccells, clo, chi⟩
  dsimp only at heq
  rcases heq with ⟨rfl, rfl⟩
  exact ⟨rfl, genIntegral01TaylorCert_check_eq hgen⟩

theorem genIntegral01TaylorCert_sound {p n maxCells : Nat} {f : ℝ → ℝ}
    {fMid : SInterval → Carrier [n]} {fCell : SInterval → Carrier [n + 1]}
    {tol : Nat} {cert : Integral01Cert}
    (hfMid : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p [n] (fMid I) (x, ()) (fun q => f q.1))
    (hfCell : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p [n + 1] (fCell I) (x, ()) (fun q => f q.1))
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hgen : genIntegral01TaylorCert p n maxCells fMid fCell tol = some cert) :
    (∫ x in (0 : ℝ)..1, f x) ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  obtain ⟨hp, _⟩ := genIntegral01TaylorCert_eq hgen
  obtain ⟨hord, hchk⟩ := genIntegral01TaylorCert_check hgen
  rcases cert with ⟨cp, corder, ccells, clo, chi⟩
  dsimp only at hp hord
  subst hp
  subst hord
  exact checkIntegral01TaylorCert_sound hfMid hfCell hcont hchk

/-! ### 3. Global Supremum Certificate Generator (`Max01Cert`) -/

/-- Clamp grid coordinate `z` into `[0, BinaryGrid.scale p]`. -/
def clamp01Grid (p : Nat) (z : Int) : Int :=
  Max.max 0 (Min.min (BinaryGrid.scale p) z)

private theorem clamp01Grid_bounds (p : Nat) (z : Int) :
    0 ≤ clamp01Grid p z ∧ clamp01Grid p z ≤ BinaryGrid.scale p := by
  have hsc : 0 ≤ BinaryGrid.scale p := (BinaryGrid.scale_pos p).le
  unfold clamp01Grid
  omega

/-- Choose the candidate grid witness in `[0, 1]` maximizing the lower endpoint of `fI`,
    caching `fI (SInterval.point best)` to avoid redundant point evaluations. -/
def pickBestWitnessWithVal (p : Nat) (fI : SInterval → SInterval) (cands : List Int) :
    Int × SInterval :=
  let v0 := fI (SInterval.point 0)
  cands.foldl (fun (best, fBest) z =>
    let z' := clamp01Grid p z
    let fCand := fI (SInterval.point z')
    if fBest.lo.ble fCand.lo then (z', fCand) else (best, fBest)) (0, v0)

/-- Choose the candidate grid witness in `[0, 1]` maximizing the lower endpoint of `fI`. -/
def pickBestWitness (p : Nat) (fI : SInterval → SInterval) (cands : List Int) : Int :=
  (pickBestWitnessWithVal p fI cands).1

private theorem pickBestWitnessWithVal_spec (p : Nat) (fI : SInterval → SInterval) (cands : List Int) :
    let res := pickBestWitnessWithVal p fI cands
    0 ≤ res.1 ∧ res.1 ≤ BinaryGrid.scale p ∧ res.2 = fI (SInterval.point res.1) := by
  have hfold : ∀ (xs : List Int) (init : Int) (fInit : SInterval),
      0 ≤ init → init ≤ BinaryGrid.scale p → fInit = fI (SInterval.point init) →
      let res := xs.foldl (fun (best, fBest) z =>
        let z' := clamp01Grid p z
        let fCand := fI (SInterval.point z')
        if fBest.lo.ble fCand.lo then (z', fCand) else (best, fBest)) (init, fInit)
      0 ≤ res.1 ∧ res.1 ≤ BinaryGrid.scale p ∧ res.2 = fI (SInterval.point res.1) := by
    intro xs
    induction xs with
    | nil => intro init fInit h0 h1 hf; exact ⟨h0, h1, hf⟩
    | cons z rest ih =>
        intro init fInit h0 h1 hf
        simp only [List.foldl_cons]
        split_ifs
        · exact ih (clamp01Grid p z) _ (clamp01Grid_bounds p z).1 (clamp01Grid_bounds p z).2 rfl
        · exact ih init fInit h0 h1 hf
  exact hfold cands 0 (fI (SInterval.point 0)) le_rfl (BinaryGrid.scale_pos p).le rfl

/-- Attempt to cover `[0, 1]` with cells bounded above by finite `EBound` `eb`. -/
def tryUpperCover (p maxSteps : Nat) (fI : SInterval → SInterval) (eb : EBound) :
    Option (Rat × List (Int × Int)) :=
  match eb with
  | .finite u =>
      let hi := BinaryGrid.toRat p u
      (adaptiveCoverBetween 0 (BinaryGrid.scale p) (2 * maxSteps + 32)
        (fun I => checkUpperRat p (fI I) hi)).map fun cells => (hi, cells)
  | _ => none

private theorem tryUpperCover_sound {p maxSteps : Nat} {fI : SInterval → SInterval} {eb : EBound}
    {hi : Rat} {cells : List (Int × Int)}
    (h : tryUpperCover p maxSteps fI eb = some (hi, cells)) :
    Smooth.Optimize.isValidCoverFrom 0 (BinaryGrid.scale p) cells = true ∧
      cells.all (fun c => checkUpperRat p (fI (Smooth.Optimize.cellInterval c.1 c.2)) hi) = true := by
  unfold tryUpperCover at h
  cases eb with
  | negInf => simp at h
  | posInf => simp at h
  | finite u =>
      dsimp only at h
      cases hcov : adaptiveCoverBetween 0 (BinaryGrid.scale p) (2 * maxSteps + 32)
          (fun I => checkUpperRat p (fI I) (BinaryGrid.toRat p u)) with
      | none => simp [hcov] at h
      | some cs =>
          simp only [hcov, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨_, hvalid, hall⟩ := adaptiveCoverBetween_sound hcov
          exact ⟨hvalid, hall⟩

/-- Candidate witness grid coordinate selected by `argmax01` and endpoints in `[0, scale p]`. -/
def maxWitness (p maxSteps : Nat) (fI : SInterval → SInterval)
    (f1 : SInterval → Carrier [1]) : Int :=
  let argHull := Smooth.Optimize.argmax01 p maxSteps fI f1
  let extra := match argHull with
    | ⟨.finite a, .finite b⟩ => [(a + b) / 2, a, b]
    | _ => []
  pickBestWitness p fI (0 :: BinaryGrid.scale p :: extra)

/-- Extract candidate witness coordinates directly from `bnbMax01` surviving cells. -/
def witnessCandidatesFromSurvivors (p : Nat) (survivors : List Smooth.Optimize.MaxCell) : List Int :=
  let argHull := survivors.foldl (fun acc c => SInterval.union acc ⟨.finite c.lo, .finite c.hi⟩)
    SInterval.empty
  let hullPts := match argHull with
    | ⟨.finite a, .finite b⟩ => [(a + b) / 2, a, b]
    | _ => []
  let bestMid := match survivors with
    | [] => []
    | c0 :: rest =>
        let best := rest.foldl (fun b c => if b.val.lo.ble c.val.lo then c else b) c0
        [(best.lo + best.hi) / 2]
  BinaryGrid.scale p :: bestMid ++ hullPts

/-- Generate a `Max01Cert` with a single `bnbMax01` run (caching witness candidates from
    surviving cells) and a lazy `exists01` fallback only if `maxVal.hi` fails to cover. -/
def genMax01Cert (p maxSteps : Nat) (fI : SInterval → SInterval)
    (f1 : SInterval → Carrier [1]) : Option Max01Cert :=
  let (bestLo, survivors) := Smooth.Optimize.bnbMax01 false p maxSteps fI f1
  let valHull := survivors.foldl (fun acc c => SInterval.union acc c.val) SInterval.empty
  let maxVal := valHull.join ⟨bestLo, .posInf⟩
  let (w, fw) := pickBestWitnessWithVal p fI (witnessCandidatesFromSurvivors p survivors)
  match fw with
  | ⟨.finite l, .finite u⟩ =>
      if l ≤ u then
        let lo := BinaryGrid.toRat p l
        let upper := match tryUpperCover p maxSteps fI maxVal.hi with
          | some res => some res
          | none =>
              let supVal := Smooth.Optimize.exists01 p maxSteps fI
              tryUpperCover p maxSteps fI supVal.hi
        upper.map fun (hi, cells) => ⟨p, cells, w, lo, hi⟩
      else none
  | _ => none

private theorem genMax01Cert_p_and_check {p maxSteps : Nat} {fI : SInterval → SInterval}
    {f1 : SInterval → Carrier [1]} {cert : Max01Cert}
    (hgen : genMax01Cert p maxSteps fI f1 = some cert) :
    cert.p = p ∧ checkMax01Cert cert fI = true := by
  unfold genMax01Cert at hgen
  dsimp only at hgen
  set bnbRes := Smooth.Optimize.bnbMax01 false p maxSteps fI f1
  set maxVal := (bnbRes.2.foldl (fun acc c => SInterval.union acc c.val) SInterval.empty).join
    ⟨bnbRes.1, .posInf⟩
  set cands := witnessCandidatesFromSurvivors p bnbRes.2
  have hw_spec := pickBestWitnessWithVal_spec p fI cands
  set wRes := pickBestWitnessWithVal p fI cands
  cases hfw : wRes.2 with
  | mk vlo vhi =>
    rw [hfw] at hgen
    cases vlo with
    | negInf => simp at hgen
    | posInf => simp at hgen
    | finite l =>
      cases vhi with
      | negInf => simp at hgen
      | posInf => simp at hgen
      | finite u =>
        dsimp only at hgen
        split at hgen
        · rename_i hlu
          have hfw_pt : fI (SInterval.point wRes.1) = ⟨.finite l, .finite u⟩ := by
            rw [← hw_spec.2.2, hfw]
          have mk_ok : ∀ {hi : Rat} {cells : List (Int × Int)},
              Smooth.Optimize.isValidCoverFrom 0 (BinaryGrid.scale p) cells = true →
              cells.all (fun c => checkUpperRat p (fI (Smooth.Optimize.cellInterval c.1 c.2)) hi) = true →
              checkMax01Cert ⟨p, cells, wRes.1, BinaryGrid.toRat p l, hi⟩ fI = true := by
            intro hi cells hcov hall
            simp only [checkMax01Cert, Bool.and_eq_true, Int.ble'_eq_true]
            refine ⟨⟨⟨?_, hw_spec.1⟩, hw_spec.2.1⟩, ?_⟩
            · apply checkCoverFromPred_of_isValidCoverFrom_all hcov
              rw [List.all_eq_true] at hall ⊢
              intro c hc
              rw [checkUpperGrid_eq_checkUpperRat]
              exact hall c hc
            · rw [hfw_pt]
              exact checkLowerRat_self hlu
          cases h1 : tryUpperCover p maxSteps fI maxVal.hi with
          | some res =>
              rcases res with ⟨hi, cells⟩
              simp only [h1, Option.map_some, Option.some.injEq] at hgen
              subst hgen
              obtain ⟨hcov, hall⟩ := tryUpperCover_sound h1
              exact ⟨rfl, mk_ok hcov hall⟩
          | none =>
              simp only [h1] at hgen
              cases h2 : tryUpperCover p maxSteps fI (Smooth.Optimize.exists01 p maxSteps fI).hi with
              | none => simp [h2] at hgen
              | some res =>
                  rcases res with ⟨hi, cells⟩
                  simp only [h2, Option.map_some, Option.some.injEq] at hgen
                  subst hgen
                  obtain ⟨hcov, hall⟩ := tryUpperCover_sound h2
                  exact ⟨rfl, mk_ok hcov hall⟩
        · simp at hgen

theorem genMax01Cert_check {p maxSteps : Nat} {fI : SInterval → SInterval}
    {f1 : SInterval → Carrier [1]} {cert : Max01Cert}
    (hgen : genMax01Cert p maxSteps fI f1 = some cert) :
    checkMax01Cert cert fI = true :=
  (genMax01Cert_p_and_check hgen).2

theorem genMax01Cert_sound {p maxSteps : Nat} {f : ℝ → ℝ}
    {fI : SInterval → SInterval} {f1 : SInterval → Carrier [1]} {cert : Max01Cert}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hgen : genMax01Cert p maxSteps fI f1 = some cert) :
    sSup (f '' Set.Icc (0 : ℝ) 1) ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  obtain ⟨hp, hchk⟩ := genMax01Cert_p_and_check hgen
  have hfI' : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I → SInterval.mem cert.p (f x) (fI I) := by
    simpa [hp] using hfI
  exact checkMax01Cert_sound hfI' hchk

/-! ### 4. Root Certificate Generators (`Root01Cert`) -/

/-- Sign-preserving bisection loop carrying endpoint enclosures `fa, fb` and evaluating `dfI`
    lazily at most once per half. -/
def signCutBisectGo (fI dfI : SInterval → SInterval) :
    Nat → Int → Int → SInterval → SInterval → Int × Int
  | 0, a, b, _, _ => (a, b)
  | steps + 1, a, b, fa, fb =>
      if a + 1 < b then
        let m := (a + b) / 2
        let fm := fI (SInterval.point m)
        let leftSign :=
          (Smooth.Root.isStrictNeg fa && Smooth.Root.isStrictPos fm) ||
          (Smooth.Root.isStrictPos fa && Smooth.Root.isStrictNeg fm)
        if leftSign then
          let dfL := dfI ⟨.finite a, .finite m⟩
          if Smooth.Root.isStrictPos dfL || Smooth.Root.isStrictNeg dfL then
            signCutBisectGo fI dfI steps a m fa fm
          else (a, b)
        else
          let rightSign :=
            (Smooth.Root.isStrictNeg fm && Smooth.Root.isStrictPos fb) ||
            (Smooth.Root.isStrictPos fm && Smooth.Root.isStrictNeg fb)
          if rightSign then
            let dfR := dfI ⟨.finite m, .finite b⟩
            if Smooth.Root.isStrictPos dfR || Smooth.Root.isStrictNeg dfR then
              signCutBisectGo fI dfI steps m b fm fb
            else (a, b)
          else (a, b)
      else (a, b)

/-- Sign-preserving bisection fallback for `genCutRootCert` keeping strict endpoint signs. -/
def signCutBisect (_p : Nat) (fI dfI : SInterval → SInterval)
    (steps : Nat) (a b : Int) : Int × Int :=
  signCutBisectGo fI dfI steps a b (fI (SInterval.point a)) (fI (SInterval.point b))

/-- Generate a unique-root certificate (`cutRoot`) on `[lo, hi]` using `Smooth.Root.cutRootOn`,
    invoking `signCutBisect` lazily only if `cutRootOn` candidates do not pass. -/
def genCutRootCert (p steps : Nat) (fI dfI : SInterval → SInterval)
    (lo : Int := 0) (hi : Int := BinaryGrid.scale p) : Option Root01Cert :=
  if hi < lo then none
  else
    let J := Smooth.Root.cutRootOn p steps fI dfI lo hi
    let cands : List (Int × Int) :=
      match J with
      | ⟨.finite a, .finite b⟩ =>
          [(a, b),
           (Max.max lo (a - 1), Min.min hi (b + 1)),
           (Max.max lo (a - 2), Min.min hi (b + 2))]
      | _ => []
    match cands.find? (fun br => checkCutRootCert ⟨p, br, []⟩ fI dfI) with
    | some br => some ⟨p, br, []⟩
    | none =>
        let br := signCutBisect p fI dfI steps lo hi
        if checkCutRootCert ⟨p, br, []⟩ fI dfI then some ⟨p, br, []⟩ else none

private theorem genCutRootCert_p_and_check {p steps : Nat} {fI dfI : SInterval → SInterval}
    {lo hi : Int} {cert : Root01Cert}
    (hgen : genCutRootCert p steps fI dfI lo hi = some cert) :
    cert.p = p ∧ checkCutRootCert cert fI dfI = true := by
  unfold genCutRootCert at hgen
  dsimp only at hgen
  split at hgen
  · simp at hgen
  · cases hfind : List.find? (fun br => checkCutRootCert ⟨p, br, []⟩ fI dfI) _ with
    | some br =>
        rw [hfind] at hgen
        simp only [Option.some.injEq] at hgen
        subst hgen
        exact ⟨rfl, List.find?_some (p := fun br => checkCutRootCert ⟨p, br, []⟩ fI dfI) hfind⟩
    | none =>
        rw [hfind] at hgen
        dsimp only at hgen
        split at hgen
        · rename_i hchk
          simp only [Option.some.injEq] at hgen
          subst hgen
          exact ⟨rfl, hchk⟩
        · simp at hgen

theorem genCutRootCert_p {p steps : Nat} {fI dfI : SInterval → SInterval}
    {lo hi : Int} {cert : Root01Cert}
    (hgen : genCutRootCert p steps fI dfI lo hi = some cert) :
    cert.p = p :=
  (genCutRootCert_p_and_check hgen).1

theorem genCutRootCert_check {p steps : Nat} {fI dfI : SInterval → SInterval}
    {lo hi : Int} {cert : Root01Cert}
    (hgen : genCutRootCert p steps fI dfI lo hi = some cert) :
    checkCutRootCert cert fI dfI = true :=
  (genCutRootCert_p_and_check hgen).2

theorem genCutRootCert_sound {p steps : Nat} {f : ℝ → ℝ}
    {fI dfI : SInterval → SInterval} {lo hi : Int} {cert : Root01Cert}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (deriv f x) (dfI I))
    (hcont : ContinuousOn f
      (Set.Icc (BinaryGrid.value cert.p cert.bracket.1) (BinaryGrid.value cert.p cert.bracket.2)))
    (hdiff : DifferentiableOn ℝ f
      (Set.Ioo (BinaryGrid.value cert.p cert.bracket.1) (BinaryGrid.value cert.p cert.bracket.2)))
    (hgen : genCutRootCert p steps fI dfI lo hi = some cert) :
    ∃! r, r ∈ Set.Icc (BinaryGrid.value cert.p cert.bracket.1)
      (BinaryGrid.value cert.p cert.bracket.2) ∧ f r = 0 := by
  obtain ⟨hp, hchk⟩ := genCutRootCert_p_and_check hgen
  have hfI' : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I → SInterval.mem cert.p (f x) (fI I) := by
    simpa [hp] using hfI
  have hdfI' : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I →
      SInterval.mem cert.p (deriv f x) (dfI I) := by
    simpa [hp] using hdfI
  exact checkCutRootCert_sound hfI' hdfI' hcont hdiff hchk

/-- Helper attempting to build and check a leftmost-root prefix cover `[0, a]` with bracket `(a, b)`. -/
def tryFirstRootAt (p : Nat) (fI : SInterval → SInterval) (maxCoverSteps : Int)
    (a b : Int) : Option Root01Cert :=
  let pfxOpt :=
    if a == 0 then some []
    else adaptiveCoverBetween 0 a maxCoverSteps (fun I => checkRealPos (fI I))
  match pfxOpt with
  | some pfx =>
      let cert : Root01Cert := ⟨p, (a, b), pfx⟩
      if checkFirstRootCert cert fI then some cert else none
  | none => none

/-- Generate a leftmost-root certificate (`firstRoot`) on `[0, 1]` using `Smooth.Root.firstRoot`
    and adaptive positive-prefix cover synthesis. -/
def genFirstRootCert (p scanDepth refineSteps : Nat)
    (fI dfI : SInterval → SInterval) : Option Root01Cert :=
  let res := Smooth.Root.firstRoot p scanDepth refineSteps fI dfI
  if res.status != .found then none
  else
    match res.bracket with
    | ⟨.finite lo, .finite hi⟩ =>
        let maxSteps : Int := Int.ofNat (2 ^ (scanDepth + 2) + 128)
        match tryFirstRootAt p fI maxSteps lo hi with
        | some cert => some cert
        | none => tryFirstRootAt p fI maxSteps res.posEnd hi
    | _ => none

private theorem tryFirstRootAt_check {p : Nat} {fI : SInterval → SInterval}
    {maxCoverSteps a b : Int} {cert : Root01Cert}
    (h : tryFirstRootAt p fI maxCoverSteps a b = some cert) :
    cert.p = p ∧ checkFirstRootCert cert fI = true := by
  unfold tryFirstRootAt at h
  dsimp only at h
  cases hpfx : (if (a == 0) = true then some []
      else adaptiveCoverBetween 0 a maxCoverSteps (fun I => checkRealPos (fI I))) with
  | none =>
      rw [hpfx] at h
      simp at h
  | some pfx =>
      rw [hpfx] at h
      dsimp only at h
      split at h
      · rename_i hchk
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, hchk⟩
      · simp at h

private theorem genFirstRootCert_p_and_check {p scanDepth refineSteps : Nat}
    {fI dfI : SInterval → SInterval} {cert : Root01Cert}
    (hgen : genFirstRootCert p scanDepth refineSteps fI dfI = some cert) :
    cert.p = p ∧ checkFirstRootCert cert fI = true := by
  unfold genFirstRootCert at hgen
  dsimp only at hgen
  split at hgen
  · simp at hgen
  · cases hbr : (Smooth.Root.firstRoot p scanDepth refineSteps fI dfI).bracket with
    | mk vlo vhi =>
      rw [hbr] at hgen
      cases vlo with
      | negInf => simp at hgen
      | posInf => simp at hgen
      | finite lo =>
        cases vhi with
        | negInf => simp at hgen
        | posInf => simp at hgen
        | finite hi =>
          dsimp only at hgen
          cases h1 : tryFirstRootAt p fI (Int.ofNat (2 ^ (scanDepth + 2) + 128)) lo hi with
          | some c =>
              rw [h1] at hgen
              simp only [Option.some.injEq] at hgen
              subst hgen
              exact tryFirstRootAt_check h1
          | none =>
              rw [h1] at hgen
              exact tryFirstRootAt_check hgen

theorem genFirstRootCert_check {p scanDepth refineSteps : Nat}
    {fI dfI : SInterval → SInterval} {cert : Root01Cert}
    (hgen : genFirstRootCert p scanDepth refineSteps fI dfI = some cert) :
    checkFirstRootCert cert fI = true :=
  (genFirstRootCert_p_and_check hgen).2

theorem genFirstRootCert_sound {p scanDepth refineSteps : Nat} {f : ℝ → ℝ}
    {fI dfI : SInterval → SInterval} {cert : Root01Cert}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I → SInterval.mem p (f x) (fI I))
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hgen : genFirstRootCert p scanDepth refineSteps fI dfI = some cert) :
    let rStar := sInf { x ∈ Set.Icc (0 : ℝ) 1 | f x ≤ 0 }
    rStar ∈ Set.Icc (0 : ℝ) 1 ∧
      rStar ∈ Set.Icc (BinaryGrid.value cert.p cert.bracket.1)
        (BinaryGrid.value cert.p cert.bracket.2) ∧
      f rStar = 0 ∧
      ∀ x ∈ Set.Ico (0 : ℝ) rStar, 0 < f x := by
  obtain ⟨hp, hchk⟩ := genFirstRootCert_p_and_check hgen
  have hfI' : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I → SInterval.mem cert.p (f x) (fI I) := by
    simpa [hp] using hfI
  exact checkFirstRootCert_sound hfI' hcont hchk

/-! ### 5. Higher-Order Derivative Certificate Generator (`DerivBoundCert`) -/

/-- Generate an `n`-th derivative bound certificate at rational point `x0` via `Carrier.extractDeriv`. -/
def genNthDerivBoundCert (p n : Nat) (x0 : Rat)
    (fJet : SInterval → Carrier [n]) : Option DerivBoundCert :=
  let j := fJet (SInterval.ofRat p x0)
  if !j.smooth then none
  else
    match Carrier.extractDeriv p n j with
    | ⟨.finite a, .finite b⟩ =>
        if a ≤ b then
          some ⟨p, n, x0, BinaryGrid.toRat p a, BinaryGrid.toRat p b⟩
        else none
    | _ => none

theorem genNthDerivBoundCert_check_eq {p n : Nat} {x0 lo hi : Rat}
    {fJet : SInterval → Carrier [n]}
    (hgen : genNthDerivBoundCert p n x0 fJet = some ⟨p, n, x0, lo, hi⟩) :
    checkNthDerivBoundCert ⟨p, n, x0, lo, hi⟩ fJet = true := by
  unfold genNthDerivBoundCert at hgen
  dsimp only at hgen
  set j := fJet (SInterval.ofRat p x0)
  by_cases hsm : j.smooth = true
  · simp only [hsm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgen
    cases hex : Carrier.extractDeriv p n j with
    | mk vlo vhi =>
      rw [hex] at hgen
      cases vlo with
      | negInf => simp at hgen
      | posInf => simp at hgen
      | finite a =>
        cases vhi with
        | negInf => simp at hgen
        | posInf => simp at hgen
        | finite b =>
          dsimp only at hgen
          split at hgen
          · rename_i hab
            simp only [Option.some.injEq, DerivBoundCert.mk.injEq] at hgen
            rcases hgen with ⟨_, _, _, hlo, hhi⟩
            subst hlo
            subst hhi
            simp only [checkNthDerivBoundCert, Bool.and_eq_true]
            refine ⟨hsm, ?_⟩
            change checkRealBound p (Carrier.extractDeriv p n j)
              (BinaryGrid.toRat p a) (BinaryGrid.toRat p b) = true
            rw [hex]
            exact checkRealBound_self hab
          · simp at hgen
  · have hnsm : (!j.smooth) = true := by cases h : j.smooth <;> simp_all
    simp [hnsm] at hgen

private theorem genNthDerivBoundCert_eq {p n : Nat} {x0 : Rat}
    {fJet : SInterval → Carrier [n]} {cert : DerivBoundCert}
    (hgen : genNthDerivBoundCert p n x0 fJet = some cert) :
    cert.p = p ∧ cert.n = n ∧ cert.x0 = x0 := by
  unfold genNthDerivBoundCert at hgen
  dsimp only at hgen
  split at hgen
  · simp at hgen
  · cases hex : Carrier.extractDeriv p n (fJet (SInterval.ofRat p x0)) with
    | mk vlo vhi =>
      rw [hex] at hgen
      cases vlo with
      | negInf => simp at hgen
      | posInf => simp at hgen
      | finite a =>
        cases vhi with
        | negInf => simp at hgen
        | posInf => simp at hgen
        | finite b =>
          dsimp only at hgen
          split at hgen
          · simp only [Option.some.injEq] at hgen; subst hgen; exact ⟨rfl, rfl, rfl⟩
          · simp at hgen

theorem genNthDerivBoundCert_check {p n : Nat} {x0 : Rat}
    {fJet : SInterval → Carrier [n]} {cert : DerivBoundCert}
    (hgen : genNthDerivBoundCert p n x0 fJet = some cert) :
    ∃ hn : cert.n = n, checkNthDerivBoundCert cert (hn ▸ fJet) = true := by
  have heq := genNthDerivBoundCert_eq hgen
  rcases cert with ⟨cp, cn, cx0, clo, chi⟩
  dsimp only at heq
  rcases heq with ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, genNthDerivBoundCert_check_eq hgen⟩

theorem genNthDerivBoundCert_sound {p n : Nat} {x0 : Rat} {f : ℝ → ℝ}
    {fJet : SInterval → Carrier [n]} {cert : DerivBoundCert}
    (hfJet : ∀ (I : SInterval) (x : ℝ), SInterval.mem p x I →
      SoundAt p [n] (fJet I) (x, ()) (fun q => f q.1))
    (hgen : genNthDerivBoundCert p n x0 fJet = some cert) :
    iteratedDeriv n f (x0 : ℝ) ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  have heq := genNthDerivBoundCert_eq hgen
  obtain ⟨hn, hchk⟩ := genNthDerivBoundCert_check hgen
  rcases cert with ⟨cp, cn, cx0, clo, chi⟩
  dsimp only at heq hn
  rcases heq with ⟨rfl, rfl, rfl⟩
  exact checkNthDerivBoundCert_sound hfJet hchk

end Smooth.Cert
