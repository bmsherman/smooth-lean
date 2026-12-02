module

public import Smooth.Core.JetElementary

@[expose] public section

/-!
# Binary-Grid Partition Utilities (`Smooth.Primitives.Grid`)

Executable binary-grid partition cells, partition validation (`isValidPartition`),
uniform partition generation (`uniformPartition`), midpoint bisection (`bisectAt`),
and adaptive subdivision loops (`adaptiveLoop`).
-/

namespace Smooth.Integral

open Smooth
open FloatLib.Numerics.Interval

/-! ### Grid Partitions -/

/-- Check that `cells` is an adjacent, non-decreasing partition of `[lo, hi]` on grid `p`. -/
def isValidPartition (lo hi : Int) : List (Int × Int) → Bool
  | [] => decide (lo = hi)
  | (a, b) :: rest => decide (a = lo ∧ a ≤ b) && isValidPartition b hi rest

/-- Build a uniform partition of `[lo, hi]` into `2 ^ depth` subintervals on grid `p`. -/
def uniformPartition (depth : Nat) (lo hi : Int) : List (Int × Int) :=
  match depth with
  | 0 => [(lo, hi)]
  | d + 1 =>
      let m := (lo + hi) / 2
      uniformPartition d lo m ++ uniformPartition d m hi

theorem isValidPartition_append {a b c : Int} {xs ys : List (Int × Int)}
    (hx : isValidPartition a b xs = true) (hy : isValidPartition b c ys = true) :
    isValidPartition a c (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
      simp only [isValidPartition, decide_eq_true_eq] at hx
      simpa [hx] using hy
  | cons cell rest ih =>
      rcases cell with ⟨u, v⟩
      simp only [List.cons_append, isValidPartition, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
      exact ⟨hx.1, ih hx.2⟩

theorem isValidPartition_uniformPartition (depth : Nat) {lo hi : Int} (h : lo ≤ hi) :
    isValidPartition lo hi (uniformPartition depth lo hi) = true := by
  induction depth generalizing lo hi with
  | zero =>
      simp [uniformPartition, isValidPartition, h]
  | succ d ih =>
      simp only [uniformPartition]
      have h1 : lo ≤ (lo + hi) / 2 := by omega
      have h2 : (lo + hi) / 2 ≤ hi := by omega
      exact isValidPartition_append (ih h1) (ih h2)

theorem uniformPartition_ne_nil (depth : Nat) (lo hi : Int) :
    uniformPartition depth lo hi ≠ [] := by
  induction depth generalizing lo hi with
  | zero => simp [uniformPartition]
  | succ d ih =>
      simp only [uniformPartition]
      exact List.append_ne_nil_of_left_ne_nil (ih _ _) _

theorem le_hi_of_isValidPartition {b hi : Int} {rest : List (Int × Int)}
    (h : isValidPartition b hi rest = true) : b ≤ hi := by
  induction rest generalizing b with
  | nil =>
      simp only [isValidPartition, decide_eq_true_eq] at h
      omega
  | cons c xs ih =>
      simp only [isValidPartition, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1 ▸ h.1.2.trans (ih h.2)

theorem mem_isValidPartition_bounds {lo hi : Int} {cells : List (Int × Int)}
    (hpart : isValidPartition lo hi cells = true) :
    ∀ c ∈ cells, lo ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ hi := by
  induction cells generalizing lo with
  | nil => intro c hc; simp at hc
  | cons cell rest ih =>
      rcases cell with ⟨a, b⟩
      simp only [isValidPartition, Bool.and_eq_true, decide_eq_true_eq] at hpart
      rcases hpart with ⟨⟨rfl, hab⟩, hrest⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact ⟨le_rfl, hab, le_hi_of_isValidPartition hrest⟩
      · obtain ⟨h1, h2, h3⟩ := ih hrest c hmem
        exact ⟨hab.trans h1, h2, h3⟩

end Smooth.Integral
