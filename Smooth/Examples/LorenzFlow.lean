module

public import Smooth.Dynamics.Flow
meta import Smooth.Tactic.AxiomCheck

@[expose] public section

/-!
# Validated Lorenz Trajectory (`Smooth.Examples.LorenzFlow`)

The classical chaotic Lorenz system, `σ = 10`, `ρ = 28`, `β = 8/3`, from `(1, 1, 1)`. The kernel
checks 128 order-6 Taylor steps in eight checkpointed segments. This proves that the solution
exists on `[0, 1/2]`, stays in a stated box, and ends in a box of width `0.005` per coordinate.

This module is not imported by `Smooth`. Check it with `lake build Smooth.Examples.LorenzFlow`.
-/

namespace Smooth.Examples.LorenzFlow

open Set Smooth.Multi Smooth.Dynamics.Flow

/-- The Lorenz vector field. -/
def lorenz : Fin 3 → MExpr 3 := ![
  .mul (.const 10) (.sub (.var 1) (.var 0)),
  .sub (.mul (.var 0) (.sub (.const 28) (.var 2))) (.var 1),
  .sub (.mul (.var 0) (.var 1)) (.mul (.const (8 / 3)) (.var 2))]

theorem field_lorenz (x : Fin 3 → ℝ) :
    field lorenz x =
      ![10 * (x 1 - x 0), x 0 * (28 - x 2) - x 1, x 0 * x 1 - 8 / 3 * x 2] := by
  ext i
  fin_cases i <;> simp [field, lorenz, MExpr.denote]

/-- The start state. -/
def start : St := [(1, 0), (1, 0), (1, 0)]

/-- Lower bounds containing the whole trajectory. -/
def tubeLo : Fin 3 → ℚ := ![-25, -35, -1]

/-- Upper bounds containing the whole trajectory. -/
def tubeHi : Fin 3 → ℚ := ![25, 35, 55]

/-- A checkpoint from integer centers and radii, in units of `10⁻⁹`. -/
def ck (l : List (ℤ × ℤ)) : St := l.map fun x => ((x.1 : ℚ) / 10 ^ 9, (x.2 : ℚ) / 10 ^ 9)

/-- Checkpoint at `t = 1/16`. -/
def cp1 : St := ck [(1443485753, 10), (2827968868, 19), (976038277, 18)]

/-- Checkpoint at `t = 2/16`. -/
def cp2 : St := ck [(2817452708, 41), (5986813582, 105), (1353972824, 87)]

/-- Checkpoint at `t = 3/16`. -/
def cp3 : St := ck [(5697566027, 227), (12038861630, 687), (3319839192, 570)]

/-- Checkpoint at `t = 4/16`. -/
def cp4 : St := ck [(11042844270, 1590), (21775417200, 5507), (11016773514, 5272)]

/-- Checkpoint at `t = 5/16`. -/
def cp5 : St := ck [(17899895767, 15596), (26700652081, 62084), (31099922897, 66423)]

/-- Checkpoint at `t = 6/16`. -/
def cp6 : St := ck [(18317150872, 103229), (9535128393, 367858), (47691591684, 356043)]

/-- Checkpoint at `t = 7/16`. -/
def cp7 : St := ck [(9491570954, 385441), (-6393302937, 1037438), (40997839263, 879135)]

/-- Checkpoint at `t = 8/16`. -/
def cp8 : St := ck [(1198272744, 832353), (-8867198060, 1551193), (32454740277, 1370715)]

theorem segment {S T : St}
    (h : segCheck lorenz (1 / 256) 6 40 24 15 tubeLo tubeHi S T = true) :
    Reach lorenz (1 / 16) tubeLo tubeHi (InSt S) (InSt T) := by
  have hr := reach_of_segCheck h
  have ht : (((15 + 1 : ℕ) : ℝ) * ((1 / 256 : ℚ) : ℝ)) = 1 / 16 := by norm_num
  rwa [ht] at hr

theorem seg1 : Reach lorenz (1 / 16) tubeLo tubeHi (InSt start) (InSt cp1) :=
  segment (by decide +kernel)

theorem seg2 : Reach lorenz (1 / 16) tubeLo tubeHi (InSt cp1) (InSt cp2) :=
  segment (by decide +kernel)

theorem seg3 : Reach lorenz (1 / 16) tubeLo tubeHi (InSt cp2) (InSt cp3) :=
  segment (by decide +kernel)

theorem seg4 : Reach lorenz (1 / 16) tubeLo tubeHi (InSt cp3) (InSt cp4) :=
  segment (by decide +kernel)

theorem seg5 : Reach lorenz (1 / 16) tubeLo tubeHi (InSt cp4) (InSt cp5) :=
  segment (by decide +kernel)

theorem seg6 : Reach lorenz (1 / 16) tubeLo tubeHi (InSt cp5) (InSt cp6) :=
  segment (by decide +kernel)

theorem seg7 : Reach lorenz (1 / 16) tubeLo tubeHi (InSt cp6) (InSt cp7) :=
  segment (by decide +kernel)

theorem seg8 : Reach lorenz (1 / 16) tubeLo tubeHi (InSt cp7) (InSt cp8) :=
  segment (by decide +kernel)

theorem reach_half : Reach lorenz (1 / 2) tubeLo tubeHi (InSt start) (InSt cp8) := by
  have p : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have h₂ := Reach.trans p p seg1 seg2
  have h₃ := Reach.trans (by norm_num) p h₂ seg3
  have h₄ := Reach.trans (by norm_num) p h₃ seg4
  have h₅ := Reach.trans (by norm_num) p h₄ seg5
  have h₆ := Reach.trans (by norm_num) p h₅ seg6
  have h₇ := Reach.trans (by norm_num) p h₆ seg7
  have h₈ := Reach.trans (by norm_num) p h₇ seg8
  have ht : (1 / 16 + 1 / 16 + 1 / 16 + 1 / 16 + 1 / 16 + 1 / 16 + 1 / 16 + 1 / 16 : ℝ) = 1 / 2 := by
    norm_num
  rwa [ht] at h₈

/-- The endpoint box, with bounds in thousandths. -/
theorem cp8_bounds :
    inBounds ![1196 / 1000, -8870 / 1000, 32452 / 1000] ![1201 / 1000, -8865 / 1000, 32457 / 1000]
      (cOf (n := 3) cp8) (rOf cp8) = true := by
  decide +kernel

theorem start_mem : InSt start (![1, 1, 1] : Fin 3 → ℝ) := by
  intro i
  fin_cases i <;> simp [cOf, rOf, start]

/-- The Lorenz solution from `(1, 1, 1)` exists on `[0, 1/2]`, stays in a box, and has a certified
endpoint. -/
theorem lorenz_exists :
    ∃ y : ℝ → Fin 3 → ℝ, y 0 = ![1, 1, 1] ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivWithinAt y
        ![10 * (y t 1 - y t 0), y t 0 * (28 - y t 2) - y t 1, y t 0 * y t 1 - 8 / 3 * y t 2]
        (Icc 0 (1 / 2)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), |y t 0| ≤ 25 ∧ |y t 1| ≤ 35 ∧ -1 ≤ y t 2 ∧ y t 2 ≤ 55) ∧
      (1196 / 1000 ≤ y (1 / 2) 0 ∧ y (1 / 2) 0 ≤ 1201 / 1000) ∧
      (-8870 / 1000 ≤ y (1 / 2) 1 ∧ y (1 / 2) 1 ≤ -8865 / 1000) ∧
      (32452 / 1000 ≤ y (1 / 2) 2 ∧ y (1 / 2) 2 ≤ 32457 / 1000) := by
  obtain ⟨y, hy0, hy, hB, hE⟩ := reach_half _ start_mem
  have hW := within_of_inBounds cp8_bounds hE
  refine ⟨y, hy0, fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_⟩
  · simpa only [field_lorenz] using hy t ht
  · have h0 := hB t ht 0
    have h1 := hB t ht 1
    have h2 := hB t ht 2
    norm_num [tubeLo, tubeHi] at h0 h1 h2
    exact ⟨abs_le.mpr h0, abs_le.mpr h1, h2.1, h2.2⟩
  · simpa using hW 0
  · have := hW 1
    norm_num at this ⊢
    exact this
  · have := hW 2
    norm_num at this ⊢
    exact this

/-- Two Lorenz solutions on `[0, 1/2]` with the same start are equal. -/
theorem lorenz_unique {z₁ z₂ : ℝ → Fin 3 → ℝ}
    (h₁ : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivWithinAt z₁
      ![10 * (z₁ t 1 - z₁ t 0), z₁ t 0 * (28 - z₁ t 2) - z₁ t 1, z₁ t 0 * z₁ t 1 - 8 / 3 * z₁ t 2]
      (Icc 0 (1 / 2)) t)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivWithinAt z₂
      ![10 * (z₂ t 1 - z₂ t 0), z₂ t 0 * (28 - z₂ t 2) - z₂ t 1, z₂ t 0 * z₂ t 1 - 8 / 3 * z₂ t 2]
      (Icc 0 (1 / 2)) t)
    (h0 : z₁ 0 = z₂ 0) : EqOn z₁ z₂ (Icc 0 (1 / 2)) := by
  refine IsSolOn.unique (f := lorenz) (fun t ht => ?_) (fun t ht => ?_) h0
  · simpa only [field_lorenz] using h₁ t ht
  · simpa only [field_lorenz] using h₂ t ht

end Smooth.Examples.LorenzFlow

#assert_standard_axioms
  Smooth.Examples.LorenzFlow.lorenz_exists
  Smooth.Examples.LorenzFlow.lorenz_unique
