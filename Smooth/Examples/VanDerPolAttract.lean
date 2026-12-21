module

public import Smooth.Dynamics.Attract
meta import Smooth.Tactic.AxiomCheck

@[expose] public section

/-!
# An Infinite-Time Theorem from a Finite Computation (`Smooth.Examples.VanDerPolAttract`)

For the reversed Van der Pol oscillator `x' = -y`, `y' = x + (x² - 1) y`, starting at `(3/2, 0)`:

1. the kernel checks 128 Taylor steps, proving the trajectory enters a Lyapunov region by `t = 4`;
2. the Lyapunov certificate proves the region is invariant and that its energy decays;
3. `attract` combines them.

The result holds for all `t ≥ 0`: the solution exists, and it converges to the origin at an
explicit exponential rate. The start lies far outside the Lyapunov region, where `V = 27/8`
against a level of `1/4`.
-/

namespace Smooth.Examples.VanDerPolAttract

open Set Filter Topology Smooth.Multi Smooth.Dynamics.Flow Smooth.Dynamics.LyapunovN
open Smooth.Dynamics.Attract

/-- The reversed Van der Pol Lyapunov candidate. -/
def vdpV : MExpr 2 :=
  .add (.sub (.mul (.const (3 / 2)) (.mul (.var 0) (.var 0))) (.mul (.var 0) (.var 1)))
    (.mul (.var 1) (.var 1))

/-- The reversed Van der Pol vector field. -/
def vdpF : Fin 2 → MExpr 2 := ![
  .sub (.const 0) (.var 1),
  .add (.var 0) (.mul (.sub (.mul (.var 0) (.var 0)) (.const 1)) (.var 1))]

theorem vdp_check : lyapunovCheck vdpV vdpF (1 / 40) (1 / 4) ![14 / 25, 14 / 25] 8 = true := by
  decide +kernel

/-- The start state. -/
def start : St := [(3 / 2, 0), (0, 0)]

/-- Lower bounds for the transient. -/
def tubeLo : Fin 2 → ℚ := fun _ => -3

/-- Upper bounds for the transient. -/
def tubeHi : Fin 2 → ℚ := fun _ => 3

/-- A checkpoint from integer centers and radii, in units of `10⁻⁹`. -/
def ck (l : List (ℤ × ℤ)) : St := l.map fun x => ((x.1 : ℚ) / 10 ^ 9, (x.2 : ℚ) / 10 ^ 9)

/-- Checkpoint at `t = 0.5`. -/
def cp1 : St := ck [(1279022538, 98), (920845435, 425)]

/-- Checkpoint at `t = 1`. -/
def cp2 : St := ck [(655869918, 518), (1394878538, 1142)]

/-- Checkpoint at `t = 1.5`. -/
def cp3 : St := ck [(32496187, 1143), (1029676157, 1320)]

/-- Checkpoint at `t = 2`. -/
def cp4 : St := ck [(-361400688, 1765), (559466699, 1233)]

/-- Checkpoint at `t = 2.5`. -/
def cp5 : St := ck [(-542996023, 2390), (181538650, 1424)]

/-- Checkpoint at `t = 3`. -/
def cp6 : St := ck [(-557111070, 3221), (-109405423, 2162)]

/-- Checkpoint at `t = 3.5`. -/
def cp7 : St := ck [(-452443855, 4529), (-287612293, 3417)]

/-- Checkpoint at `t = 4`. -/
def cp8 : St := ck [(-291454930, 6508), (-336216808, 4925)]

theorem segment {S T : St}
    (h : segCheck vdpF (1 / 32) 6 40 24 15 tubeLo tubeHi S T = true) :
    Reach vdpF (1 / 2) tubeLo tubeHi (InSt S) (InSt T) := by
  have hr := reach_of_segCheck h
  have ht : (((15 + 1 : ℕ) : ℝ) * ((1 / 32 : ℚ) : ℝ)) = 1 / 2 := by norm_num
  rwa [ht] at hr

theorem seg1 : Reach vdpF (1 / 2) tubeLo tubeHi (InSt start) (InSt cp1) :=
  segment (by decide +kernel)

theorem seg2 : Reach vdpF (1 / 2) tubeLo tubeHi (InSt cp1) (InSt cp2) :=
  segment (by decide +kernel)

theorem seg3 : Reach vdpF (1 / 2) tubeLo tubeHi (InSt cp2) (InSt cp3) :=
  segment (by decide +kernel)

theorem seg4 : Reach vdpF (1 / 2) tubeLo tubeHi (InSt cp3) (InSt cp4) :=
  segment (by decide +kernel)

theorem seg5 : Reach vdpF (1 / 2) tubeLo tubeHi (InSt cp4) (InSt cp5) :=
  segment (by decide +kernel)

theorem seg6 : Reach vdpF (1 / 2) tubeLo tubeHi (InSt cp5) (InSt cp6) :=
  segment (by decide +kernel)

theorem seg7 : Reach vdpF (1 / 2) tubeLo tubeHi (InSt cp6) (InSt cp7) :=
  segment (by decide +kernel)

theorem seg8 : Reach vdpF (1 / 2) tubeLo tubeHi (InSt cp7) (InSt cp8) :=
  segment (by decide +kernel)

/-- The last checkpoint lies inside the Lyapunov region. -/
theorem enters : entersCheck vdpV (1 / 4) ![14 / 25, 14 / 25] 8 cp8 = true := by
  decide +kernel

theorem reach_region :
    Reach vdpF 4 tubeLo tubeHi (InSt start) (Inv vdpV (1 / 4) ![14 / 25, 14 / 25]) := by
  have p : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h₂ := Reach.trans p p seg1 seg2
  have h₃ := Reach.trans (by norm_num) p h₂ seg3
  have h₄ := Reach.trans (by norm_num) p h₃ seg4
  have h₅ := Reach.trans (by norm_num) p h₄ seg5
  have h₆ := Reach.trans (by norm_num) p h₅ seg6
  have h₇ := Reach.trans (by norm_num) p h₆ seg7
  have h₈ := Reach.trans (by norm_num) p h₇ seg8
  have ht : (1 / 2 + 1 / 2 + 1 / 2 + 1 / 2 + 1 / 2 + 1 / 2 + 1 / 2 + 1 / 2 : ℝ) = 4 := by norm_num
  rw [ht] at h₈
  exact Reach.mono_right h₈ fun x hx => inv_of_entersCheck enters hx

theorem start_mem : InSt start (![3 / 2, 0] : Fin 2 → ℝ) := by
  intro i
  fin_cases i <;> simp [cOf, rOf, start]

theorem field_vdp (x : Fin 2 → ℝ) :
    field vdpF x = ![-x 1, x 0 + (x 0 * x 0 - 1) * x 1] := by
  ext i
  fin_cases i <;> simp [field, vdpF, MExpr.denote]

/-- **The solution from `(3/2, 0)` exists for all time and converges to the origin.** From `t = 4`
it stays in `|x|, |y| ≤ 14/25`, and both coordinates are at most `exp (-(t - 4) / 80)`. -/
theorem reversedVanDerPol_converges :
    ∃ y : ℝ → Fin 2 → ℝ, y 0 = ![3 / 2, 0] ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt y
        ![-y t 1, y t 0 + (y t 0 * y t 0 - 1) * y t 1] (Ici 0) t) ∧
      (∀ t, 4 ≤ t → |y t 0| ≤ 14 / 25 ∧ |y t 1| ≤ 14 / 25 ∧
        |y t 0| ≤ Real.exp (-(t - 4) / 80) ∧ |y t 1| ≤ Real.exp (-(t - 4) / 80)) ∧
      Tendsto y atTop (𝓝 0) := by
  obtain ⟨y, hy0, hsol, hlate⟩ := attract vdp_check (T₀ := 4) (by norm_num) reach_region start_mem
  have hbounds : ∀ t, 4 ≤ t → |y t 0| ≤ 14 / 25 ∧ |y t 1| ≤ 14 / 25 ∧
      |y t 0| ≤ Real.exp (-(t - 4) / 80) ∧ |y t 1| ≤ Real.exp (-(t - 4) / 80) := by
    intro t ht
    obtain ⟨hbox, hV⟩ := hlate t ht
    have h₀ := hbox 0
    have h₁ := hbox 1
    simp at h₀ h₁
    have hVe : vdpV.denote (y t) =
        3 / 2 * (y t 0 * y t 0) - y t 0 * y t 1 + y t 1 * y t 1 := by
      simp [vdpV, MExpr.denote]
    rw [hVe] at hV
    set e := Real.exp (-(t - 4) / 80) with he
    have hepos : 0 < e := Real.exp_pos _
    have hsq : Real.exp (-(((1 / 40 : ℚ) : ℝ) * (t - 4))) = e ^ 2 := by
      rw [he, sq, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hsq] at hV
    push_cast at hV
    have hx : y t 0 ^ 2 ≤ e ^ 2 := by nlinarith [sq_nonneg (y t 1 - y t 0 / 2), sq_nonneg e]
    have hy : y t 1 ^ 2 ≤ e ^ 2 := by nlinarith [sq_nonneg (y t 0 - y t 1 / 3), sq_nonneg e]
    exact ⟨by simpa using h₀, by simpa using h₁, abs_le_of_sq_le_sq hx hepos.le,
      abs_le_of_sq_le_sq hy hepos.le⟩
  refine ⟨y, hy0, fun t ht => ?_, hbounds, ?_⟩
  · have hd := hsol (t + 1) t ⟨ht, by linarith⟩
    rw [field_vdp] at hd
    refine hd.mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one t)))
      fun x hx => ⟨hx.1, le_of_lt hx.2⟩
  · have hlin : Tendsto (fun t : ℝ => -(t - 4) / 80) atTop atBot := by
      have h := (tendsto_atTop_add_const_right atTop (-4 : ℝ) tendsto_id).const_mul_atTop_of_neg
        (show (-(1 / 80) : ℝ) < 0 by norm_num)
      refine h.congr fun t => ?_
      simp only [id]
      ring
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(t - 4) / 80)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with t ht
    obtain ⟨-, -, h₀, h₁⟩ := hbounds t ht
    fin_cases i
    · simpa using h₀
    · simpa using h₁

end Smooth.Examples.VanDerPolAttract

#assert_standard_axioms Smooth.Examples.VanDerPolAttract.reversedVanDerPol_converges
