module

public import Smooth.Dynamics.Flow
public import Smooth.Dynamics.LyapunovN
import Mathlib.Analysis.Calculus.Deriv.Prod

public section

/-!
# From Finite-Time Enclosures to Infinite-Time Convergence (`Smooth.Dynamics.Attract`)

A validated run proves that a trajectory reaches a region `K` in finite time. A Lyapunov
certificate proves that `K` is invariant and that `V` decays there. Together they prove:

- the solution exists for **all** `t ≥ 0`;
- after the entry time, it stays in the certified box;
- `V` decays exponentially forever.

`attract` is the main theorem.
-/

namespace Smooth.Dynamics.Attract

open Set Filter Topology Smooth.Multi Smooth.Dynamics.Flow Smooth.Dynamics.LyapunovN

variable {n : ℕ}

/-- The trapped region: inside the box, at or below the level. -/
@[expose] def Inv (V : MExpr n) (level : ℚ) (ρ : Fin n → ℚ) (x : Fin n → ℝ) : Prop :=
  InBox (fun _ => 0) ρ x ∧ V.denote x ≤ level

private theorem IsSolOn.mono {F : (Fin n → ℝ) → Fin n → ℝ} {y : ℝ → Fin n → ℝ} {a b a' b' : ℝ}
    (h : IsSolOn F y a b) (ha : a ≤ a') (hb : b' ≤ b) : IsSolOn F y a' b' := fun t ht =>
  (h t ⟨ha.trans ht.1, ht.2.trans hb⟩).mono (Icc_subset_Icc ha hb)

section Certificate

variable {V : MExpr n} {f : Fin n → MExpr n} {α level : ℚ} {ρ : Fin n → ℚ} {fuel : ℕ}

private theorem alpha_nonneg (h : lyapunovCheck V f α level ρ fuel = true) : (0 : ℝ) ≤ α := by
  simp only [lyapunovCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact_mod_cast h.1.1.1.1

private theorem V_nonneg (h : lyapunovCheck V f α level ρ fuel = true) {x : Fin n → ℝ}
    (hx : InBox (fun _ => 0) ρ x) : 0 ≤ V.denote x := by
  simp only [lyapunovCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have hq := quadOn_sound h.1.1.2 hx
  rwa [MExpr.denote_normalize] at hq

/-- The certificate applied to a solution in the `IsSolOn` form. -/
private theorem certified_on (h : lyapunovCheck V f α level ρ fuel = true) {y : ℝ → Fin n → ℝ} {T : ℝ}
    (hy : IsSolOn (field f) y 0 T) (h0 : Inv V level ρ (y 0)) :
    ∀ t ∈ Icc 0 T, InBox (fun _ => 0) ρ (y t) ∧
      V.denote (y t) ≤ V.denote (y 0) * Real.exp (-((α : ℝ) * t)) :=
  lyapunov_certified h (fun i => (continuous_apply i).comp_continuousOn hy.continuousOn)
    (fun _ ht i => hasDerivAt_pi.mp (hy.hasDerivAt ht) i) h0.1 h0.2

/-- The region is forward invariant. -/
private theorem inv_of_certified (h : lyapunovCheck V f α level ρ fuel = true) {y : ℝ → Fin n → ℝ}
    {T : ℝ} (hy : IsSolOn (field f) y 0 T) (h0 : Inv V level ρ (y 0)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Inv V level ρ (y t) := by
  obtain ⟨hbox, hdec⟩ := certified_on h hy h0 t ht
  refine ⟨hbox, hdec.trans ?_⟩
  have hexp : Real.exp (-((α : ℝ) * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg (alpha_nonneg h) ht.1
    linarith
  have hV := V_nonneg h h0.1
  nlinarith [h0.2]

private theorem maxAbs_nonneg (f : Fin n → MExpr n) (c r : Fin n → ℚ) : 0 ≤ maxAbs f c r := by
  unfold maxAbs
  induction List.finRange n with
  | nil => simp
  | cons i l ih => exact ih.trans (le_max_right _ _)

/-- A uniform step exists from every point of the region. -/
private theorem exists_uniform_step (h : lyapunovCheck V f α level ρ fuel = true) :
    ∃ τ : ℚ, 0 < τ ∧ ∀ x₀, Inv V level ρ x₀ →
      ∃ z : ℝ → Fin n → ℝ, z 0 = x₀ ∧ IsSolOn (field f) z 0 τ ∧ Inv V level ρ (z τ) := by
  set M := maxAbs f (fun _ => 0) (fun i => ρ i + 1) with hMdef
  have hM : 0 ≤ M := maxAbs_nonneg _ _ _
  have hpos : 0 < M + 1 := by linarith
  refine ⟨1 / (M + 1), by positivity, fun x₀ hx₀ => ?_⟩
  have hτ : 0 ≤ (1 / (M + 1) : ℚ) := by positivity
  have hτM : (1 / (M + 1) : ℚ) * M ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hpos]
    linarith
  have hbound : ∀ x, InBox (fun _ => 0) (fun i => ρ i + 1) x → ∀ i,
      |(f i).denote x| ≤ (M : ℝ) := by
    intro x hx i
    have h₁ := Ball.abs_le_absUB ((f i).range_sound hx)
    have h₂ : ((((f i).range (fun _ => 0) fun i => ρ i + 1).absUB : ℚ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_maxAbs f _ _ i
    exact h₁.trans h₂
  obtain ⟨z, hz0, hz, -⟩ := exists_local f (a := 1) (h := 1 / (M + 1)) zero_le_one hM hτ hτM
    hbound hx₀.1
  refine ⟨z, hz0, hz, inv_of_certified h hz (by rwa [hz0]) ⟨?_, le_rfl⟩⟩
  exact_mod_cast hτ

/-- From the region, solutions exist on every bounded interval. -/
private theorem exists_on (h : lyapunovCheck V f α level ρ fuel = true) {x₀ : Fin n → ℝ}
    (hx₀ : Inv V level ρ x₀) {T : ℝ} (_hT : 0 ≤ T) :
    ∃ y : ℝ → Fin n → ℝ, y 0 = x₀ ∧ IsSolOn (field f) y 0 T := by
  obtain ⟨τ, hτ, hstep⟩ := exists_uniform_step h
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have key : ∀ k : ℕ, ∀ x, Inv V level ρ x → ∃ y : ℝ → Fin n → ℝ, y 0 = x ∧
      IsSolOn (field f) y 0 (((k + 1 : ℕ) : ℝ) * τ) ∧
      Inv V level ρ (y (((k + 1 : ℕ) : ℝ) * τ)) := by
    intro k
    induction k with
    | zero =>
        intro x hx
        obtain ⟨z, hz0, hz, hzE⟩ := hstep x hx
        exact ⟨z, hz0, by simpa using hz, by simpa using hzE⟩
    | succ k ih =>
        intro x hx
        obtain ⟨z, hz0, hz, hzE⟩ := hstep x hx
        obtain ⟨y, hy0, hy, hyE⟩ := ih _ hzE
        set S : ℝ := ((k + 1 : ℕ) : ℝ) * τ with hS
        have hSpos : 0 < S := by positivity
        have eT : ((k + 1 + 1 : ℕ) : ℝ) * τ = (τ : ℝ) + S := by
          rw [hS]
          push_cast
          ring
        rw [eT]
        have hglue := IsSolOn.glue (a := 0) (m := (τ : ℝ)) (b := (τ : ℝ) + S) hτ'.le
          (by linarith) hz (hy.shift (τ : ℝ)) (by simp [hy0])
        refine ⟨_, by simp [hτ'.le, hz0], hglue, ?_⟩
        have hnot : ¬ (τ : ℝ) + S ≤ τ := by linarith
        simpa [hnot] using hyE
  obtain ⟨k, hk⟩ := exists_nat_ge (T / τ)
  obtain ⟨y, hy0, hy, -⟩ := key k x₀ hx₀
  refine ⟨y, hy0, IsSolOn.mono hy le_rfl ?_⟩
  rw [div_le_iff₀ hτ'] at hk
  push_cast
  nlinarith

end Certificate

/-- Solutions on every `[0, N]` assemble into one solution on `[0, ∞)`. -/
private theorem global_of_all {f : Fin n → MExpr n} {x₀ : Fin n → ℝ}
    (H : ∀ N : ℕ, ∃ y : ℝ → Fin n → ℝ, y 0 = x₀ ∧ IsSolOn (field f) y 0 N) :
    ∃ Y : ℝ → Fin n → ℝ, Y 0 = x₀ ∧ ∀ T, IsSolOn (field f) Y 0 T := by
  choose y hy0 hy using H
  let Y : ℝ → Fin n → ℝ := fun t => y (⌈t⌉₊ + 1) t
  have agree : ∀ N : ℕ, EqOn Y (y N) (Icc 0 (N : ℝ)) := by
    intro N t ht
    have htM : t ≤ ((⌈t⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil t]
    have hmin : t ∈ Icc 0 (min ((⌈t⌉₊ + 1 : ℕ) : ℝ) (N : ℝ)) := ⟨ht.1, le_min htM ht.2⟩
    exact IsSolOn.unique
      (IsSolOn.mono (hy (⌈t⌉₊ + 1)) le_rfl (min_le_left _ _))
      (IsSolOn.mono (hy N) le_rfl (min_le_right _ _))
      ((hy0 _).trans (hy0 _).symm) hmin
  refine ⟨Y, by simpa [Y] using hy0 1, fun T t ht => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge T
  have hsub : Icc 0 T ⊆ Icc 0 (N : ℝ) := Icc_subset_Icc_right hN
  have htN := hsub ht
  have hd := (hy N t htN).mono hsub
  rw [← agree N htN] at hd
  exact hd.congr (fun s hs => agree N (hsub hs)) (agree N htN)

/-- **Finite-time reach plus a Lyapunov certificate gives infinite-time behavior.** -/
theorem attract {V : MExpr n} {f : Fin n → MExpr n} {α level : ℚ} {ρ : Fin n → ℚ} {fuel : ℕ}
    (hcheck : lyapunovCheck V f α level ρ fuel = true) {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    {lo hi : Fin n → ℚ} {A : (Fin n → ℝ) → Prop}
    (hreach : Reach f T₀ lo hi A (Inv V level ρ)) {x₀ : Fin n → ℝ} (hx₀ : A x₀) :
    ∃ Y : ℝ → Fin n → ℝ, Y 0 = x₀ ∧ (∀ T, IsSolOn (field f) Y 0 T) ∧
      ∀ t, T₀ ≤ t → InBox (fun _ => 0) ρ (Y t) ∧
        V.denote (Y t) ≤ (level : ℝ) * Real.exp (-((α : ℝ) * (t - T₀))) := by
  obtain ⟨y₁, hy0, hy₁, -, hyE⟩ := hreach x₀ hx₀
  have hall : ∀ N : ℕ, ∃ y : ℝ → Fin n → ℝ, y 0 = x₀ ∧ IsSolOn (field f) y 0 N := by
    intro N
    obtain ⟨w, hw0, hw⟩ := exists_on hcheck hyE (T := N) (Nat.cast_nonneg N)
    have hglue := IsSolOn.glue (a := 0) (m := T₀) (b := T₀ + N) hT₀
      (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hy₁ (hw.shift T₀) (by simp [hw0])
    exact ⟨_, by simp [hT₀, hy0], IsSolOn.mono hglue le_rfl
      (by linarith)⟩
  obtain ⟨Y, hY0, hY⟩ := global_of_all hall
  refine ⟨Y, hY0, hY, fun t ht => ?_⟩
  have hentry : Y T₀ = y₁ T₀ :=
    IsSolOn.unique (hY T₀) hy₁ (hY0.trans hy0.symm) ⟨hT₀, le_rfl⟩
  have hInv : Inv V level ρ (Y T₀) := by rwa [hentry]
  let w : ℝ → Fin n → ℝ := fun u => Y (u - (-T₀))
  have hw : IsSolOn (field f) w 0 (t - T₀) :=
    IsSolOn.mono ((hY t).shift (-T₀)) (by linarith) (by linarith)
  have hw0 : w 0 = Y T₀ := by simp [w]
  have hwt : w (t - T₀) = Y t := by simp [w]
  have hS : t - T₀ ∈ Icc 0 (t - T₀) := ⟨by linarith, le_rfl⟩
  obtain ⟨hbox, hdec⟩ := certified_on hcheck hw (by rwa [hw0]) _ hS
  rw [hwt] at hbox
  rw [hwt, hw0] at hdec
  refine ⟨hbox, hdec.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hInv.2 (Real.exp_pos _).le

/-- Checks that an arbitrary box `(c, r)` lies inside the Lyapunov invariant region
    `∀ i, |x i| ≤ ρ i ∧ V(x) < level` (usable by both `Flow` and `Zonotope`). -/
@[expose] def entersBoxCheck (V : MExpr n) (level : ℚ) (ρ c r : Fin n → ℚ) (fuel : ℕ) : Bool :=
  inBounds (fun i => -ρ i) ρ c r && posBox (.sub (.const level) V) fuel c r

theorem inv_of_entersBoxCheck {V : MExpr n} {level : ℚ} {ρ c r : Fin n → ℚ} {fuel : ℕ}
    (h : entersBoxCheck V level ρ c r fuel = true) {x : Fin n → ℝ} (hx : InBox c r x) :
    Inv V level ρ x := by
  simp only [entersBoxCheck, Bool.and_eq_true] at h
  refine ⟨fun i => ?_, ?_⟩
  · have hw := within_of_inBounds h.1 hx i
    simp only [Rat.cast_neg] at hw
    simpa using abs_le.mpr hw
  · have hp := posBox_sound h.2 hx
    simp only [MExpr.denote] at hp
    linarith

/-- Checks that a `Flow.St` box lies in the region. -/
@[expose] def entersCheck (V : MExpr n) (level : ℚ) (ρ : Fin n → ℚ) (fuel : ℕ) (S : St) : Bool :=
  entersBoxCheck V level ρ (cOf S) (rOf S) fuel

theorem inv_of_entersCheck {V : MExpr n} {level : ℚ} {ρ : Fin n → ℚ} {fuel : ℕ} {S : St}
    (h : entersCheck V level ρ fuel S = true) {x : Fin n → ℝ} (hx : InSt S x) :
    Inv V level ρ x :=
  inv_of_entersBoxCheck h hx

/-- Weakens the target of a reachability statement. -/
theorem Reach.mono_right {f : Fin n → MExpr n} {T : ℝ} {lo hi : Fin n → ℚ}
    {A B C : (Fin n → ℝ) → Prop} (h : Reach f T lo hi A B) (hBC : ∀ x, B x → C x) :
    Reach f T lo hi A C := fun x₀ hx₀ => by
  obtain ⟨y, hy0, hy, hyB, hE⟩ := h x₀ hx₀
  exact ⟨y, hy0, hy, hyB, hBC _ hE⟩

end Smooth.Dynamics.Attract
