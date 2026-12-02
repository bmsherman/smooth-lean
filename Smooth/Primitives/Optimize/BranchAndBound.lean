module

public import Smooth.Primitives.Optimize.Quantify
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# Global Optimization on `[0, 1]` (`Smooth.Primitives.Optimize.BranchAndBound`)

Verified branch-and-bound `max01`, `min01`, `argmax01`, and `argmin01` on `[0, 1]`,
with derivative monotonicity pruning and unique-maximizer certification.
-/

namespace Smooth.Optimize

open Smooth
open FloatLib.Numerics.Interval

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

theorem sSup_eq_of_isMaxOn {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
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

theorem sInf_eq_neg_sSup_neg {f : ℝ → ℝ}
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


end Smooth.Optimize
