module

public import Smooth.Lang.EvalProb

@[expose] public section

/-!
# Main Evaluator Soundness and Reflection API (`Smooth.Lang.EvalSound`)

`eval_sound`, `eval_sound_pure`, closed-term regularity helpers, and top-level reflection lemmas.
-/

namespace Smooth.Lang

open Smooth
open FloatLib.Numerics.Interval
open MeasureTheory
open scoped ContDiff

/-! ### 8. Main Soundness Theorems (`eval_sound`, `eval_sound_pure`) -/

/-- Fundamental soundness theorem, restricted to the domain carried by the regularity proof. -/
theorem eval_sound_on (cfg : EvalConfig) (s : Shape) {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (x₀ : DomPoint s)
    (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (henv : EnvSound cfg cfg.prec s x₀ env envDen)
    {dom : Option (Set ℝ)} (hreg : TermRegularOn cfg s x₀ dom t env envDen) :
    ValSoundOn cfg cfg.prec dom s τ x₀ (eval cfg s t env) (fun y => t.denote (envDen y)) := by
  induction t generalizing s dom with
  | var m =>
      refine ValSoundOn.of_valSound ?_
      exact henv m
  | @lam Γ α β body ih =>
      have hbody : ∀ (ext : Shape) (y₀ : DomPoint (ext ++ s)) (varg : Val cfg (ext ++ s) α)
          (argDen : DomPoint (ext ++ s) → α.denote),
          DomPoint.dropPrefix ext s y₀ = x₀ → ValSound cfg cfg.prec (ext ++ s) α y₀ varg argDen →
          DomGuard dom α (argDen y₀) →
          ValSound cfg cfg.prec (ext ++ s) β y₀
            (eval cfg (ext ++ s) body (.cons varg (env.liftPrefix ext s)))
            (fun y => body.denote (.cons (argDen y) (envDen (DomPoint.dropPrefix ext s y)))) :=
        fun ext y₀ varg argDen hdrop harg hguard =>
          ih (ext ++ s) y₀ (.cons varg (env.liftPrefix ext s))
            (fun y => .cons (argDen y) (envDen (DomPoint.dropPrefix ext s y)))
            (EnvSound.cons harg (envSound_liftPrefix ext s hdrop henv))
            (hreg ext y₀ varg argDen hdrop harg hguard)
      cases dom with
      | none =>
          intro ext y₀ varg argDen hdrop harg
          exact hbody ext y₀ varg argDen hdrop harg trivial
      | some A =>
          cases α with
          | real =>
              intro ext y₀ varg argDen hdrop harg hA
              exact hbody ext y₀ varg argDen hdrop harg hA
          | _ =>
              intro ext y₀ varg argDen hdrop harg
              exact hbody ext y₀ varg argDen hdrop harg trivial
  | app f a ihf iha =>
      refine ValSoundOn.of_valSound ?_
      have hf := (ihf s x₀ env envDen henv hreg.1).toValSound
      have ha := (iha s x₀ env envDen henv hreg.2).toValSound
      exact hf [] x₀ (eval cfg s a env) (fun y => a.denote (envDen y)) rfl ha
  | letE e body ihe ihb =>
      refine ValSoundOn.of_valSound ?_
      have he := (ihe s x₀ env envDen henv hreg.1).toValSound
      exact ihb s x₀ (.cons (eval cfg s e env) env)
        (fun y => .cons (e.denote (envDen y)) (envDen y))
        (EnvSound.cons he henv) hreg.2
  | unitLit =>
      refine ValSoundOn.of_valSound ?_
      trivial
  | pair a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      exact ⟨(iha s x₀ env envDen henv hreg.1).toValSound, (ihb s x₀ env envDen henv hreg.2).toValSound⟩
  | fst p ih =>
      refine ValSoundOn.of_valSound ?_
      exact ((ih s x₀ env envDen henv hreg).toValSound).1
  | snd p ih =>
      refine ValSoundOn.of_valSound ?_
      exact ((ih s x₀ env envDen henv hreg).toValSound).2
  | ratLit q =>
      refine ValSoundOn.of_valSound ?_
      refine valSound_of_real (Carrier.soundAt_ofRat cfg.prec s q x₀) ?_
      cases s with
      | nil => trivial
      | cons _ _ => intro _; exact localContDiff_const _
  | pi =>
      refine ValSoundOn.of_valSound ?_
      refine valSound_of_real
        (Carrier.soundAt_pi cfg.prec (SInterval.defaultTerms cfg.prec) s x₀) ?_
      cases s with
      | nil => trivial
      | cons _ _ => intro _; exact localContDiff_const _
  | intLit n =>
      refine ValSoundOn.of_valSound ?_
      exact Filter.EventuallyEq.rfl
  | intToReal e ih =>
      refine ValSoundOn.of_valSound ?_
      have he := (ih s x₀ env envDen henv hreg).toValSound
      have heCast : (fun _ : DomPoint s => ((eval cfg s e env : Int) : ℝ)) =ᶠ[nhds x₀]
          (fun y => (Term.intToReal e).denote (envDen y)) :=
        he.mono fun y hy => by
          dsimp only [Term.denote]
          exact congrArg (Int.cast : Int → ℝ) hy.symm
      refine valSound_congr (τ := .real) heCast ?_
      exact valSound_ofSInterval
        (by simpa using SInterval.mem_ofInt cfg.prec (eval cfg s e env)) x₀
  | intAdd a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      have ha := (iha s x₀ env envDen henv hreg.1).toValSound
      have hb := (ihb s x₀ env envDen henv hreg.2).toValSound
      filter_upwards [ha, hb] with y hya hyb
      simp [Term.denote, eval, hya, hyb]
  | intSub a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      have ha := (iha s x₀ env envDen henv hreg.1).toValSound
      have hb := (ihb s x₀ env envDen henv hreg.2).toValSound
      filter_upwards [ha, hb] with y hya hyb
      simp [Term.denote, eval, hya, hyb]
  | intMul a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      have ha := (iha s x₀ env envDen henv hreg.1).toValSound
      have hb := (ihb s x₀ env envDen henv hreg.2).toValSound
      filter_upwards [ha, hb] with y hya hyb
      simp [Term.denote, eval, hya, hyb]
  | intLe a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      have ha := (iha s x₀ env envDen henv hreg.1).toValSound
      have hb := (ihb s x₀ env envDen henv hreg.2).toValSound
      filter_upwards [ha, hb] with y hya hyb
      simp [Term.denote, eval, hya, hyb]
  | intEq a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      have ha := (iha s x₀ env envDen henv hreg.1).toValSound
      have hb := (ihb s x₀ env envDen henv hreg.2).toValSound
      filter_upwards [ha, hb] with y hya hyb
      simp [Term.denote, eval, hya, hyb]
  | boolLit b =>
      refine ValSoundOn.of_valSound ?_
      exact Filter.EventuallyEq.rfl
  | ifBool c t e ihc iht ihe =>
      refine ValSoundOn.of_valSound ?_
      have hc := (ihc s x₀ env envDen henv hreg.1).toValSound
      rcases hreg with ⟨_, hbr⟩
      dsimp only [eval]
      by_cases hcond : eval cfg s c env = true
      · simp only [hcond, ↓reduceIte] at hbr ⊢
        have ht := iht s x₀ env envDen henv hbr
        have heq : (fun y => t.denote (envDen y)) =ᶠ[nhds x₀]
            (fun y => if c.denote (envDen y) then t.denote (envDen y) else e.denote (envDen y)) := by
          filter_upwards [hc] with y hy
          simp [hy, hcond]
        exact valSound_congr heq ht
      · have hcond' : eval cfg s c env = false := Bool.eq_false_iff.mpr hcond
        simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hbr ⊢
        have he := ihe s x₀ env envDen henv hbr
        have heq : (fun y => e.denote (envDen y)) =ᶠ[nhds x₀]
            (fun y => if c.denote (envDen y) then t.denote (envDen y) else e.denote (envDen y)) := by
          filter_upwards [hc] with y hy
          simp [hy, hcond']
        exact valSound_congr heq he
  | natRec n z step ihz ihs =>
      refine ValSoundOn.of_valSound ?_
      have hz := (ihz s x₀ env envDen henv hreg.1).toValSound
      have hstep := (ihs s x₀ env envDen henv hreg.2).toValSound
      clear hreg
      dsimp only [eval, Term.denote]
      induction n with
      | zero => exact hz
      | succ k ihk =>
          exact (hstep [] x₀ (k : Int) (fun _ => (k : Int)) rfl Filter.EventuallyEq.rfl)
            [] x₀ _ _ rfl ihk
  | unaryOp op e ih =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_evalUnaryOp ((ih s x₀ env envDen henv hreg).toValSound)
  | binaryOp op a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_evalBinaryOp
        ((iha s x₀ env envDen henv hreg.1).toValSound) ((ihb s x₀ env envDen henv hreg.2).toValSound)
  | powNat n e ih =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_evalPowNat ((ih s x₀ env envDen henv hreg).toValSound)
  | sboolLit b =>
      refine ValSoundOn.of_valSound ?_
      cases b
      · refine valSound_neg_sbool (valSound_of_sbool (Carrier.soundAt_one cfg.prec s x₀) ?_)
        cases s with
        | nil => trivial
        | cons _ _ => intro _; exact localContDiff_const _
      · refine valSound_of_sbool (Carrier.soundAt_one cfg.prec s x₀) ?_
        cases s with
        | nil => trivial
        | cons _ _ => intro _; exact localContDiff_const _
  | ltReal a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_real_sub_sbool
        ((ihb s x₀ env envDen henv hreg.2).toValSound) ((iha s x₀ env envDen henv hreg.1).toValSound)
  | gtReal a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_real_sub_sbool
        ((iha s x₀ env envDen henv hreg.1).toValSound) ((ihb s x₀ env envDen henv hreg.2).toValSound)
  | sNot x ih =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_neg_sbool ((ih s x₀ env envDen henv hreg).toValSound)
  | sAnd a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_min_sbool
        ((iha s x₀ env envDen henv hreg.1).toValSound) ((ihb s x₀ env envDen henv hreg.2).toValSound)
  | sOr a b iha ihb =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_max_sbool
        ((iha s x₀ env envDen henv hreg.1).toValSound) ((ihb s x₀ env envDen henv hreg.2).toValSound)
  | deriv f x ihf ihx =>
      refine ValSoundOn.of_valSound ?_
      have hdv := valSound_evalDeriv (cfg := cfg) 1
        ((ihf s x₀ env envDen henv hreg.1).toValSound) ((ihx s x₀ env envDen henv hreg.2).toValSound)
      refine valSound_congr (τ := .real) (Filter.Eventually.of_forall fun y => ?_) hdv
      simp only [Term.denote, iteratedDeriv_one]
  | nthDeriv n f x ihf ihx =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_evalDeriv (cfg := cfg) n
        ((ihf s x₀ env envDen henv hreg.1).toValSound) ((ihx s x₀ env envDen henv hreg.2).toValSound)
  | integral01 f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont, hsmooth_cond⟩
      exact valSound_evalIntegral01 (ih s x₀ env envDen henv hreg_f) hcont hsmooth_cond
  | max01 f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont⟩
      have hf := (ih s x₀ env envDen henv hreg_f).toValSound
      exact valSound_nonsmooth_real
        (Smooth.Optimize.mem_max01 (mem_valInterval_eval0 hf) (soundAt_collapseTail_eval1 hf) hcont)
  | min01 f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont⟩
      have hf := (ih s x₀ env envDen henv hreg_f).toValSound
      exact valSound_nonsmooth_real
        (Smooth.Optimize.mem_min01 (mem_valInterval_eval0 hf) (soundAt_collapseTail_eval1 hf) hcont)
  | argmax01 f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont⟩
      have hf := (ih s x₀ env envDen henv hreg_f).toValSound
      exact valSound_nonsmooth_real
        (Smooth.Optimize.mem_sInf_argmax01 (mem_valInterval_eval0 hf) (soundAt_collapseTail_eval1 hf) hcont)
  | argmin01 f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont⟩
      have hf := (ih s x₀ env envDen henv hreg_f).toValSound
      exact valSound_nonsmooth_real
        (Smooth.Optimize.mem_sInf_argmin01 (mem_valInterval_eval0 hf) (soundAt_collapseTail_eval1 hf) hcont)
  | forall01 p ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_p, hcont⟩
      have hp := (ih s x₀ env envDen henv hreg_p).toValSound
      exact valSound_nonsmooth_sbool
        (Smooth.Optimize.mem_forall01 (mem_valInterval_eval0_sbool hp) hcont)
  | exists01 p ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_p, hcont⟩
      have hp := (ih s x₀ env envDen henv hreg_p).toValSound
      exact valSound_nonsmooth_sbool
        (Smooth.Optimize.mem_exists01 (mem_valInterval_eval0_sbool hp) hcont)
  | cutRoot f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont, hdiff, hmono, hroot⟩
      have hf := (ih s x₀ env envDen henv hreg_f).toValSound
      have hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I →
          SInterval.mem cfg.prec ((f.denote (envDen x₀)) x)
            (Carrier.valInterval s ((eval cfg s f env) [] (Carrier.ofSInterval s I))) :=
        mem_valInterval_eval0 hf
      have hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I →
          SInterval.mem cfg.prec (_root_.deriv (f.denote (envDen x₀)) x)
            (Carrier.extractDeriv cfg.prec 1
              (Carrier.collapseTail 1 s ((eval cfg s f env) [1] (Carrier.varBox cfg.prec 1 I)))) := by
        intro I x hx
        have hex := Carrier.soundAt_extractDeriv (soundAt_collapseTail_eval1 hf I x hx)
        simpa [SoundAt, DomPoint.dropPrefix, iteratedDeriv_one] using hex
      apply valSound_nonsmooth_real
      dsimp only [eval, Term.denote]
      set fDen := f.denote (envDen x₀)
      set fI := fun I => Carrier.valInterval s ((eval cfg s f env) [] (Carrier.ofSInterval s I))
      set dfI := fun I =>
        Carrier.extractDeriv cfg.prec 1
          (Carrier.collapseTail 1 s ((eval cfg s f env) [1] (Carrier.varBox cfg.prec 1 I)))
      set S : Set ℝ := { x ∈ Set.Icc (0 : ℝ) 1 | fDen x ≤ 0 }
      set rStar : ℝ := sInf S
      change SInterval.mem cfg.prec rStar
        (if Smooth.Root.isNonposInterval (fI (SInterval.point 0)) then SInterval.zero
         else Smooth.Root.cutRoot cfg.prec cfg.rootSteps fI dfI)
      have hf0_mem : SInterval.mem cfg.prec (fDen 0) (fI (SInterval.point 0)) := by
        have h0 := BinaryGrid.value_zero cfg.prec
        rw [← h0]
        exact hfI (SInterval.point 0) (BinaryGrid.value cfg.prec 0)
          ((SInterval.mem_point_iff cfg.prec (BinaryGrid.value cfg.prec 0) 0).2 rfl)
      by_cases hnp0 : Smooth.Root.isNonposInterval (fI (SInterval.point 0)) = true
      · simp only [hnp0, ↓reduceIte]
        have hf0 : fDen 0 ≤ 0 := Smooth.Root.nonpos_of_isNonposInterval hnp0 hf0_mem
        have hr0 : rStar = 0 :=
          le_antisymm (csInf_le ⟨0, fun _ hx => hx.1.1⟩ ⟨⟨le_rfl, zero_le_one⟩, hf0⟩)
            (le_csInf ⟨0, ⟨le_rfl, zero_le_one⟩, hf0⟩ fun _ hx => hx.1.1)
        rw [hr0]
        simp [SInterval.mem_zero_iff]
      · simp only [hnp0, Bool.false_eq_true, ↓reduceIte]
        by_cases hf0_pos : 0 < fDen 0
        · have hS_closed : IsClosed S := by
            have hEq : S = Set.Icc 0 1 ∩ fDen ⁻¹' Set.Iic 0 := by ext x; simp [S]
            rw [hEq]
            exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          have hr_mem_S : rStar ∈ S := hS_closed.csInf_mem hroot ⟨0, fun _ hx => hx.1.1⟩
          have hr_icc : rStar ∈ Set.Icc (0 : ℝ) 1 := hr_mem_S.1
          have hr_le : fDen rStar ≤ 0 := hr_mem_S.2
          have hr_lt : ∀ x ∈ Set.Ico (0 : ℝ) rStar, 0 < fDen x := by
            intro x hx
            by_contra hnot
            have hle : rStar ≤ x := csInf_le ⟨0, fun _ hx => hx.1.1⟩
              ⟨⟨hx.1, hx.2.le.trans hr_icc.2⟩, not_lt.mp hnot⟩
            linarith [hx.2]
          have hr_pos : 0 < rStar := by
            by_contra hnot
            have hr0 : rStar = 0 := le_antisymm (not_lt.mp hnot) hr_icc.1
            rw [hr0] at hr_le
            linarith
          have hr_ge : 0 ≤ fDen rStar := by
            have hsub : nhdsWithin rStar (Set.Iio rStar) ≤ nhdsWithin rStar (Set.Icc (0 : ℝ) 1) := by
              rw [nhdsWithin_le_iff]
              exact Filter.mem_of_superset (Ioo_mem_nhdsLT hr_pos)
                (fun x hx => ⟨hx.1.le, hx.2.le.trans hr_icc.2⟩)
            have htend : Filter.Tendsto fDen (nhdsWithin rStar (Set.Iio rStar)) (nhds (fDen rStar)) :=
              (hcont rStar hr_icc).tendsto.mono_left hsub
            have hev : ∀ᶠ x in nhdsWithin rStar (Set.Iio rStar), 0 ≤ fDen x := by
              filter_upwards [Ioo_mem_nhdsLT hr_pos] with x hx
              exact (hr_lt x ⟨hx.1.le, hx.2⟩).le
            exact ge_of_tendsto htend hev
          exact Smooth.Root.mem_cutRoot_of_monotone hr_icc (le_antisymm hr_le hr_ge)
            hcont hdiff hfI hdfI hmono
        · have hf0_le : fDen 0 ≤ 0 := not_lt.mp hf0_pos
          have hr0 : rStar = 0 :=
            le_antisymm (csInf_le ⟨0, fun _ hx => hx.1.1⟩ ⟨⟨le_rfl, zero_le_one⟩, hf0_le⟩)
              (le_csInf ⟨0, ⟨le_rfl, zero_le_one⟩, hf0_le⟩ fun _ hx => hx.1.1)
          rw [hr0]
          by_cases hf0_eq : fDen 0 = 0
          · exact Smooth.Root.mem_cutRoot_of_monotone ⟨le_rfl, zero_le_one⟩ hf0_eq
              hcont hdiff hfI hdfI hmono
          · have hf0_lt : fDen 0 < 0 := lt_of_le_of_ne hf0_le hf0_eq
            have hneg_false : Smooth.Root.isStrictNeg (fI (SInterval.point 0)) = false := by
              by_contra hneg
              have hneg' : Smooth.Root.isStrictNeg (fI (SInterval.point 0)) = true := by
                cases h : Smooth.Root.isStrictNeg (fI (SInterval.point 0)) <;> simp_all
              simp only [Smooth.Root.isStrictNeg, SInterval.isNeg, Bool.and_eq_true] at hneg'
              have hnp' : Smooth.Root.isNonposInterval (fI (SInterval.point 0)) = true := by
                simp only [Smooth.Root.isNonposInterval, Bool.and_eq_true, hneg'.1, true_and]
                cases hhi' : (fI (SInterval.point 0)).hi with
                | negInf => simp [EBound.isNonpos]
                | posInf =>
                    have h2 := hneg'.2
                    rw [hhi'] at h2
                    simp [EBound.isNeg] at h2
                | finite b =>
                    have h2 := hneg'.2
                    rw [hhi'] at h2
                    have hb : b < 0 := by simpa [EBound.isNeg, Int.blt'_eq_true] using h2
                    simp [EBound.isNonpos, Int.ble'_eq_true, hb.le]
              exact hnp0 hnp'
            have hpos_false : Smooth.Root.isStrictPos (fI (SInterval.point 0)) = false := by
              by_contra hpos
              have hpos' : Smooth.Root.isStrictPos (fI (SInterval.point 0)) = true := by
                cases h : Smooth.Root.isStrictPos (fI (SInterval.point 0)) <;> simp_all
              have h0gt := Smooth.Root.pos_of_isStrictPos hpos' hf0_mem
              linarith
            have hcut_eq : Smooth.Root.cutRoot cfg.prec cfg.rootSteps fI dfI =
                ⟨.finite 0, .finite (BinaryGrid.scale cfg.prec)⟩ := by
              unfold Smooth.Root.cutRoot Smooth.Root.cutRootOn
              have hnot : ¬ (BinaryGrid.scale cfg.prec < 0) :=
                not_lt.mpr (BinaryGrid.scale_pos cfg.prec).le
              simp only [hnot, ↓reduceIte, hneg_false, Bool.false_and, hpos_false, Bool.false_eq_true]
            rw [hcut_eq]
            exact SInterval.mem_unitInterval le_rfl zero_le_one
  | firstRoot f ih =>
      refine ValSoundOn.of_valSound ?_
      rcases hreg with ⟨hreg_f, hcont, hdiff, hroot⟩
      have hf := (ih s x₀ env envDen henv hreg_f).toValSound
      have hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I →
          SInterval.mem cfg.prec ((f.denote (envDen x₀)) x)
            (Carrier.valInterval s ((eval cfg s f env) [] (Carrier.ofSInterval s I))) :=
        mem_valInterval_eval0 hf
      have hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cfg.prec x I →
          SInterval.mem cfg.prec (_root_.deriv (f.denote (envDen x₀)) x)
            (Carrier.extractDeriv cfg.prec 1
              (Carrier.collapseTail 1 s ((eval cfg s f env) [1] (Carrier.varBox cfg.prec 1 I)))) := by
        intro I x hx
        have hex := Carrier.soundAt_extractDeriv (soundAt_collapseTail_eval1 hf I x hx)
        simpa [SoundAt, DomPoint.dropPrefix, iteratedDeriv_one] using hex
      apply valSound_nonsmooth_real
      dsimp only [eval, Term.denote]
      have hm := Smooth.Root.mem_firstRoot (p := cfg.prec) (scanDepth := min cfg.rootSteps 12)
        (refineSteps := cfg.rootSteps) hcont hdiff hfI hdfI
      set r := Smooth.Root.firstRoot cfg.prec (min cfg.rootSteps 12) cfg.rootSteps
        (fun I => Carrier.valInterval s ((eval cfg s f env) [] (Carrier.ofSInterval s I)))
        (fun I => Carrier.extractDeriv cfg.prec 1
          (Carrier.collapseTail 1 s ((eval cfg s f env) [1] (Carrier.varBox cfg.prec 1 I))))
      change SInterval.mem cfg.prec _ (if r.status == .positive then SInterval.zero else r.bracket)
      have hnotpos : r.status ≠ .positive := by
        intro hpos
        rcases hroot with ⟨x, hx_icc, hx_le⟩
        have := hm.1 hpos x hx_icc
        linarith
      have hiff : (r.status == .positive) = false := by
        cases hst : r.status <;> simp_all
      simp only [hiff, Bool.false_eq_true, ↓reduceIte] at *
      exact hm.2.2.2 hroot hnotpos
  | gaussianIntegral f ih =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_of_real
        (soundAt_evalGaussianIntegral ((ih s x₀ env envDen henv hreg).toValSound))
        valSmooth_evalGaussianIntegral
  | gammaExpectation α f iha ihf =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_of_real
        (soundAt_evalGammaExpectation
          ((iha s x₀ env envDen henv hreg.1).toValSound).soundAt_real ((ihf s x₀ env envDen henv hreg.2).toValSound))
        valSmooth_evalGammaExpectation
  | poissonExpectation rate f ihr ihf =>
      refine ValSoundOn.of_valSound ?_
      exact valSound_of_real
        (soundAt_evalPoissonExpectation
          ((ihr s x₀ env envDen henv hreg.1).toValSound).soundAt_real ((ihf s x₀ env envDen henv hreg.2).toValSound))
        valSmooth_evalPoissonExpectation

/-- Fundamental soundness theorem with explicit `TermRegularWith` regularity hypothesis. -/
theorem eval_sound_with (cfg : EvalConfig) (s : Shape) {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (x₀ : DomPoint s)
    (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (henv : EnvSound cfg cfg.prec s x₀ env envDen)
    (hreg : TermRegularWith cfg s x₀ t env envDen) :
    ValSound cfg cfg.prec s τ x₀ (eval cfg s t env) (fun y => t.denote (envDen y)) :=
  eval_sound_on cfg s t x₀ env envDen henv hreg

/-- Fundamental soundness theorem for `Smooth.Lang.eval` against `Term.denote`. -/
theorem eval_sound (cfg : EvalConfig) (s : Shape) {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (x₀ : DomPoint s)
    (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (henv : EnvSound cfg cfg.prec s x₀ env envDen)
    (hreg : TermRegular cfg s t envDen) :
    ValSound cfg cfg.prec s τ x₀ (eval cfg s t env) (fun y => t.denote (envDen y)) :=
  eval_sound_with cfg s t x₀ env envDen henv (termRegularWith_of_termRegular henv hreg)

/-- Unconditional soundness for pure/elementary/higher-order-derivative/expectation terms,
    requiring zero regularity side conditions. -/
theorem eval_sound_pure (cfg : EvalConfig) (s : Shape) {Γ : List STy} {τ : STy}
    (t : Term Γ τ) (hpure : IsPureTerm t = true) (x₀ : DomPoint s)
    (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (henv : EnvSound cfg cfg.prec s x₀ env envDen) :
    ValSound cfg cfg.prec s τ x₀ (eval cfg s t env) (fun y => t.denote (envDen y)) :=
  eval_sound cfg s t x₀ env envDen henv (termRegular_of_isPureTerm t hpure envDen)

/-! ### 9. Closed-Term Regularity Helpers & Reflection API -/

theorem termRegular_integral01_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.integral01 f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  refine ⟨.of_with (termRegularWith_of_isPureTerm f hpure [] () env _), hcont, fun _ => ?_⟩
  simpa [Smooth.Integral.ParamSmoothOn] using hcont

theorem termRegular_max01_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.max01 f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm f hpure [] () env _, hcont⟩

theorem termRegular_min01_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.min01 f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm f hpure [] () env _, hcont⟩

theorem termRegular_argmax01_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.argmax01 f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm f hpure [] () env _, hcont⟩

theorem termRegular_argmin01_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.argmin01 f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm f hpure [] () env _, hcont⟩

theorem termRegular_forall01_closed {cfg : EvalConfig} {p : Term [] (.fn .real .sbool)}
    (hpure : IsPureTerm p = true)
    (hcont : ContinuousOn (p.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.forall01 p) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm p hpure [] () env _, hcont⟩

theorem termRegular_exists01_closed {cfg : EvalConfig} {p : Term [] (.fn .real .sbool)}
    (hpure : IsPureTerm p = true)
    (hcont : ContinuousOn (p.denote .nil) (Set.Icc (0 : ℝ) 1)) :
    TermRegular cfg [] (.exists01 p) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm p hpure [] () env _, hcont⟩

theorem termRegular_cutRoot_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1))
    (hdiff : DifferentiableOn ℝ (f.denote .nil) (Set.Ioo (0 : ℝ) 1))
    (hmono : MonotoneOn (f.denote .nil) (Set.Icc (0 : ℝ) 1) ∨
      AntitoneOn (f.denote .nil) (Set.Icc (0 : ℝ) 1))
    (hroot : ∃ t ∈ Set.Icc (0 : ℝ) 1, (f.denote .nil) t ≤ 0) :
    TermRegular cfg [] (.cutRoot f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm f hpure [] () env _, hcont, hdiff, hmono, hroot⟩

theorem termRegular_firstRoot_closed {cfg : EvalConfig} {f : Term [] (.fn .real .real)}
    (hpure : IsPureTerm f = true)
    (hcont : ContinuousOn (f.denote .nil) (Set.Icc (0 : ℝ) 1))
    (hdiff : DifferentiableOn ℝ (f.denote .nil) (Set.Ioo (0 : ℝ) 1))
    (hroot : ∃ t ∈ Set.Icc (0 : ℝ) 1, (f.denote .nil) t ≤ 0) :
    TermRegular cfg [] (.firstRoot f) (fun _ => .nil) := by
  intro x₀ env _
  cases x₀
  exact ⟨termRegularWith_of_isPureTerm f hpure [] () env _, hcont, hdiff, hroot⟩

/-- De Bruijn numeric index of a variable `Member τ Γ`. -/
def memberToNat : {τ : STy} → {Γ : List STy} → Member τ Γ → Nat
  | _, _, .here => 0
  | _, _, .there m => memberToNat m + 1

theorem memberToNat_inj {Γ : List STy} {m m' : Member .real Γ}
    (h : memberToNat m = memberToNat m') : m' = m := by
  induction m with
  | here =>
      cases m' with
      | here => rfl
      | there _ => simp [memberToNat] at h
  | there m₁ ih =>
      cases m' with
      | here => simp [memberToNat] at h
      | there m'₁ =>
          simp only [memberToNat, Nat.add_right_cancel_iff] at h
          exact congrArg Member.there (ih h)

/-- Check variable identity against a target `.real` de Bruijn variable `m`. -/
def isSameRealVar {Γ : List STy} (m m' : Member .real Γ) : Bool :=
  memberToNat m == memberToNat m'

theorem isSameRealVar_eq {Γ : List STy} {m m' : Member .real Γ}
    (h : isSameRealVar m m' = true) : m' = m :=
  memberToNat_inj (beq_iff_eq.mp h)

theorem localContDiff_snd_prod_univ {d : Nat} {ds : Shape}
    {U : Set (DomPoint (d :: ds))} {g : DomPoint (d :: ds) → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × DomPoint (d :: ds) => g q.2) (Set.univ ×ˢ U) :=
  hg.comp contDiffOn_snd (fun _ h => h.2)

theorem termRegular_closed_of_with {cfg : EvalConfig} {τ : STy} (t : Term [] τ)
    (h : TermRegularWith cfg [] Unit.unit t .nil (fun _ => .nil)) :
    TermRegular cfg [] t (fun _ => .nil) := by
  unfold TermRegular
  split
  · trivial
  · intro x₀ env _
    cases x₀
    cases env
    exact h

theorem termRegularWith_integral01_of_smoothCond {cfg : EvalConfig} :
    {s : Shape} → {x₀ : DomPoint s} → {Γ : List STy} →
    {f : Term Γ (.fn .real .real)} →
    {env : EvalEnv cfg s Γ} → {envDen : DomPoint s → DenoteEnv Γ} →
    TermRegularWith cfg s x₀ f env envDen →
    ContinuousOn (fun t => (f.denote (envDen x₀)) t) (Set.Icc (0 : ℝ) 1) →
    ((d : Nat) → (ds : Shape) → (x₀' : DomPoint (d :: ds)) →
      (env' : EvalEnv cfg (d :: ds) Γ) → (envDen' : DomPoint (d :: ds) → DenoteEnv Γ) →
      EnvSound cfg cfg.prec (d :: ds) x₀' env' envDen' →
      Carrier.isFullySmooth (d :: ds) (evalIntegral01Raw cfg (d :: ds) (eval cfg (d :: ds) f env')) = true →
      IntegralSmoothCond (d :: ds)
        (fun q : ℝ × DomPoint (d :: ds) => (f.denote (envDen' q.2)) q.1)
        (Set.Icc (0 : ℝ) 1) x₀') →
    EnvSound cfg cfg.prec s x₀ env envDen →
    TermRegularWith cfg s x₀ (.integral01 f) env envDen
  | [], x₀, _, _, _, _, hf, hcont, _, _ => by
      cases x₀
      exact ⟨.of_with hf, hcont, fun _ => by simpa [IntegralSmoothCond] using hcont⟩
  | d :: ds, x₀, _, _, env, envDen, hf, hcont, hsmooth, henv =>
      ⟨.of_with hf, hcont, hsmooth d ds x₀ env envDen henv⟩

/-- Evaluate a closed `.real` term to an enclosing `SInterval`. -/
def evalClosed (cfg : EvalConfig) (t : Term [] .real) : SInterval :=
  eval cfg [] t .nil

/-- Evaluate a closed `.sbool` term to an enclosing `SInterval`. -/
def evalClosedSBool (cfg : EvalConfig) (t : Term [] .sbool) : SInterval :=
  eval cfg [] t .nil

/-- Computable kernel-checkable bound checker for closed `.real` terms. -/
def checkClosedBound (cfg : EvalConfig) (t : Term [] .real) (lo hi : Rat) : Bool :=
  Smooth.Cert.checkRealBound cfg.prec (evalClosed cfg t) lo hi

/-- Computable kernel-checkable strict positivity checker for closed `.real` terms. -/
def checkClosedPos (cfg : EvalConfig) (t : Term [] .real) : Bool :=
  Smooth.Cert.checkRealPos (evalClosed cfg t)

/-- Computable kernel-checkable strict positivity checker for closed `.sbool` terms. -/
def checkClosedSBoolPos (cfg : EvalConfig) (t : Term [] .sbool) : Bool :=
  Smooth.Cert.checkRealPos (evalClosedSBool cfg t)

theorem mem_Icc_of_checkClosedBound {cfg : EvalConfig} {t : Term [] .real} {lo hi : Rat}
    (hreg : TermRegular cfg [] t (fun _ => .nil))
    (hchk : checkClosedBound cfg t lo hi = true) :
    t.denote .nil ∈ Set.Icc (lo : ℝ) (hi : ℝ) :=
  Smooth.Cert.mem_Icc_of_checkRealBound hchk
    (eval_sound cfg [] t () .nil (fun _ => .nil) (EnvSound.nil _) hreg)

theorem mem_Icc_of_checkClosedBound_pure {cfg : EvalConfig} {t : Term [] .real} {lo hi : Rat}
    (hpure : IsPureTerm t = true)
    (hchk : checkClosedBound cfg t lo hi = true) :
    t.denote .nil ∈ Set.Icc (lo : ℝ) (hi : ℝ) :=
  mem_Icc_of_checkClosedBound (termRegular_of_isPureTerm t hpure _) hchk

theorem pos_of_checkClosedPos {cfg : EvalConfig} {t : Term [] .real}
    (hreg : TermRegular cfg [] t (fun _ => .nil))
    (hpos : checkClosedPos cfg t = true) :
    0 < t.denote .nil :=
  Smooth.Cert.pos_of_checkRealPos hpos
    (eval_sound cfg [] t () .nil (fun _ => .nil) (EnvSound.nil _) hreg)

theorem pos_of_checkClosedPos_pure {cfg : EvalConfig} {t : Term [] .real}
    (hpure : IsPureTerm t = true)
    (hpos : checkClosedPos cfg t = true) :
    0 < t.denote .nil :=
  pos_of_checkClosedPos (termRegular_of_isPureTerm t hpure _) hpos

theorem pos_of_checkClosedSBoolPos {cfg : EvalConfig} {t : Term [] .sbool}
    (hreg : TermRegular cfg [] t (fun _ => .nil))
    (hpos : checkClosedSBoolPos cfg t = true) :
    0 < t.denote .nil :=
  Smooth.Cert.pos_of_checkRealPos hpos
    (eval_sound cfg [] t () .nil (fun _ => .nil) (EnvSound.nil _) hreg)

theorem pos_of_checkClosedSBoolPos_pure {cfg : EvalConfig} {t : Term [] .sbool}
    (hpure : IsPureTerm t = true)
    (hpos : checkClosedSBoolPos cfg t = true) :
    0 < t.denote .nil :=
  pos_of_checkClosedSBoolPos (termRegular_of_isPureTerm t hpure _) hpos


end Smooth.Lang
