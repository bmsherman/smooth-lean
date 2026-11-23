module

public import Smooth.Tactic.Reflect

@[expose] public section

/-!
# Typed Regularity (`Smooth.Lang.Typed`)

A typing discipline on the existing `Term` under which evaluator soundness needs no regularity
hypothesis. The evaluator and denotation are unchanged. `Reg` is a sufficient condition for the
general `TermRegular`, which remains the fallback for terms outside this fragment.

- `HasSort .smooth e`: `e` denotes a jointly `C^∞` function of its real variables. The sort is
  closed under `integral01`, so integrals may nest to any depth and capture outer variables.
- `HasSort .nonneg e` and `HasSort .pos e`: additionally, `e` is nonnegative or positive in every
  environment. Positivity is the refinement that makes `log`, `recip`, `sqrt`, and division total
  and smooth.
- `IsPred p`: `p` is a continuous smooth Boolean built from comparisons of smooth reals.
- `Reg t`: every regularity obligation of `t` follows from its typing.
- `checkReg`: a computable checker with `checkReg_sound`, used by `smooth_decide`.

Root finding is deliberately outside `Reg`: its side conditions (a sign change, monotonicity)
are global facts about a function that this sort system does not track.
-/

namespace Smooth.Lang.Typed

open Smooth
open Smooth.Tactic
open FloatLib.Numerics.Interval
open MeasureTheory
open scoped ContDiff

/-- Refinement sorts for real expressions. -/
inductive RSort : Type where
  | smooth
  | nonneg
  | pos
  deriving DecidableEq, Repr

/-- The value-level meaning of a sort. -/
def RSort.Holds : RSort → ℝ → Prop
  | .smooth, _ => True
  | .nonneg, x => 0 ≤ x
  | .pos, x => 0 < x

/-- Smooth, nonnegative, and positive real expressions. -/
inductive HasSort : {Γ : List STy} → RSort → Term Γ .real → Prop where
  | var {Γ} (m : Member .real Γ) : HasSort .smooth (.var m)
  | lit {Γ} (q : Rat) : HasSort (Γ := Γ) .smooth (.ratLit q)
  | pi {Γ} : HasSort (Γ := Γ) .smooth .pi
  | add {Γ} {a b : Term Γ .real} : HasSort .smooth a → HasSort .smooth b →
      HasSort .smooth (.binaryOp .add a b)
  | sub {Γ} {a b : Term Γ .real} : HasSort .smooth a → HasSort .smooth b →
      HasSort .smooth (.binaryOp .sub a b)
  | mul {Γ} {a b : Term Γ .real} : HasSort .smooth a → HasSort .smooth b →
      HasSort .smooth (.binaryOp .mul a b)
  | div {Γ} {a b : Term Γ .real} : HasSort .smooth a → HasSort .pos b →
      HasSort .smooth (.binaryOp .div a b)
  | neg {Γ} {a : Term Γ .real} : HasSort .smooth a → HasSort .smooth (.unaryOp .neg a)
  | exp {Γ} {a : Term Γ .real} : HasSort .smooth a → HasSort .smooth (.unaryOp .exp a)
  | sin {Γ} {a : Term Γ .real} : HasSort .smooth a → HasSort .smooth (.unaryOp .sin a)
  | cos {Γ} {a : Term Γ .real} : HasSort .smooth a → HasSort .smooth (.unaryOp .cos a)
  | sinh {Γ} {a : Term Γ .real} : HasSort .smooth a → HasSort .smooth (.unaryOp .sinh a)
  | cosh {Γ} {a : Term Γ .real} : HasSort .smooth a → HasSort .smooth (.unaryOp .cosh a)
  | atan {Γ} {a : Term Γ .real} : HasSort .smooth a → HasSort .smooth (.unaryOp .atan a)
  | pow {Γ} (n : Nat) {a : Term Γ .real} : HasSort .smooth a → HasSort .smooth (.powNat n a)
  | log {Γ} {a : Term Γ .real} : HasSort .pos a → HasSort .smooth (.unaryOp .log a)
  | recip {Γ} {a : Term Γ .real} : HasSort .pos a → HasSort .smooth (.unaryOp .recip a)
  | sqrt {Γ} {a : Term Γ .real} : HasSort .pos a → HasSort .smooth (.unaryOp .sqrt a)
  | integral {Γ σ} {b : Term (.real :: Γ) .real} : HasSort σ b →
      HasSort .smooth (.integral01 (.lam b))
  | ofNonneg {Γ} {a : Term Γ .real} : HasSort .nonneg a → HasSort .smooth a
  | ofPos {Γ} {a : Term Γ .real} : HasSort .pos a → HasSort .nonneg a
  | litNonneg {Γ} {q : Rat} : 0 ≤ q → HasSort (Γ := Γ) .nonneg (.ratLit q)
  | powEven {Γ} {n : Nat} {a : Term Γ .real} : Even n → HasSort .smooth a →
      HasSort .nonneg (.powNat n a)
  | addNonneg {Γ} {a b : Term Γ .real} : HasSort .nonneg a → HasSort .nonneg b →
      HasSort .nonneg (.binaryOp .add a b)
  | mulNonneg {Γ} {a b : Term Γ .real} : HasSort .nonneg a → HasSort .nonneg b →
      HasSort .nonneg (.binaryOp .mul a b)
  | litPos {Γ} {q : Rat} : 0 < q → HasSort (Γ := Γ) .pos (.ratLit q)
  | piPos {Γ} : HasSort (Γ := Γ) .pos .pi
  | expPos {Γ} {a : Term Γ .real} : HasSort .smooth a → HasSort .pos (.unaryOp .exp a)
  | coshPos {Γ} {a : Term Γ .real} : HasSort .smooth a → HasSort .pos (.unaryOp .cosh a)
  | addPosL {Γ} {a b : Term Γ .real} : HasSort .pos a → HasSort .nonneg b →
      HasSort .pos (.binaryOp .add a b)
  | addPosR {Γ} {a b : Term Γ .real} : HasSort .nonneg a → HasSort .pos b →
      HasSort .pos (.binaryOp .add a b)
  | mulPos {Γ} {a b : Term Γ .real} : HasSort .pos a → HasSort .pos b →
      HasSort .pos (.binaryOp .mul a b)
  | divPos {Γ} {a b : Term Γ .real} : HasSort .pos a → HasSort .pos b →
      HasSort .pos (.binaryOp .div a b)
  | powPos {Γ} (n : Nat) {a : Term Γ .real} : HasSort .pos a → HasSort .pos (.powNat n a)
  | sqrtPos {Γ} {a : Term Γ .real} : HasSort .pos a → HasSort .pos (.unaryOp .sqrt a)
  | recipPos {Γ} {a : Term Γ .real} : HasSort .pos a → HasSort .pos (.unaryOp .recip a)
  | integralPos {Γ} {b : Term (.real :: Γ) .real} : HasSort .pos b →
      HasSort .pos (.integral01 (.lam b))

theorem HasSort.toSmooth {Γ : List STy} {σ : RSort} {e : Term Γ .real} (h : HasSort σ e) :
    HasSort .smooth e := by
  cases σ with
  | smooth => exact h
  | nonneg => exact .ofNonneg h
  | pos => exact .ofNonneg (.ofPos h)

/-- Continuous smooth Booleans. -/
inductive IsPred {Γ : List STy} : Term Γ .sbool → Prop where
  | lit (b : Bool) : IsPred (.sboolLit b)
  | lt {σ₁ σ₂} {a b : Term Γ .real} : HasSort σ₁ a → HasSort σ₂ b → IsPred (.ltReal a b)
  | gt {σ₁ σ₂} {a b : Term Γ .real} : HasSort σ₁ a → HasSort σ₂ b → IsPred (.gtReal a b)
  | not {p : Term Γ .sbool} : IsPred p → IsPred (.sNot p)
  | and {p q : Term Γ .sbool} : IsPred p → IsPred q → IsPred (.sAnd p q)
  | or {p q : Term Γ .sbool} : IsPred p → IsPred q → IsPred (.sOr p q)

/-- Terms whose regularity obligations all follow from their typing. -/
inductive Reg : {Γ : List STy} → {τ : STy} → Term Γ τ → Prop where
  | pure {Γ τ} {t : Term Γ τ} : IsPureTerm t = true → Reg t
  | ofSort {Γ σ} {e : Term Γ .real} : HasSort σ e → Reg e
  | ofPred {Γ} {p : Term Γ .sbool} : IsPred p → Reg p
  | lam {Γ α β} {body : Term (α :: Γ) β} : Reg body → Reg (.lam body)
  | unary {Γ} (op : UnaryOp) {a : Term Γ .real} : Reg a → Reg (.unaryOp op a)
  | binary {Γ} (op : BinaryOp) {a b : Term Γ .real} : Reg a → Reg b → Reg (.binaryOp op a b)
  | powNat {Γ} (n : Nat) {a : Term Γ .real} : Reg a → Reg (.powNat n a)
  | ltReal {Γ} {a b : Term Γ .real} : Reg a → Reg b → Reg (.ltReal a b)
  | gtReal {Γ} {a b : Term Γ .real} : Reg a → Reg b → Reg (.gtReal a b)
  | deriv {Γ} {f : Term Γ (.fn .real .real)} {x : Term Γ .real} :
      Reg f → Reg x → Reg (.deriv f x)
  | nthDeriv {Γ} (n : Nat) {f : Term Γ (.fn .real .real)} {x : Term Γ .real} :
      Reg f → Reg x → Reg (.nthDeriv n f x)
  | max01 {Γ σ} {b : Term (.real :: Γ) .real} : HasSort σ b → Reg (.max01 (.lam b))
  | min01 {Γ σ} {b : Term (.real :: Γ) .real} : HasSort σ b → Reg (.min01 (.lam b))
  | argmax01 {Γ σ} {b : Term (.real :: Γ) .real} : HasSort σ b → Reg (.argmax01 (.lam b))
  | argmin01 {Γ σ} {b : Term (.real :: Γ) .real} : HasSort σ b → Reg (.argmin01 (.lam b))
  | forall01 {Γ} {p : Term (.real :: Γ) .sbool} : IsPred p → Reg (.forall01 (.lam p))
  | exists01 {Γ} {p : Term (.real :: Γ) .sbool} : IsPred p → Reg (.exists01 (.lam p))

/-! ### Semantics of the sorts -/

/-- Variables on which the denotation of a typed term can depend. Unlike `usesVarStrictly`, this
    looks through nested integrals. -/
def usesDeep : {Γ : List STy} → Member .real Γ → Term Γ .real → Bool
  | _, m, .var m' => isSameRealVar m m'
  | _, m, .unaryOp _ e => usesDeep m e
  | _, m, .binaryOp _ a b => usesDeep m a || usesDeep m b
  | _, m, .powNat n e =>
      match n with
      | 0 => false
      | _ + 1 => usesDeep m e
  | _, m, .integral01 (.lam b) => usesDeep (.there m) b
  | _, _, _ => false

/-- The denotation is `C^∞` on any open set where the variables it uses are. -/
def SmoothDen {Γ : List STy} (e : Term Γ .real) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (W : Set X), IsOpen W →
    ∀ ρ : X → DenoteEnv Γ,
      (∀ m : Member .real Γ, usesDeep m e = true →
        ContDiffOn ℝ ∞ (fun x => (ρ x).lookup m) W) →
      ContDiffOn ℝ ∞ (fun x => e.denote (ρ x)) W

theorem SmoothDen.continuous_slice {Γ : List STy} {b : Term (.real :: Γ) .real}
    (h : SmoothDen b) (env : DenoteEnv Γ) :
    Continuous (fun t : ℝ => b.denote (.cons t env)) := by
  have hcd : ContDiffOn ℝ ∞ (fun t : ℝ => b.denote (.cons t env)) Set.univ := by
    refine h ℝ Set.univ isOpen_univ (fun t : ℝ => .cons t env) ?_
    intro m _
    cases m with
    | here => exact contDiffOn_id
    | there m' => exact contDiffOn_const
  exact continuousOn_univ.1 hcd.continuousOn

private theorem smoothDen_integral {Γ : List STy} {b : Term (.real :: Γ) .real}
    (h : SmoothDen b) : SmoothDen (.integral01 (.lam b)) := by
  intro X _ _ W hW ρ hv
  have hjoint : ContDiffOn ℝ ∞ (fun q : X × ℝ => b.denote (.cons q.2 (ρ q.1)))
      (W ×ˢ Set.univ) := by
    refine h (X × ℝ) (W ×ˢ Set.univ) (hW.prod isOpen_univ)
      (fun q => .cons q.2 (ρ q.1)) ?_
    intro m huse
    cases m with
    | here => exact contDiff_snd.contDiffOn
    | there m' =>
        exact (hv m' (by simpa [usesDeep] using huse)).comp contDiffOn_fst (fun q hq => hq.1)
  exact ContDiffOn.parametric_intervalIntegral (μ := volume) (n := (⊤ : ℕ∞))
    (f := fun x t => b.denote (.cons t (ρ x))) hW
    (hjoint.mono (Set.prod_mono_right (Set.subset_univ _)))

/-- Every sort is sound: its value-level refinement holds and its denotation is smooth. -/
theorem HasSort.sem {Γ : List STy} {σ : RSort} {e : Term Γ .real} (h : HasSort σ e) :
    (∀ env : DenoteEnv Γ, σ.Holds (e.denote env)) ∧ SmoothDen e := by
  induction h with
  | var m =>
      exact ⟨fun _ => trivial, fun X _ _ W _ ρ hv =>
        hv m (by simp [usesDeep, isSameRealVar])⟩
  | lit q => exact ⟨fun _ => trivial, fun X _ _ W _ ρ _ => contDiffOn_const⟩
  | pi => exact ⟨fun _ => trivial, fun X _ _ W _ ρ _ => contDiffOn_const⟩
  | litNonneg hq =>
      exact ⟨fun _ => Rat.cast_nonneg.2 hq, fun X _ _ W _ ρ _ => contDiffOn_const⟩
  | litPos hq =>
      exact ⟨fun _ => Rat.cast_pos.2 hq, fun X _ _ W _ ρ _ => contDiffOn_const⟩
  | piPos => exact ⟨fun _ => Real.pi_pos, fun X _ _ W _ ρ _ => contDiffOn_const⟩
  | ofNonneg _ ih => exact ⟨fun _ => trivial, ih.2⟩
  | ofPos _ ih => exact ⟨fun env => (ih.1 env).le, ih.2⟩
  | add _ _ iha ihb =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact (iha.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm])).add
        (ihb.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm]))
  | addNonneg _ _ iha ihb =>
      refine ⟨fun env => add_nonneg (iha.1 env) (ihb.1 env), fun X _ _ W hW ρ hv => ?_⟩
      exact (iha.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm])).add
        (ihb.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm]))
  | addPosL _ _ iha ihb =>
      refine ⟨fun env => add_pos_of_pos_of_nonneg (iha.1 env) (ihb.1 env),
        fun X _ _ W hW ρ hv => ?_⟩
      exact (iha.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm])).add
        (ihb.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm]))
  | addPosR _ _ iha ihb =>
      refine ⟨fun env => add_pos_of_nonneg_of_pos (iha.1 env) (ihb.1 env),
        fun X _ _ W hW ρ hv => ?_⟩
      exact (iha.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm])).add
        (ihb.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm]))
  | sub _ _ iha ihb =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact (iha.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm])).sub
        (ihb.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm]))
  | mul _ _ iha ihb =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact (iha.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm])).mul
        (ihb.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm]))
  | mulNonneg _ _ iha ihb =>
      refine ⟨fun env => mul_nonneg (iha.1 env) (ihb.1 env), fun X _ _ W hW ρ hv => ?_⟩
      exact (iha.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm])).mul
        (ihb.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm]))
  | mulPos _ _ iha ihb =>
      refine ⟨fun env => mul_pos (iha.1 env) (ihb.1 env), fun X _ _ W hW ρ hv => ?_⟩
      exact (iha.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm])).mul
        (ihb.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm]))
  | div _ _ iha ihb =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact (iha.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm])).div
        (ihb.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm]))
        (fun x _ => (ihb.1 (ρ x)).ne')
  | divPos _ _ iha ihb =>
      refine ⟨fun env => div_pos (iha.1 env) (ihb.1 env), fun X _ _ W hW ρ hv => ?_⟩
      exact (iha.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm])).div
        (ihb.2 X W hW ρ fun m hm => hv m (by simp [usesDeep, hm]))
        (fun x _ => (ihb.1 (ρ x)).ne')
  | neg _ ih =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm)).neg
  | exp _ ih =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact Real.contDiff_exp.comp_contDiffOn
        (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm))
  | expPos _ ih =>
      refine ⟨fun _ => Real.exp_pos _, fun X _ _ W hW ρ hv => ?_⟩
      exact Real.contDiff_exp.comp_contDiffOn
        (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm))
  | sin _ ih =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact Real.contDiff_sin.comp_contDiffOn
        (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm))
  | cos _ ih =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact Real.contDiff_cos.comp_contDiffOn
        (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm))
  | sinh _ ih =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact Real.contDiff_sinh.comp_contDiffOn
        (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm))
  | cosh _ ih =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact Real.contDiff_cosh.comp_contDiffOn
        (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm))
  | coshPos _ ih =>
      refine ⟨fun _ => Real.cosh_pos _, fun X _ _ W hW ρ hv => ?_⟩
      exact Real.contDiff_cosh.comp_contDiffOn
        (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm))
  | atan _ ih =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact Real.contDiff_arctan.comp_contDiffOn
        (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm))
  | pow n _ ih =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      cases n with
      | zero => simpa [Term.denote] using (contDiffOn_const (c := (1 : ℝ)))
      | succ n => exact (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm)).pow _
  | @powEven _ n _ hn _ ih =>
      refine ⟨fun env => hn.pow_nonneg _, fun X _ _ W hW ρ hv => ?_⟩
      cases n with
      | zero => simpa [Term.denote] using (contDiffOn_const (c := (1 : ℝ)))
      | succ n => exact (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm)).pow _
  | powPos n _ ih =>
      refine ⟨fun env => pow_pos (ih.1 env) n, fun X _ _ W hW ρ hv => ?_⟩
      cases n with
      | zero => simpa [Term.denote] using (contDiffOn_const (c := (1 : ℝ)))
      | succ n => exact (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm)).pow _
  | log _ ih =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm)).log
        (fun x _ => (ih.1 (ρ x)).ne')
  | recip _ ih =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm)).inv
        (fun x _ => (ih.1 (ρ x)).ne')
  | recipPos _ ih =>
      refine ⟨fun env => inv_pos.2 (ih.1 env), fun X _ _ W hW ρ hv => ?_⟩
      exact (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm)).inv
        (fun x _ => (ih.1 (ρ x)).ne')
  | sqrt _ ih =>
      refine ⟨fun _ => trivial, fun X _ _ W hW ρ hv => ?_⟩
      exact (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm)).sqrt
        (fun x _ => (ih.1 (ρ x)).ne')
  | sqrtPos _ ih =>
      refine ⟨fun env => Real.sqrt_pos.2 (ih.1 env), fun X _ _ W hW ρ hv => ?_⟩
      exact (ih.2 X W hW ρ fun m hm => hv m (by simpa [usesDeep] using hm)).sqrt
        (fun x _ => (ih.1 (ρ x)).ne')
  | integral _ ih => exact ⟨fun _ => trivial, smoothDen_integral ih.2⟩
  | integralPos _ ih =>
      refine ⟨fun env => ?_, smoothDen_integral ih.2⟩
      exact intervalIntegral.intervalIntegral_pos_of_pos_on
        ((ih.2.continuous_slice env).intervalIntegrable _ _)
        (fun x _ => ih.1 (.cons x env)) zero_lt_one

theorem HasSort.denote_pos {Γ : List STy} {e : Term Γ .real} (h : HasSort .pos e)
    (env : DenoteEnv Γ) : 0 < e.denote env :=
  h.sem.1 env

theorem IsPred.continuous_slice {Γ : List STy} {p : Term (.real :: Γ) .sbool}
    (h : IsPred p) (env : DenoteEnv Γ) :
    Continuous (fun t : ℝ => p.denote (.cons t env)) := by
  induction h with
  | lit _ => exact continuous_const
  | lt ha hb => exact (hb.sem.2.continuous_slice env).sub (ha.sem.2.continuous_slice env)
  | gt ha hb => exact (ha.sem.2.continuous_slice env).sub (hb.sem.2.continuous_slice env)
  | not _ ih => exact ih.neg
  | and _ _ ihp ihq => exact ihp.min ihq
  | or _ _ ihp ihq => exact ihp.max ihq

/-! ### Reflecting nonsmoothness through nested quadrature -/

/-- The zeroth Taylor coefficient along every axis of a prefix. -/
def head0 : (pre s : Shape) → Carrier (pre ++ s) → Carrier s
  | [], _, c => c
  | _ :: pre, s, c => head0 pre s (Jet.get c ⟨0, Nat.zero_lt_succ _⟩)

private theorem allUpTo_true {p : Nat → Bool} {n : Nat} :
    allUpTo p n = true ↔ ∀ k, k < n → p k = true := by
  induction n with
  | zero => simp [allUpTo]
  | succ n ih =>
      simp only [allUpTo, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hn, hk⟩ k h
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | rfl
        · exact hk k hlt
        · exact hn
      · intro h
        exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

private theorem fs_iff {d : Nat} {ds : Shape} (j : Carrier (d :: ds)) :
    Carrier.isFullySmooth (d :: ds) j = true ↔
      j.smooth = true ∧ ∀ k : Fin (d + 1), Carrier.isFullySmooth ds (j.get k) = true := by
  simp only [Carrier.isFullySmooth, Bool.and_eq_true, allUpTo_true]
  constructor
  · rintro ⟨hsm, hsub⟩
    exact ⟨hsm, fun k => by simpa [k.2] using hsub k.1 k.2⟩
  · rintro ⟨hsm, hsub⟩
    exact ⟨hsm, fun k hk => by simpa [hk] using hsub ⟨k, hk⟩⟩

private theorem fs_head0 (pre s : Shape) (c : Carrier (pre ++ s))
    (h : Carrier.isFullySmooth (pre ++ s) c = true) :
    Carrier.isFullySmooth s (head0 pre s c) = true := by
  induction pre with
  | nil => exact h
  | cons x pre ih => exact ih _ (((fs_iff (ds := pre ++ s) c).1 h).2 ⟨0, Nat.zero_lt_succ x⟩)

private theorem get0_liftPrefix (d : Nat) (ds s : Shape) (c : Carrier s) :
    Jet.get (α := Carrier (ds ++ s)) (d := d) (Carrier.liftPrefix (d :: ds) s c)
      ⟨0, Nat.zero_lt_succ d⟩ = Carrier.liftPrefix ds s c := by
  by_cases hs : Carrier.isSmooth (ds ++ s) (Carrier.liftPrefix ds s c) = true
  · have e : (Carrier.liftPrefix (d :: ds) s c : Jet (Carrier (ds ++ s)) d) =
        Carrier.lift d (Carrier.liftPrefix ds s c) := ite_eq_left hs
    exact (congrArg (fun j : Jet (Carrier (ds ++ s)) d => Jet.get j ⟨0, Nat.zero_lt_succ d⟩) e).trans
      (by simp [Carrier.lift, Jet.get_ofFn])
  · have e : (Carrier.liftPrefix (d :: ds) s c : Jet (Carrier (ds ++ s)) d) =
        Jet.ofFn false fun k => if k.1 = 0 then Carrier.liftPrefix ds s c
          else Carrier.zero (ds ++ s) := ite_eq_right hs
    exact (congrArg (fun j : Jet (Carrier (ds ++ s)) d => Jet.get j ⟨0, Nat.zero_lt_succ d⟩) e).trans
      (by simp [Jet.get_ofFn])

private theorem head0_liftPrefix (ext s : Shape) (c : Carrier s) :
    head0 ext s (Carrier.liftPrefix ext s c) = c := by
  induction ext with
  | nil => rfl
  | cons d ds ih =>
      change head0 ds s (Jet.get (α := Carrier (ds ++ s)) (d := d)
        (Carrier.liftPrefix (d :: ds) s c) ⟨0, Nat.zero_lt_succ d⟩) = c
      rw [get0_liftPrefix, ih]

private theorem nonsmoothValue_not_fs (d : Nat) (ds : Shape) (I : SInterval) :
    Carrier.isFullySmooth (d :: ds) (Smooth.Optimize.nonsmoothValue (d :: ds) I) = false := by
  simp [Carrier.isFullySmooth, Smooth.Optimize.nonsmoothValue, Jet.smooth_ofFn]

private theorem head0_nonsmoothValue (pre s : Shape) (I : SInterval) :
    head0 pre s (Smooth.Optimize.nonsmoothValue (pre ++ s) I) =
      Smooth.Optimize.nonsmoothValue s I := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
      simpa [head0, Smooth.Optimize.nonsmoothValue, Jet.get_ofFn] using ih

private theorem head0_nonsmoothCarrier (pre s : Shape) (I : SInterval) :
    head0 pre s (Smooth.Integral.nonsmoothCarrier (pre ++ s) I) =
      Smooth.Integral.nonsmoothCarrier s I := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
      simpa [head0, Smooth.Integral.nonsmoothCarrier, Jet.get_ofFn] using ih

private theorem nonsmoothCarrier_not_fs (d : Nat) (ds : Shape) (I : SInterval) :
    Carrier.isFullySmooth (d :: ds) (Smooth.Integral.nonsmoothCarrier (d :: ds) I) = false := by
  simp [Carrier.isFullySmooth, Smooth.Integral.nonsmoothCarrier, Jet.smooth_ofFn]

private theorem head0_add (pre s : Shape) (a b : Carrier (pre ++ s)) :
    head0 pre s (Carrier.add (pre ++ s) a b) =
      Carrier.add s (head0 pre s a) (head0 pre s b) := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
      simp only [head0]
      rw [← ih]
      simp [Carrier.add, Jet.get_ofFn]

private theorem fs_add {s : Shape} {a b : Carrier s}
    (h : Carrier.isFullySmooth s (Carrier.add s a b) = true) :
    Carrier.isFullySmooth s a = true ∧ Carrier.isFullySmooth s b = true := by
  induction s with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
      have h' := (fs_iff _).1 h
      simp only [Carrier.add, Jet.smooth_ofFn, Bool.and_eq_true, Jet.get_ofFn] at h'
      exact ⟨(fs_iff _).2 ⟨h'.1.1, fun k => (ih (h'.2 k)).1⟩,
        (fs_iff _).2 ⟨h'.1.2, fun k => (ih (h'.2 k)).2⟩⟩

private theorem fs_foldl_add {α : Type} (pre s : Shape) (step : α → Carrier (pre ++ s))
    (xs : List α) (acc : Carrier (pre ++ s))
    (h : Carrier.isFullySmooth s
      (head0 pre s (xs.foldl (fun a x => Carrier.add (pre ++ s) a (step x)) acc)) = true) :
    ∀ x ∈ xs, Carrier.isFullySmooth s (head0 pre s (step x)) = true := by
  have hacc : ∀ (ys : List α) (acc : Carrier (pre ++ s)),
      Carrier.isFullySmooth s
        (head0 pre s (ys.foldl (fun a x => Carrier.add (pre ++ s) a (step x)) acc)) = true →
      Carrier.isFullySmooth s (head0 pre s acc) = true := by
    intro ys
    induction ys with
    | nil => exact fun _ h => h
    | cons y ys ih =>
        intro acc h
        have := ih _ h
        rw [head0_add] at this
        exact (fs_add this).1
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · have := hacc ys _ h
        rw [head0_add] at this
        exact (fs_add this).2
      · exact ih _ h x hx

private theorem head0_riemann (p : Nat) (pre s : Shape) (a b : Int) (c : Carrier (pre ++ s)) :
    head0 pre s (Smooth.Integral.riemannCellCarrier p (pre ++ s) a b c) =
      Smooth.Integral.riemannCellCarrier p s a b (head0 pre s c) := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
      simp only [head0]
      rw [← ih]
      simp [Smooth.Integral.riemannCellCarrier, Jet.get_ofFn]

private theorem fs_riemann {p : Nat} {s : Shape} {a b : Int} {c : Carrier s}
    (h : Carrier.isFullySmooth s (Smooth.Integral.riemannCellCarrier p s a b c) = true) :
    Carrier.isFullySmooth s c = true := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
      have h' := (fs_iff _).1 h
      simp only [Smooth.Integral.riemannCellCarrier, Jet.smooth_ofFn, Jet.get_ofFn] at h'
      exact (fs_iff _).2 ⟨h'.1, fun k => ih (h'.2 k)⟩

private theorem tqc_smooth {p n d : Nat} {ds : Shape} {a b : Int}
    {mid : Carrier (n :: d :: ds)} {cell : Carrier ((n + 1) :: d :: ds)}
    (h : (Smooth.Integral.jetAndSubJetsSmooth mid &&
      Smooth.Integral.jetAndSubJetsSmooth cell) = true) :
    Smooth.Integral.taylorQuadCellCarrier p n (d :: ds) a b mid cell =
      Jet.ofFn true fun j =>
        Smooth.Integral.taylorQuadCellCarrier p n ds a b
          (Jet.ofFn true fun k => Jet.get (Jet.get (α := Carrier (d :: ds)) mid k) j)
          (Jet.ofFn true fun k => Jet.get (Jet.get (α := Carrier (d :: ds)) cell k) j) :=
  ite_eq_left h

private theorem tqc_riemann {p n d : Nat} {ds : Shape} {a b : Int}
    {mid : Carrier (n :: d :: ds)} {cell : Carrier ((n + 1) :: d :: ds)}
    (h : ¬ (Smooth.Integral.jetAndSubJetsSmooth mid &&
      Smooth.Integral.jetAndSubJetsSmooth cell) = true)
    (hc : (Jet.get (α := Carrier (d :: ds)) cell ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth = true) :
    Smooth.Integral.taylorQuadCellCarrier p n (d :: ds) a b mid cell =
      Smooth.Integral.riemannCellCarrier p (d :: ds) a b
        (Jet.get (α := Carrier (d :: ds)) cell ⟨0, Nat.zero_lt_succ (n + 1)⟩) :=
  (ite_eq_right h).trans (ite_eq_left hc)

private theorem tqc_nonsmooth {p n d : Nat} {ds : Shape} {a b : Int}
    {mid : Carrier (n :: d :: ds)} {cell : Carrier ((n + 1) :: d :: ds)}
    (h : ¬ (Smooth.Integral.jetAndSubJetsSmooth mid &&
      Smooth.Integral.jetAndSubJetsSmooth cell) = true)
    (hc : ¬ (Jet.get (α := Carrier (d :: ds)) cell ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth = true) :
    Smooth.Integral.taylorQuadCellCarrier p n (d :: ds) a b mid cell =
      Smooth.Integral.nonsmoothCarrier (d :: ds) (Smooth.Integral.riemannCell p a b
        (Carrier.valInterval (d :: ds)
          (Jet.get (α := Carrier (d :: ds)) cell ⟨0, Nat.zero_lt_succ (n + 1)⟩))) :=
  (ite_eq_right h).trans (ite_eq_right hc)

/-- A fully smooth Taylor cell has a fully smooth zeroth quadrature coefficient. -/
private theorem fs_taylorCell_base {p n : Nat} {a b : Int} (s : Shape)
    (mid : Carrier (n :: s)) (cell : Carrier ((n + 1) :: s))
    (h : Carrier.isFullySmooth s (Smooth.Integral.taylorQuadCellCarrier p n s a b mid cell) = true) :
    Carrier.isFullySmooth s (Jet.get (α := Carrier s) cell ⟨0, Nat.zero_lt_succ _⟩) = true := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
      by_cases hsm : (Smooth.Integral.jetAndSubJetsSmooth mid &&
          Smooth.Integral.jetAndSubJetsSmooth cell) = true
      · rw [tqc_smooth hsm] at h
        have hcell := (Smooth.Integral.jetAndSubJetsSmooth_iff cell).1
          (Bool.and_eq_true_iff.1 hsm).2
        have h' := (fs_iff _).1 h
        simp only [Jet.get_ofFn] at h'
        refine (fs_iff _).2 ⟨hcell.2 ⟨0, Nat.zero_lt_succ _⟩, fun j => ?_⟩
        have := ih _ _ (h'.2 j)
        simpa [Jet.get_ofFn] using this
      · by_cases hc : (Jet.get (α := Carrier (d :: ds)) cell
            ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth = true
        · rw [tqc_riemann hsm hc] at h
          exact fs_riemann h
        · rw [tqc_nonsmooth hsm hc, nonsmoothCarrier_not_fs] at h
          exact Bool.noConfusion h

private theorem fs_taylorCell {p n : Nat} {a b : Int} (pre : Shape) (d : Nat) (ds : Shape)
    (mid : Carrier (n :: (pre ++ d :: ds))) (cell : Carrier ((n + 1) :: (pre ++ d :: ds)))
    (h : Carrier.isFullySmooth (d :: ds) (head0 pre (d :: ds)
      (Smooth.Integral.taylorQuadCellCarrier p n (pre ++ d :: ds) a b mid cell)) = true) :
    Carrier.isFullySmooth (d :: ds) (head0 ((n + 1) :: pre) (d :: ds) cell) = true := by
  induction pre with
  | nil => exact fs_taylorCell_base (d :: ds) mid cell h
  | cons x pre ih =>
      let R := pre ++ d :: ds
      change Carrier.isFullySmooth (d :: ds) (head0 pre (d :: ds) (Jet.get (α := Carrier R)
        (Smooth.Integral.taylorQuadCellCarrier p n (x :: R) a b mid cell)
        ⟨0, Nat.zero_lt_succ x⟩)) = true at h
      by_cases hsm : (Smooth.Integral.jetAndSubJetsSmooth (d := x) (ds := R) mid &&
          Smooth.Integral.jetAndSubJetsSmooth (d := x) (ds := R) cell) = true
      · rw [tqc_smooth hsm] at h
        simp only [Jet.get_ofFn] at h
        have := ih _ _ h
        simpa [head0, Jet.get_ofFn] using this
      · by_cases hc : (Jet.get (α := Carrier (x :: R)) cell
            ⟨0, Nat.zero_lt_succ (n + 1)⟩).smooth = true
        · rw [tqc_riemann hsm hc] at h
          simp only [Smooth.Integral.riemannCellCarrier, Jet.get_ofFn] at h
          have h2 := h
          rw [head0_riemann] at h2
          exact fs_riemann h2
        · rw [tqc_nonsmooth hsm hc] at h
          simp only [Smooth.Integral.nonsmoothCarrier, Jet.get_ofFn] at h
          have hn := head0_nonsmoothCarrier pre (d :: ds)
            (Smooth.Integral.riemannCell p a b (Carrier.valInterval (x :: R)
              (Jet.get (α := Carrier (x :: R)) cell ⟨0, Nat.zero_lt_succ (n + 1)⟩)))
          have h3 := (congrArg (Carrier.isFullySmooth (d :: ds)) hn).symm.trans h
          rw [nonsmoothCarrier_not_fs] at h3
          exact Bool.noConfusion h3

private theorem head_of_eq_ns {pre : Shape} {d : Nat} {ds : Shape} {c : Carrier (pre ++ d :: ds)}
    {I : SInterval} (e : c = Smooth.Optimize.nonsmoothValue (pre ++ d :: ds) I) :
    Carrier.isFullySmooth (d :: ds) (head0 pre (d :: ds) c) = false := by
  rw [e, head0_nonsmoothValue]
  exact nonsmoothValue_not_fs d ds I

private theorem not_fs_of_head {pre : Shape} {d : Nat} {ds : Shape} {c : Carrier (pre ++ d :: ds)}
    (h : Carrier.isFullySmooth (d :: ds) (head0 pre (d :: ds) c) = false) :
    Carrier.isFullySmooth (pre ++ d :: ds) c = false := by
  by_contra hne
  have := fs_head0 pre (d :: ds) c (Bool.eq_true_of_not_eq_false hne)
  rw [h] at this
  exact Bool.noConfusion this

private theorem evalUnary_ns (cfg : EvalConfig) (op : UnaryOp) {D : Nat} {Ds : Shape}
    (a : Carrier (D :: Ds)) (ha : Carrier.isFullySmooth (D :: Ds) a = false) :
    evalUnaryOp cfg (D :: Ds) op a = Smooth.Optimize.nonsmoothValue (D :: Ds)
      (Carrier.valInterval (D :: Ds) (evalUnaryOpRaw cfg (D :: Ds) op a)) := by
  simp [evalUnaryOp, ha]

private theorem evalBinary_ns (cfg : EvalConfig) (op : BinaryOp)
    (hop : op ≠ .max ∧ op ≠ .min) {D : Nat} {Ds : Shape} (a b : Carrier (D :: Ds))
    (hab : (Carrier.isFullySmooth (D :: Ds) a && Carrier.isFullySmooth (D :: Ds) b) = false) :
    evalBinaryOp cfg (D :: Ds) op a b = Smooth.Optimize.nonsmoothValue (D :: Ds)
      (Carrier.valInterval (D :: Ds) (evalBinaryOpRaw cfg (D :: Ds) op a b)) := by
  cases op with
  | max => exact absurd rfl hop.1
  | min => exact absurd rfl hop.2
  | add | sub | mul | div | positivePow => simp [evalBinaryOp, hab]

private theorem evalPow_ns (p : Nat) (n : Nat) {D : Nat} {Ds : Shape} (a : Carrier (D :: Ds))
    (ha : Carrier.isFullySmooth (D :: Ds) a = false) :
    evalPowNat p (D :: Ds) a (n + 1) = Smooth.Optimize.nonsmoothValue (D :: Ds)
      (Carrier.valInterval (D :: Ds) (Carrier.pow p (D :: Ds) a (n + 1))) := by
  simp [evalPowNat, ha]

/-- The property `HasSort.flag` proves: nonsmoothness of a used variable is visible in the
    result's zeroth coefficient along any prefix of quadrature axes. -/
def FlagReflects (cfg : EvalConfig) {Γ : List STy} (e : Term Γ .real) : Prop :=
  ∀ {d : Nat} {ds : Shape} (pre : Shape) (m : Member .real Γ)
    (env : EvalEnv cfg (pre ++ d :: ds) Γ), usesDeep m e = true →
    Carrier.isFullySmooth (d :: ds) (head0 pre (d :: ds) (env.lookup m)) = false →
    Carrier.isFullySmooth (d :: ds) (head0 pre (d :: ds) (eval cfg (pre ++ d :: ds) e env)) = false

private theorem flag_unary {cfg : EvalConfig} {Γ : List STy} (op : UnaryOp) {a : Term Γ .real}
    (ih : FlagReflects cfg a) : FlagReflects cfg (.unaryOp op a) := by
  intro d ds pre m env huse hm
  have ha := not_fs_of_head (ih pre m env (by simpa [usesDeep] using huse) hm)
  cases pre with
  | nil => exact head_of_eq_ns (pre := []) (evalUnary_ns cfg op (D := d) (Ds := ds) _ ha)
  | cons x p =>
      exact head_of_eq_ns (pre := x :: p) (evalUnary_ns cfg op (D := x) (Ds := p ++ d :: ds) _ ha)

private theorem flag_binary {cfg : EvalConfig} {Γ : List STy} (op : BinaryOp)
    (hop : op ≠ .max ∧ op ≠ .min) {a b : Term Γ .real}
    (iha : FlagReflects cfg a) (ihb : FlagReflects cfg b) :
    FlagReflects cfg (.binaryOp op a b) := by
  intro d ds pre m env huse hm
  have hor : usesDeep m a = true ∨ usesDeep m b = true := by simpa [usesDeep] using huse
  have hab : (Carrier.isFullySmooth (pre ++ d :: ds) (eval cfg (pre ++ d :: ds) a env) &&
      Carrier.isFullySmooth (pre ++ d :: ds) (eval cfg (pre ++ d :: ds) b env)) = false := by
    rcases hor with h | h
    · simp [not_fs_of_head (iha pre m env h hm)]
    · simp [not_fs_of_head (ihb pre m env h hm)]
  cases pre with
  | nil => exact head_of_eq_ns (pre := []) (evalBinary_ns cfg op hop (D := d) (Ds := ds) _ _ hab)
  | cons x p =>
      exact head_of_eq_ns (pre := x :: p)
        (evalBinary_ns cfg op hop (D := x) (Ds := p ++ d :: ds) _ _ hab)

private theorem flag_pow {cfg : EvalConfig} {Γ : List STy} (n : Nat) {a : Term Γ .real}
    (ih : FlagReflects cfg a) : FlagReflects cfg (.powNat n a) := by
  intro d ds pre m env huse hm
  cases n with
  | zero => simp [usesDeep] at huse
  | succ n =>
      have ha := not_fs_of_head (ih pre m env (by simpa [usesDeep] using huse) hm)
      cases pre with
      | nil => exact head_of_eq_ns (pre := []) (evalPow_ns cfg.prec n (D := d) (Ds := ds) _ ha)
      | cons x p =>
          exact head_of_eq_ns (pre := x :: p)
            (evalPow_ns cfg.prec n (D := x) (Ds := p ++ d :: ds) _ ha)

private theorem partition_ne_nil (p depth : Nat) :
    Smooth.Integral.uniformPartition depth 0 (BinaryGrid.scale p) ≠ [] := by
  have hpart := Smooth.Integral.isValidPartition_uniformPartition depth (BinaryGrid.scale_pos p).le
  intro hemp
  rw [hemp] at hpart
  simp only [Smooth.Integral.isValidPartition, decide_eq_true_eq] at hpart
  have hpos := BinaryGrid.scale_pos p
  omega

private theorem raw_zero {cfg : EvalConfig} {s : Shape}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)} (h : cfg.quadOrder = 0) :
    evalIntegral01Raw cfg s vf =
      Smooth.Integral.integral01Carrier cfg.prec cfg.quadDepth s
        (fun I => vf [] (Carrier.ofSInterval s I)) := by
  rcases cfg with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  simp only at h
  subst h
  rfl

private theorem raw_succ {cfg : EvalConfig} {s : Shape}
    {vf : (ext : Shape) → Carrier (ext ++ s) → Carrier (ext ++ s)} {q : Nat}
    (h : cfg.quadOrder = q + 1) :
    evalIntegral01Raw cfg s vf =
      Smooth.Integral.integral01TaylorCarrier cfg.prec (q + 1) cfg.quadDepth s
        (fun a b => vf [q + 1]
          (Carrier.varBox cfg.prec (q + 1) (Smooth.Integral.midInterval a b)))
        (fun a b => vf [q + 1 + 1]
          (Carrier.varBox cfg.prec (q + 1 + 1) ⟨.finite a, .finite b⟩)) := by
  rcases cfg with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  simp only at h
  subst h
  rfl

private theorem fs_integralTaylor {p n depth : Nat} (pre : Shape) (d : Nat) (ds : Shape)
    (fMid : Int → Int → Carrier (n :: (pre ++ d :: ds)))
    (fCell : Int → Int → Carrier ((n + 1) :: (pre ++ d :: ds)))
    (h : Carrier.isFullySmooth (d :: ds) (head0 pre (d :: ds)
      (Smooth.Integral.integral01TaylorCarrier p n depth (pre ++ d :: ds) fMid fCell)) = true) :
    ∀ c ∈ Smooth.Integral.uniformPartition depth 0 (BinaryGrid.scale p),
      Carrier.isFullySmooth (d :: ds) (head0 ((n + 1) :: pre) (d :: ds) (fCell c.1 c.2)) = true := by
  intro c hc
  refine fs_taylorCell (p := p) (a := c.1) (b := c.2) pre d ds (fMid c.1 c.2) (fCell c.1 c.2) ?_
  cases pre with
  | nil =>
      exact fs_foldl_add [] (d :: ds)
        (fun c : Int × Int => Smooth.Integral.taylorQuadCellCarrier p n (d :: ds) c.1 c.2
          (fMid c.1 c.2) (fCell c.1 c.2)) _ _ h c hc
  | cons x q =>
      exact fs_foldl_add (x :: q) (d :: ds)
        (fun c : Int × Int => Smooth.Integral.taylorQuadCellCarrier p n (x :: (q ++ d :: ds))
          c.1 c.2 (fMid c.1 c.2) (fCell c.1 c.2)) _ _ h c hc

private theorem head0_lift_one (x : Nat) (pre s : Shape) (c : Carrier (pre ++ s)) :
    head0 (x :: pre) s (Carrier.liftPrefix [x] (pre ++ s) c) = head0 pre s c :=
  congrArg (head0 pre s) (get0_liftPrefix x [] (pre ++ s) c)

private theorem flag_integral {cfg : EvalConfig} {Γ : List STy} {b : Term (.real :: Γ) .real}
    (ih : FlagReflects cfg b) : FlagReflects cfg (.integral01 (.lam b)) := by
  intro d ds pre m env huse hm
  have hb : usesDeep (.there m) b = true := by simpa [usesDeep] using huse
  by_contra hne
  have hfs := Bool.eq_true_of_not_eq_false hne
  have hres : Carrier.isFullySmooth (d :: ds) (head0 pre (d :: ds)
      (evalIntegral01Raw cfg (pre ++ d :: ds) (eval cfg (pre ++ d :: ds) (.lam b) env))) = true := by
    by_cases hf : Carrier.isFullySmooth (pre ++ d :: ds)
        (evalIntegral01Raw cfg (pre ++ d :: ds) (eval cfg (pre ++ d :: ds) (.lam b) env)) = true
    · have he : eval cfg (pre ++ d :: ds) (.integral01 (.lam b)) env =
          evalIntegral01Raw cfg (pre ++ d :: ds) (eval cfg (pre ++ d :: ds) (.lam b) env) := by
        exact ite_eq_left hf
      rwa [he] at hfs
    · have he : eval cfg (pre ++ d :: ds) (.integral01 (.lam b)) env =
          Smooth.Optimize.nonsmoothValue (pre ++ d :: ds) (Carrier.valInterval (pre ++ d :: ds)
            (evalIntegral01Raw cfg (pre ++ d :: ds) (eval cfg (pre ++ d :: ds) (.lam b) env))) := by
        exact ite_eq_right hf
      exact absurd (head_of_eq_ns he) hne
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (partition_ne_nil cfg.prec cfg.quadDepth)
  cases hqo : cfg.quadOrder with
  | zero =>
      rw [raw_zero hqo] at hres
      have hstep := fs_foldl_add pre (d :: ds)
        (fun c : Int × Int => Smooth.Integral.riemannCellCarrier cfg.prec (pre ++ d :: ds) c.1 c.2
          (eval cfg (pre ++ d :: ds) (.lam b) env [] (Carrier.ofSInterval (pre ++ d :: ds)
            ⟨.finite c.1, .finite c.2⟩))) _ _ hres c hc
      simp only [head0_riemann] at hstep
      have hbody := fs_riemann hstep
      have hlook : Carrier.isFullySmooth (d :: ds) (head0 pre (d :: ds)
          ((EvalEnv.cons (τ := .real) (Carrier.ofSInterval (pre ++ d :: ds) ⟨.finite c.1, .finite c.2⟩ :
              Val cfg ([] ++ (pre ++ d :: ds)) .real)
            (env.liftPrefix [] (pre ++ d :: ds))).lookup (.there m))) = false := by
        rw [EvalEnv.lookup, EvalEnv.lookup_liftPrefix]
        exact hm
      have hfalse := ih pre (.there m) _ hb hlook
      exact Bool.noConfusion (hbody.symm.trans hfalse)
  | succ q =>
      rw [raw_succ hqo] at hres
      have hstep := fs_integralTaylor pre d ds _ _ hres c hc
      have hlook : Carrier.isFullySmooth (d :: ds) (head0 ((q + 1 + 1) :: pre) (d :: ds)
          ((EvalEnv.cons (τ := .real) (Carrier.varBox cfg.prec (q + 1 + 1) ⟨.finite c.1, .finite c.2⟩ :
              Val cfg ([q + 1 + 1] ++ (pre ++ d :: ds)) .real)
            (env.liftPrefix [q + 1 + 1] (pre ++ d :: ds))).lookup (.there m))) = false := by
        rw [EvalEnv.lookup, EvalEnv.lookup_liftPrefix]
        exact (congrArg (Carrier.isFullySmooth (d :: ds))
          (head0_lift_one (q + 1 + 1) pre (d :: ds) (env.lookup m))).trans hm
      have hfalse := ih ((q + 1 + 1) :: pre) (.there m) _ hb hlook
      exact Bool.noConfusion (hstep.symm.trans hfalse)

/-- Nonsmoothness of a used variable is always visible in a typed term's evaluation. -/
theorem HasSort.flag {cfg : EvalConfig} {Γ : List STy} {σ : RSort} {e : Term Γ .real}
    (h : HasSort σ e) : FlagReflects cfg e := by
  induction h with
  | var m' =>
      intro d ds pre m env huse hm
      have hsame : m' = m := isSameRealVar_eq (by simpa [usesDeep] using huse)
      subst hsame
      exact hm
  | lit _ | pi | litNonneg _ | litPos _ | piPos =>
      intro d ds pre m env huse _
      simp [usesDeep] at huse
  | add _ _ iha ihb | addNonneg _ _ iha ihb | addPosL _ _ iha ihb | addPosR _ _ iha ihb =>
      exact flag_binary .add (by simp) iha ihb
  | sub _ _ iha ihb => exact flag_binary .sub (by simp) iha ihb
  | mul _ _ iha ihb | mulNonneg _ _ iha ihb | mulPos _ _ iha ihb =>
      exact flag_binary .mul (by simp) iha ihb
  | div _ _ iha ihb | divPos _ _ iha ihb => exact flag_binary .div (by simp) iha ihb
  | neg _ ih => exact flag_unary .neg ih
  | exp _ ih | expPos _ ih => exact flag_unary .exp ih
  | sin _ ih => exact flag_unary .sin ih
  | cos _ ih => exact flag_unary .cos ih
  | sinh _ ih => exact flag_unary .sinh ih
  | cosh _ ih | coshPos _ ih => exact flag_unary .cosh ih
  | atan _ ih => exact flag_unary .atan ih
  | log _ ih => exact flag_unary .log ih
  | recip _ ih | recipPos _ ih => exact flag_unary .recip ih
  | sqrt _ ih | sqrtPos _ ih => exact flag_unary .sqrt ih
  | pow n _ ih | powPos n _ ih => exact flag_pow n ih
  | @powEven _ n _ _ _ ih => exact flag_pow n ih
  | ofNonneg _ ih | ofPos _ ih => exact ih
  | integral _ ih | integralPos _ ih => exact flag_integral ih

/-! ### Discharging the integral's parametric smoothness obligation -/

private theorem memberToNat_lt {Γ : List STy} (m : Member .real Γ) :
    memberToNat m < Γ.length := by
  induction m with
  | here => simp [memberToNat]
  | there _ ih => simpa [memberToNat] using ih

private instance finiteMember (Γ : List STy) : Finite (Member .real Γ) :=
  Finite.of_injective (fun m => (⟨memberToNat m, memberToNat_lt m⟩ : Fin Γ.length))
    (fun _ _ h => (memberToNat_inj (Fin.mk.inj_iff.1 h)).symm)

private theorem top_eq (s : Shape) :
    (Smooth.Integral.instNormedAddCommGroupDomPoint s).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceDomPoint s := by
  induction s with
  | nil => rfl
  | cons _ ds ih =>
      change @instTopologicalSpaceProd ℝ (DomPoint ds) _
        ((Smooth.Integral.instNormedAddCommGroupDomPoint ds).toUniformSpace.toTopologicalSpace) =
        @instTopologicalSpaceProd ℝ (DomPoint ds) _ (instTopologicalSpaceDomPoint ds)
      rw [ih]

theorem smooth_var_of_integral {cfg : EvalConfig} {d : Nat} {ds : Shape} {Γ : List STy}
    {σ : RSort} {b : Term (.real :: Γ) .real} (hb : HasSort σ b)
    (env : EvalEnv cfg (d :: ds) Γ) (m : Member .real Γ)
    (hsm : Carrier.isFullySmooth (d :: ds)
      (evalIntegral01Raw cfg (d :: ds) (eval cfg (d :: ds) (.lam b) env)) = true)
    (huse : usesDeep (.there m) b = true) :
    Carrier.isFullySmooth (d :: ds) (env.lookup m) = true := by
  by_contra hnot
  have hm := Bool.eq_false_iff.mpr hnot
  have hflag := (HasSort.integral hb).flag (cfg := cfg) (d := d) (ds := ds) [] m env
    (by simpa [usesDeep] using huse) hm
  have he : eval cfg (d :: ds) (.integral01 (.lam b)) env =
      evalIntegral01Raw cfg (d :: ds) (eval cfg (d :: ds) (.lam b) env) := by
    exact ite_eq_left hsm
  change Carrier.isFullySmooth (d :: ds) (eval cfg (d :: ds) (.integral01 (.lam b)) env) = false
    at hflag
  rw [he, hsm] at hflag
  exact Bool.noConfusion hflag

theorem integralSmoothCond_of_hasSort {cfg : EvalConfig} {d : Nat} {ds : Shape}
    {Γ : List STy} {σ : RSort} {b : Term (.real :: Γ) .real} (hb : HasSort σ b)
    {x₀ : DomPoint (d :: ds)} {env : EvalEnv cfg (d :: ds) Γ}
    {envDen : DomPoint (d :: ds) → DenoteEnv Γ}
    (henv : EnvSound cfg cfg.prec (d :: ds) x₀ env envDen)
    (hsm : Carrier.isFullySmooth (d :: ds)
      (evalIntegral01Raw cfg (d :: ds) (eval cfg (d :: ds) (.lam b) env)) = true) :
    IntegralSmoothCond (d :: ds)
      (fun q : ℝ × DomPoint (d :: ds) => ((Term.lam b).denote (envDen q.2)) q.1)
      (Set.Icc (0 : ℝ) 1) x₀ := by
  have hlocal : ∀ m : Member .real Γ,
      ∃ U ∈ @nhds (DomPoint (d :: ds)) (instTopologicalSpaceDomPoint (d :: ds)) x₀,
        usesDeep (.there m) b = true →
          ContDiffOn ℝ ∞ (fun y => (envDen y).lookup m) U := by
    intro m
    by_cases huse : usesDeep (.there m) b = true
    · obtain ⟨U, hU, hcd⟩ := (henv m).contDiffOn_of_real
        (smooth_var_of_integral hb env m hsm huse)
      exact ⟨U, hU, fun _ => hcd⟩
    · exact ⟨Set.univ, Filter.univ_mem, fun h => absurd h huse⟩
  choose U hU hcd using hlocal
  have hV : (⋂ m, U m) ∈ @nhds (DomPoint (d :: ds)) (instTopologicalSpaceDomPoint (d :: ds)) x₀ :=
    Filter.iInter_mem.2 hU
  have hV' := hV
  rw [← top_eq (d :: ds)] at hV'
  obtain ⟨W, hWsub, hWo, hxW⟩ :=
    (@mem_nhds_iff (DomPoint (d :: ds))
      ((Smooth.Integral.instNormedAddCommGroupDomPoint (d :: ds)).toUniformSpace.toTopologicalSpace)
      x₀ _).1 hV'
  have hWn : W ∈ @nhds (DomPoint (d :: ds)) (instTopologicalSpaceDomPoint (d :: ds)) x₀ := by
    rw [← top_eq (d :: ds)]
    exact @IsOpen.mem_nhds _
      ((Smooth.Integral.instNormedAddCommGroupDomPoint (d :: ds)).toUniformSpace.toTopologicalSpace)
      x₀ W hWo hxW
  refine ⟨Set.univ, W, isOpen_univ, Set.subset_univ _, hWn, ?_⟩
  refine hb.sem.2 (ℝ × DomPoint (d :: ds)) (Set.univ ×ˢ W)
    (@IsOpen.prod ℝ (DomPoint (d :: ds)) _
      ((Smooth.Integral.instNormedAddCommGroupDomPoint (d :: ds)).toUniformSpace.toTopologicalSpace)
      _ _ isOpen_univ hWo)
    (fun q => .cons q.1 (envDen q.2)) ?_
  intro m huse
  cases m with
  | here => exact contDiff_fst.contDiffOn
  | there m' =>
      exact localContDiff_snd_prod_univ
        ((hcd m' huse).mono (hWsub.trans (Set.iInter_subset _ _)))

/-! ### Typing implies regularity -/

private theorem regular_integral {cfg : EvalConfig} {Γ : List STy} {σ : RSort}
    {b : Term (.real :: Γ) .real} (hb : HasSort σ b)
    (ih : ∀ (s : Shape) (x₀ : DomPoint s) (env : EvalEnv cfg s (.real :: Γ))
      (envDen : DomPoint s → DenoteEnv (.real :: Γ)),
      EnvSound cfg cfg.prec s x₀ env envDen → TermRegularWith cfg s x₀ b env envDen) :
    ∀ (s : Shape) (x₀ : DomPoint s) (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ),
      EnvSound cfg cfg.prec s x₀ env envDen →
      TermRegularWith cfg s x₀ (.integral01 (.lam b)) env envDen := by
  intro s x₀ env envDen henv
  refine termRegularWith_integral01_of_smoothCond ?_
    (hb.sem.2.continuous_slice _).continuousOn
    (fun _ _ _ _ _ henv' hsm => integralSmoothCond_of_hasSort hb henv' hsm) henv
  intro ext y₀ varg argDen hdrop harg _
  exact ih (ext ++ s) y₀ _ _ (EnvSound.cons harg (envSound_liftPrefix ext s hdrop henv))

/-- A sorted term satisfies the evaluator's regularity predicate at every sound environment. -/
theorem HasSort.termRegularWith {cfg : EvalConfig} {Γ : List STy} {σ : RSort} {e : Term Γ .real}
    (h : HasSort σ e) :
    ∀ (s : Shape) (x₀ : DomPoint s) (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ),
      EnvSound cfg cfg.prec s x₀ env envDen → TermRegularWith cfg s x₀ e env envDen := by
  induction h with
  | var _ | lit _ | pi | litNonneg _ | litPos _ | piPos => intros; trivial
  | add _ _ iha ihb | addNonneg _ _ iha ihb | addPosL _ _ iha ihb | addPosR _ _ iha ihb
  | sub _ _ iha ihb | mul _ _ iha ihb | mulNonneg _ _ iha ihb | mulPos _ _ iha ihb
  | div _ _ iha ihb | divPos _ _ iha ihb =>
      intro s x₀ env envDen henv
      exact ⟨iha s x₀ env envDen henv, ihb s x₀ env envDen henv⟩
  | neg _ ih | exp _ ih | expPos _ ih | sin _ ih | cos _ ih | sinh _ ih | cosh _ ih
  | coshPos _ ih | atan _ ih | log _ ih | recip _ ih | recipPos _ ih | sqrt _ ih | sqrtPos _ ih
  | pow _ _ ih | powPos _ _ ih | powEven _ _ ih =>
      intro s x₀ env envDen henv
      exact ih s x₀ env envDen henv
  | ofNonneg _ ih | ofPos _ ih => exact ih
  | integral hb ih | integralPos hb ih => exact regular_integral hb ih

theorem IsPred.termRegularWith {cfg : EvalConfig} {Γ : List STy} {p : Term Γ .sbool}
    (h : IsPred p) :
    ∀ (s : Shape) (x₀ : DomPoint s) (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ),
      EnvSound cfg cfg.prec s x₀ env envDen → TermRegularWith cfg s x₀ p env envDen := by
  induction h with
  | lit _ => intros; trivial
  | lt ha hb | gt ha hb =>
      intro s x₀ env envDen henv
      exact ⟨ha.termRegularWith s x₀ env envDen henv, hb.termRegularWith s x₀ env envDen henv⟩
  | not _ ih =>
      intro s x₀ env envDen henv
      exact ih s x₀ env envDen henv
  | and _ _ ihp ihq | or _ _ ihp ihq =>
      intro s x₀ env envDen henv
      exact ⟨ihp s x₀ env envDen henv, ihq s x₀ env envDen henv⟩

private theorem regular_lam {cfg : EvalConfig} {Γ : List STy} {α β : STy}
    {body : Term (α :: Γ) β}
    (ih : ∀ (s : Shape) (x₀ : DomPoint s) (env : EvalEnv cfg s (α :: Γ))
      (envDen : DomPoint s → DenoteEnv (α :: Γ)),
      EnvSound cfg cfg.prec s x₀ env envDen → TermRegularWith cfg s x₀ body env envDen)
    (s : Shape) (x₀ : DomPoint s) (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (henv : EnvSound cfg cfg.prec s x₀ env envDen) :
    TermRegularWith cfg s x₀ (.lam body) env envDen := by
  intro ext y₀ varg argDen hdrop harg _
  exact ih (ext ++ s) y₀ _ _ (EnvSound.cons harg (envSound_liftPrefix ext s hdrop henv))

/-- Every `Reg` term satisfies the evaluator's regularity predicate at every sound environment. -/
theorem Reg.termRegularWith {cfg : EvalConfig} {Γ : List STy} {τ : STy} {t : Term Γ τ}
    (h : Reg t) :
    ∀ (s : Shape) (x₀ : DomPoint s) (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ),
      EnvSound cfg cfg.prec s x₀ env envDen → TermRegularWith cfg s x₀ t env envDen := by
  induction h with
  | pure hp =>
      intro s x₀ env envDen _
      exact termRegularWith_of_isPureTerm _ hp s x₀ env envDen
  | ofSort hs => exact hs.termRegularWith
  | ofPred hp => exact hp.termRegularWith
  | lam _ ih => exact regular_lam ih
  | unary _ _ ih | powNat _ _ ih =>
      intro s x₀ env envDen henv
      exact ih s x₀ env envDen henv
  | binary _ _ _ iha ihb | ltReal _ _ iha ihb | gtReal _ _ iha ihb
  | deriv _ _ iha ihb | nthDeriv _ _ _ iha ihb =>
      intro s x₀ env envDen henv
      exact ⟨iha s x₀ env envDen henv, ihb s x₀ env envDen henv⟩
  | max01 hb | min01 hb | argmax01 hb | argmin01 hb =>
      intro s x₀ env envDen henv
      exact ⟨regular_lam hb.termRegularWith s x₀ env envDen henv,
        (hb.sem.2.continuous_slice _).continuousOn⟩
  | forall01 hp | exists01 hp =>
      intro s x₀ env envDen henv
      exact ⟨regular_lam hp.termRegularWith s x₀ env envDen henv,
        (hp.continuous_slice _).continuousOn⟩

/-- **Typed soundness.** `eval_sound` with the regularity hypothesis replaced by typing. -/
theorem eval_sound_typed (cfg : EvalConfig) (s : Shape) {Γ : List STy} {τ : STy}
    {t : Term Γ τ} (ht : Reg t) (x₀ : DomPoint s)
    (env : EvalEnv cfg s Γ) (envDen : DomPoint s → DenoteEnv Γ)
    (henv : EnvSound cfg cfg.prec s x₀ env envDen) :
    ValSound cfg cfg.prec s τ x₀ (eval cfg s t env) (fun y => t.denote (envDen y)) :=
  eval_sound_with cfg s t x₀ env envDen henv (ht.termRegularWith s x₀ env envDen henv)

/-- A passing bound check on a closed typed term proves the bound. -/
theorem mem_Icc_of_check_typed {cfg : EvalConfig} {t : Term [] .real} {lo hi : Rat}
    (ht : Reg t) (hchk : checkClosedBound cfg t lo hi = true) :
    t.denote .nil ∈ Set.Icc (lo : ℝ) (hi : ℝ) :=
  Smooth.Cert.mem_Icc_of_checkRealBound hchk
    (eval_sound_typed cfg [] ht Unit.unit .nil (fun _ => .nil) (EnvSound.nil _))

/-- A passing positivity check on a closed typed smooth Boolean proves it true. -/
theorem pos_of_check_typed {cfg : EvalConfig} {t : Term [] .sbool}
    (ht : Reg t) (hchk : checkClosedSBoolPos cfg t = true) :
    0 < t.denote .nil :=
  Smooth.Cert.pos_of_checkRealPos hchk
    (eval_sound_typed cfg [] ht Unit.unit .nil (fun _ => .nil) (EnvSound.nil _))

/-! ### Computable checker -/

def inferUnary : UnaryOp → RSort → Option RSort
  | .neg, _ | .sin, _ | .cos, _ | .sinh, _ | .atan, _ => some .smooth
  | .exp, _ | .cosh, _ => some .pos
  | .log, .pos => some .smooth
  | .recip, .pos | .sqrt, .pos => some .pos
  | _, _ => none

def inferBinary : BinaryOp → RSort → RSort → Option RSort
  | .add, .pos, .pos | .add, .pos, .nonneg | .add, .nonneg, .pos => some .pos
  | .add, .nonneg, .nonneg => some .nonneg
  | .add, _, _ | .sub, _, _ => some .smooth
  | .mul, .pos, .pos => some .pos
  | .mul, .pos, .nonneg | .mul, .nonneg, .pos | .mul, .nonneg, .nonneg => some .nonneg
  | .mul, _, _ => some .smooth
  | .div, .pos, .pos => some .pos
  | .div, _, .pos => some .smooth
  | _, _, _ => none

def inferPow (n : Nat) : RSort → RSort
  | .pos => .pos
  | _ => if n % 2 = 0 then .nonneg else .smooth

/-- Infer the strongest sort the syntax-directed rules give. -/
def inferSort : {Γ : List STy} → Term Γ .real → Option RSort
  | _, .var _ => some .smooth
  | _, .ratLit q => some (if 0 < q then .pos else if 0 ≤ q then .nonneg else .smooth)
  | _, .pi => some .pos
  | _, .unaryOp op a => (inferSort a).bind (inferUnary op)
  | _, .binaryOp op a b =>
      (inferSort a).bind fun sa => (inferSort b).bind fun sb => inferBinary op sa sb
  | _, .powNat n a => (inferSort a).map (inferPow n)
  | _, .integral01 (.lam b) =>
      (inferSort b).map fun σ => if σ = .pos then .pos else .smooth
  | _, _ => none

private theorem inferUnary_sound {Γ : List STy} {op : UnaryOp} {sa σ : RSort} {a : Term Γ .real}
    (ha : HasSort sa a) (h : inferUnary op sa = some σ) : HasSort σ (.unaryOp op a) := by
  cases op <;> cases sa <;> simp [inferUnary] at h <;> subst h <;>
    first
    | exact .neg ha.toSmooth | exact .sin ha.toSmooth | exact .cos ha.toSmooth
    | exact .sinh ha.toSmooth | exact .atan ha.toSmooth | exact .expPos ha.toSmooth
    | exact .coshPos ha.toSmooth | exact .log ha | exact .recipPos ha | exact .sqrtPos ha

private theorem inferBinary_sound {Γ : List STy} {op : BinaryOp} {sa sb σ : RSort}
    {a b : Term Γ .real} (ha : HasSort sa a) (hb : HasSort sb b)
    (h : inferBinary op sa sb = some σ) : HasSort σ (.binaryOp op a b) := by
  cases op <;> cases sa <;> cases sb <;> simp [inferBinary] at h <;> subst h <;>
    first
    | exact .addPosL ha (.ofPos hb) | exact .addPosL ha hb | exact .addPosR ha hb
    | exact .addNonneg ha hb | exact .add ha.toSmooth hb.toSmooth
    | exact .sub ha.toSmooth hb.toSmooth | exact .mulPos ha hb
    | exact .mulNonneg (.ofPos ha) hb | exact .mulNonneg ha (.ofPos hb)
    | exact .mulNonneg ha hb | exact .mul ha.toSmooth hb.toSmooth
    | exact .divPos ha hb | exact .div ha.toSmooth hb

private theorem inferPow_sound {Γ : List STy} {n : Nat} {sa : RSort} {a : Term Γ .real}
    (ha : HasSort sa a) : HasSort (inferPow n sa) (.powNat n a) := by
  cases sa with
  | pos => exact .powPos n ha
  | smooth | nonneg =>
      simp only [inferPow]
      split
      · exact .powEven (Nat.even_iff.2 ‹_›) ha.toSmooth
      · exact .pow n ha.toSmooth

theorem inferSort_sound : {Γ : List STy} → (e : Term Γ .real) → {σ : RSort} →
    inferSort e = some σ → HasSort σ e
  | _, .var m, σ, h => by
      simp [inferSort] at h
      subst h
      exact .var m
  | _, .ratLit q, σ, h => by
      simp only [inferSort, Option.some.injEq] at h
      subst h
      split
      · exact .litPos ‹_›
      · split
        · exact .litNonneg ‹_›
        · exact .lit q
  | _, .pi, σ, h => by
      simp [inferSort] at h
      subst h
      exact .piPos
  | _, .unaryOp op a, σ, h => by
      simp only [inferSort, Option.bind_eq_some_iff] at h
      obtain ⟨sa, hsa, h⟩ := h
      exact inferUnary_sound (inferSort_sound a hsa) h
  | _, .binaryOp op a b, σ, h => by
      simp only [inferSort, Option.bind_eq_some_iff] at h
      obtain ⟨sa, hsa, sb, hsb, h⟩ := h
      exact inferBinary_sound (inferSort_sound a hsa) (inferSort_sound b hsb) h
  | _, .powNat n a, σ, h => by
      simp only [inferSort, Option.map_eq_some_iff] at h
      obtain ⟨sa, hsa, rfl⟩ := h
      exact inferPow_sound (inferSort_sound a hsa)
  | _, .integral01 (.lam b), σ, h => by
      simp only [inferSort, Option.map_eq_some_iff] at h
      obtain ⟨sb, hsb, rfl⟩ := h
      have hb := inferSort_sound b hsb
      by_cases hp : sb = .pos
      · subst hp
        simpa using HasSort.integralPos hb
      · simpa [hp] using HasSort.integral hb
  | _, .integral01 (.var _), _, h | _, .integral01 (.app _ _), _, h
  | _, .integral01 (.letE _ _), _, h | _, .integral01 (.fst _), _, h
  | _, .integral01 (.snd _), _, h | _, .integral01 (.ifBool _ _ _), _, h
  | _, .integral01 (.natRec _ _ _), _, h
  | _, .app _ _, _, h | _, .letE _ _, _, h | _, .fst _, _, h | _, .snd _, _, h
  | _, .intToReal _, _, h | _, .ifBool _ _ _, _, h | _, .natRec _ _ _, _, h
  | _, .deriv _ _, _, h | _, .nthDeriv _ _ _, _, h | _, .max01 _, _, h | _, .min01 _, _, h
  | _, .argmax01 _, _, h | _, .argmin01 _, _, h | _, .cutRoot _, _, h | _, .firstRoot _, _, h
  | _, .gaussianIntegral _, _, h | _, .gammaExpectation _ _, _, h
  | _, .poissonExpectation _ _, _, h => by simp [inferSort] at h

def checkPred : {Γ : List STy} → Term Γ .sbool → Bool
  | _, .sboolLit _ => true
  | _, .ltReal a b | _, .gtReal a b => (inferSort a).isSome && (inferSort b).isSome
  | _, .sNot p => checkPred p
  | _, .sAnd p q | _, .sOr p q => checkPred p && checkPred q
  | _, _ => false

private theorem hasSort_of_isSome {Γ : List STy} {e : Term Γ .real}
    (h : (inferSort e).isSome = true) : ∃ σ, HasSort σ e := by
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 h
  exact ⟨σ, inferSort_sound e hσ⟩

theorem checkPred_sound : {Γ : List STy} → (p : Term Γ .sbool) → checkPred p = true → IsPred p
  | _, .sboolLit b, _ => .lit b
  | _, .ltReal a b, h => by
      simp only [checkPred, Bool.and_eq_true] at h
      obtain ⟨_, ha⟩ := hasSort_of_isSome h.1
      obtain ⟨_, hb⟩ := hasSort_of_isSome h.2
      exact .lt ha hb
  | _, .gtReal a b, h => by
      simp only [checkPred, Bool.and_eq_true] at h
      obtain ⟨_, ha⟩ := hasSort_of_isSome h.1
      obtain ⟨_, hb⟩ := hasSort_of_isSome h.2
      exact .gt ha hb
  | _, .sNot p, h => .not (checkPred_sound p (by simpa [checkPred] using h))
  | _, .sAnd p q, h => by
      simp only [checkPred, Bool.and_eq_true] at h
      exact .and (checkPred_sound p h.1) (checkPred_sound q h.2)
  | _, .sOr p q, h => by
      simp only [checkPred, Bool.and_eq_true] at h
      exact .or (checkPred_sound p h.1) (checkPred_sound q h.2)
  | _, .var _, h | _, .app _ _, h | _, .letE _ _, h | _, .fst _, h | _, .snd _, h
  | _, .ifBool _ _ _, h | _, .natRec _ _ _, h | _, .forall01 _, h | _, .exists01 _, h => by
      simp [checkPred] at h

/-- Computable sufficient check for `Reg`. -/
def checkReg : {Γ : List STy} → {τ : STy} → Term Γ τ → Bool
  | _, _, .lam body => checkReg body
  | _, _, .unaryOp _ a => checkReg a
  | _, _, .binaryOp _ a b => checkReg a && checkReg b
  | _, _, .powNat _ a => checkReg a
  | _, _, .deriv f x => checkReg f && checkReg x
  | _, _, .nthDeriv _ f x => checkReg f && checkReg x
  | _, _, .integral01 (.lam b) => (inferSort b).isSome
  | _, _, .max01 (.lam b) => (inferSort b).isSome
  | _, _, .min01 (.lam b) => (inferSort b).isSome
  | _, _, .argmax01 (.lam b) => (inferSort b).isSome
  | _, _, .argmin01 (.lam b) => (inferSort b).isSome
  | _, _, .forall01 (.lam p) => checkPred p
  | _, _, .exists01 (.lam p) => checkPred p
  | _, _, .ltReal a b => checkReg a && checkReg b
  | _, _, .gtReal a b => checkReg a && checkReg b
  | _, _, t => IsPureTerm t

theorem checkReg_sound {Γ : List STy} {τ : STy} (t : Term Γ τ) : checkReg t = true → Reg t := by
  induction t with
  | lam _ ih => exact fun h => .lam (ih h)
  | unaryOp op _ ih => exact fun h => .unary op (ih h)
  | binaryOp op _ _ iha ihb =>
      intro h
      simp only [checkReg, Bool.and_eq_true] at h
      exact .binary op (iha h.1) (ihb h.2)
  | powNat n _ ih => exact fun h => .powNat n (ih h)
  | deriv _ _ ihf ihx =>
      intro h
      simp only [checkReg, Bool.and_eq_true] at h
      exact .deriv (ihf h.1) (ihx h.2)
  | nthDeriv n _ _ ihf ihx =>
      intro h
      simp only [checkReg, Bool.and_eq_true] at h
      exact .nthDeriv n (ihf h.1) (ihx h.2)
  | integral01 f _ =>
      intro h
      cases f with
      | lam b =>
          obtain ⟨_, hb⟩ := hasSort_of_isSome (e := b) h
          exact .ofSort (.integral hb)
      | _ => exact .pure h
  | max01 f _ =>
      intro h
      cases f with
      | lam b =>
          obtain ⟨_, hb⟩ := hasSort_of_isSome (e := b) h
          exact .max01 hb
      | _ => exact .pure h
  | min01 f _ =>
      intro h
      cases f with
      | lam b =>
          obtain ⟨_, hb⟩ := hasSort_of_isSome (e := b) h
          exact .min01 hb
      | _ => exact .pure h
  | argmax01 f _ =>
      intro h
      cases f with
      | lam b =>
          obtain ⟨_, hb⟩ := hasSort_of_isSome (e := b) h
          exact .argmax01 hb
      | _ => exact .pure h
  | argmin01 f _ =>
      intro h
      cases f with
      | lam b =>
          obtain ⟨_, hb⟩ := hasSort_of_isSome (e := b) h
          exact .argmin01 hb
      | _ => exact .pure h
  | forall01 f _ =>
      intro h
      cases f with
      | lam p => exact .forall01 (checkPred_sound p h)
      | _ => exact .pure h
  | exists01 f _ =>
      intro h
      cases f with
      | lam p => exact .exists01 (checkPred_sound p h)
      | _ => exact .pure h
  | ltReal _ _ iha ihb =>
      intro h
      simp only [checkReg, Bool.and_eq_true] at h
      exact .ltReal (iha h.1) (ihb h.2)
  | gtReal _ _ iha ihb =>
      intro h
      simp only [checkReg, Bool.and_eq_true] at h
      exact .gtReal (iha h.1) (ihb h.2)
  | _ => exact fun h => .pure h

/-- The entry point used by `smooth_decide`. -/
theorem termRegular_of_checkReg {cfg : EvalConfig} {τ : STy} (t : Term [] τ)
    (h : checkReg t = true) : TermRegular cfg [] t (fun _ => .nil) :=
  termRegular_closed_of_with t
    ((checkReg_sound t h).termRegularWith [] Unit.unit .nil _ (EnvSound.nil _))

/-! ### Examples -/

section Examples

/-- `∫₀¹ log (1 + x²) dx`. Typing `log` requires a proof that its argument is positive. -/
def logOnePlusSq : Term [] .real :=
  .integral01 (.lam (.unaryOp .log
    (.binaryOp .add (.ratLit 1) (.powNat 2 (.var .here)))))

theorem logOnePlusSq_mem :
    logOnePlusSq.denote .nil ∈ Set.Icc ((26 / 100 : Rat) : ℝ) ((27 / 100 : Rat) : ℝ) :=
  mem_Icc_of_check_typed (cfg := { prec := 24, quadDepth := 3, quadOrder := 4 })
    (checkReg_sound _ (by decide +kernel)) (by decide +kernel)

/-- A two-level integral whose inner integrand captures the outer variable. -/
def nestedExpProd : Term [] .real :=
  .integral01 (.lam (.integral01 (.lam
    (.unaryOp .exp (.binaryOp .mul (.var (.there .here)) (.var .here))))))

theorem nestedExpProd_mem :
    nestedExpProd.denote .nil ∈ Set.Icc ((13 / 10 : Rat) : ℝ) ((14 / 10 : Rat) : ℝ) :=
  mem_Icc_of_check_typed (cfg := { prec := 20, quadDepth := 2, quadOrder := 2 })
    (checkReg_sound _ (by decide +kernel)) (by decide +kernel)

/-- A log-partition function. Positivity flows through the integral into `log`. -/
def logPartition : Term [] .real :=
  .unaryOp .log (.integral01 (.lam (.unaryOp .exp (.unaryOp .sin (.var .here)))))

theorem logPartition_reg : Reg logPartition := checkReg_sound _ (by decide +kernel)

/-- A variable has no positivity refinement. -/
theorem not_pos_var {Γ : List STy} (m : Member .real Γ) : ¬ HasSort .pos (.var m) := by
  intro h
  cases h

/-- `log x` for an unconstrained `x` is rejected. -/
theorem log_var_untypable {Γ : List STy} {σ : RSort} (m : Member .real Γ) :
    inferSort (.unaryOp .log (.var m)) ≠ some σ := by
  simp [inferSort, inferUnary]

end Examples

end Smooth.Lang.Typed

namespace Smooth.Lang

/-- Second derivative of a parametric integral. Its regularity follows from typing. -/
theorem termSecondDerivIntegralExpMul_mem_Icc :
    iteratedDeriv 2 (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1 ∈
      Set.Icc (718 / 1000 : ℝ) (719 / 1000) := by
  have hmem := Typed.mem_Icc_of_check_typed
    (Typed.checkReg_sound termSecondDerivIntegralExpMul (by decide +kernel))
    check_termSecondDerivIntegralExpMul
  have hden : termSecondDerivIntegralExpMul.denote .nil =
      iteratedDeriv 2 (fun t => ∫ x in (0 : ℝ)..1, Real.exp (t * x)) 1 := by
    simp [termSecondDerivIntegralExpMul, Term.denote, UnaryOp.denote, BinaryOp.denote,
      DenoteEnv.lookup]
  rw [hden] at hmem
  norm_num at hmem ⊢
  exact hmem

end Smooth.Lang
