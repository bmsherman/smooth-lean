module

public import Smooth.Interval.Basic
public import FloatLib.Numerics.Enclosure.Interval.ElementaryProof
public import FloatLib.Numerics.Enclosure.Interval.HyperbolicProof
public import FloatLib.Numerics.Enclosure.Interval.InverseTrigProof
public import FloatLib.Numerics.Enclosure.Interval.InverseHyperbolicProof

@[expose] public section

/-!
# Verified Elementary Functions on `SInterval`

Lifts `FloatLib`'s verified rational-interval enclosures (`exp`, `log`, `sqrt`, `sin`, `cos`,
`tan`, `asin`, `acos`, `atan`, `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `π`) onto
extended binary-grid intervals `SInterval`, preserving sharp bounds on half-infinite rays
(e.g. `exp (-∞, b] ⊆ [0, exp b]`, `sqrt [a, +∞) ⊆ [sqrt a, +∞)`, `sin/cos (-∞, +∞) ⊆ [-1, 1]`).
-/

namespace Smooth.SInterval

open FloatLib.Numerics.Interval
open FloatLib.Numerics

/-- Enclose a rational interval onto the binary grid `2^(-p)` with outward rounding. -/
def ofRatInterval (p : Nat) (I : FloatLib.Numerics.Interval ℚ) : SInterval :=
  ⟨.finite (BinaryGrid.enclose p I.lo).lo, .finite (BinaryGrid.enclose p I.hi).hi⟩

theorem mem_ofRatInterval {p : Nat} {I : FloatLib.Numerics.Interval ℚ} {x : ℝ}
    (hx : I.ContainsReal some x) : mem p x (ofRatInterval p I) := by
  obtain ⟨hlo, hhi⟩ := (containsReal_some_iff I x).1 hx
  have h1 := (BinaryGrid.containsReal_iff p _ _).1 (BinaryGrid.containsReal_enclose p I.lo)
  have h2 := (BinaryGrid.containsReal_iff p _ _).1 (BinaryGrid.containsReal_enclose p I.hi)
  refine ⟨?_, ?_⟩
  · simp only [ofRatInterval, EBound.toEReal_finite, EReal.coe_le_coe_iff]
    exact h1.1.trans hlo
  · simp only [ofRatInterval, EBound.toEReal_finite, EReal.coe_le_coe_iff]
    exact hhi.trans h2.2

/-- Helper: decode a finite `SInterval` into a rational `FloatLib.Numerics.Interval ℚ`. -/
def toRatInterval (p : Nat) (a b : Int) : FloatLib.Numerics.Interval ℚ :=
  ⟨BinaryGrid.toRat p a, BinaryGrid.toRat p b⟩

theorem toRatInterval_containsReal {p : Nat} {a b : Int} {x : ℝ}
    (hx : mem p x ⟨.finite a, .finite b⟩) :
    (toRatInterval p a b).ContainsReal some x := by
  rw [containsReal_some_iff]
  rcases hx with ⟨hlo, hhi⟩
  simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff] at hlo hhi
  simpa [toRatInterval, BinaryGrid.cast_toRat] using And.intro hlo hhi

/-- Constant enclosure for `π` at precision `p` and Taylor depth `terms`. -/
def pi (p terms : Nat) : SInterval :=
  let q := Enclosure.piQuarter terms
  ofRatInterval p ⟨4 * q.lo, 4 * q.hi⟩

theorem mem_pi (p terms : Nat) : mem p Real.pi (pi p terms) := by
  apply mem_ofRatInterval
  rw [containsReal_some_iff]
  have h := Enclosure.contains_piQuarter terms
  push_cast
  constructor <;> linarith [h.1, h.2]

/-- Default Taylor degree chosen from binary precision `p`. -/
def defaultTerms (p : Nat) : Nat := p / 2 + 8

private theorem toRatInterval_self_containsReal (p : Nat) (a : Int) :
    (toRatInterval p a a).ContainsReal some (BinaryGrid.toRat p a : ℝ) := by
  rw [containsReal_some_iff]
  simp [toRatInterval]

/-- Lift a total rational-interval enclosure to `SInterval` with global `fallback` on rays. -/
def liftRatTotal (p : Nat)
    (fBounds : FloatLib.Numerics.Interval ℚ → FloatLib.Numerics.Interval ℚ)
    (fallback : SInterval) (I : SInterval) : SInterval :=
  if I.isEmpty then empty
  else
    match I with
    | ⟨.finite a, .finite b⟩ => ofRatInterval p (fBounds (toRatInterval p a b))
    | _ => fallback

theorem mem_liftRatTotal {p : Nat} {f : ℝ → ℝ}
    {fBounds : FloatLib.Numerics.Interval ℚ → FloatLib.Numerics.Interval ℚ}
    {fallback I : SInterval} {x : ℝ} (hx : mem p x I)
    (hfin : ∀ J : FloatLib.Numerics.Interval ℚ, J.ContainsReal some x →
      (fBounds J).ContainsReal some (f x))
    (hfb : mem p (f x) fallback) :
    mem p (f x) (liftRatTotal p fBounds fallback I) := by
  unfold liftRatTotal
  by_cases hemp : I.isEmpty = true
  · exact False.elim (not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i a b
    exact mem_ofRatInterval (hfin (toRatInterval p a b) (toRatInterval_containsReal hx))
  · exact hfb

/-- Lift a partial rational-interval enclosure (`Option`) to `SInterval` with `fallback`. -/
def liftRatPartial (p : Nat)
    (fBounds : FloatLib.Numerics.Interval ℚ → Option (FloatLib.Numerics.Interval ℚ))
    (fallback : SInterval) (I : SInterval) : SInterval :=
  if I.isEmpty then empty
  else
    match I with
    | ⟨.finite a, .finite b⟩ =>
        match fBounds (toRatInterval p a b) with
        | some K => ofRatInterval p K
        | none => fallback
    | _ => fallback

theorem mem_liftRatPartial {p : Nat} {f : ℝ → ℝ}
    {fBounds : FloatLib.Numerics.Interval ℚ → Option (FloatLib.Numerics.Interval ℚ)}
    {fallback I : SInterval} {x : ℝ} (hx : mem p x I)
    (hfin : ∀ (J K : FloatLib.Numerics.Interval ℚ), fBounds J = some K →
      J.ContainsReal some x → K.ContainsReal some (f x))
    (hfb : mem p (f x) fallback) :
    mem p (f x) (liftRatPartial p fBounds fallback I) := by
  unfold liftRatPartial
  by_cases hemp : I.isEmpty = true
  · exact False.elim (not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i a b
    match h : fBounds (toRatInterval p a b) with
    | some K => exact mem_ofRatInterval (hfin (toRatInterval p a b) K h (toRatInterval_containsReal hx))
    | none => exact hfb
  · exact hfb

/-- Lift a monotone total rational-interval enclosure to `SInterval` with global bounds
    `[loBound, hiBound]`, preserving sharp ray bounds on `[a, +∞)` and `(-∞, b]`. -/
def liftRatMono (p : Nat)
    (fBounds : FloatLib.Numerics.Interval ℚ → FloatLib.Numerics.Interval ℚ)
    (loBound hiBound : EBound) (I : SInterval) : SInterval :=
  if I.isEmpty then empty
  else
    match I with
    | ⟨.finite a, .finite b⟩ => ofRatInterval p (fBounds (toRatInterval p a b))
    | ⟨.finite a, .posInf⟩ =>
        let J := fBounds (toRatInterval p a a)
        ⟨.finite (BinaryGrid.enclose p J.lo).lo, hiBound⟩
    | ⟨.negInf, .finite b⟩ =>
        let J := fBounds (toRatInterval p b b)
        ⟨loBound, .finite (BinaryGrid.enclose p J.hi).hi⟩
    | _ => ⟨loBound, hiBound⟩

theorem mem_liftRatMono {p : Nat} {f : ℝ → ℝ}
    {fBounds : FloatLib.Numerics.Interval ℚ → FloatLib.Numerics.Interval ℚ}
    {loBound hiBound : EBound} {I : SInterval} {x : ℝ} (hx : mem p x I)
    (hmono : Monotone f)
    (hfin : ∀ (J : FloatLib.Numerics.Interval ℚ) (y : ℝ), J.ContainsReal some y →
      (fBounds J).ContainsReal some (f y))
    (hrange : mem p (f x) ⟨loBound, hiBound⟩) :
    mem p (f x) (liftRatMono p fBounds loBound hiBound I) := by
  unfold liftRatMono
  by_cases hemp : I.isEmpty = true
  · exact False.elim (not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i a b
    exact mem_ofRatInterval (hfin (toRatInterval p a b) x (toRatInterval_containsReal hx))
  · rename_i a
    have hax : (BinaryGrid.toRat p a : ℝ) ≤ x := by
      have := hx.1; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
    have hfa := (containsReal_some_iff _ _).1
      (hfin (toRatInterval p a a) _ (toRatInterval_self_containsReal p a))
    have hlo := (BinaryGrid.containsReal_iff p _ _).1
      (BinaryGrid.containsReal_enclose p (fBounds (toRatInterval p a a)).lo)
    refine ⟨?_, hrange.2⟩
    simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
    exact hlo.1.trans (hfa.1.trans (hmono hax))
  · rename_i b
    have hxb : x ≤ (BinaryGrid.toRat p b : ℝ) := by
      have := hx.2; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
    have hfb := (containsReal_some_iff _ _).1
      (hfin (toRatInterval p b b) _ (toRatInterval_self_containsReal p b))
    have hhi := (BinaryGrid.containsReal_iff p _ _).1
      (BinaryGrid.containsReal_enclose p (fBounds (toRatInterval p b b)).hi)
    refine ⟨hrange.1, ?_⟩
    simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
    exact ((hmono hxb).trans hfb.2).trans hhi.2
  · exact hrange

/-- Interval `exp` preserving sharp ray bounds on `(-∞, b]` and `[a, +∞)`. -/
def exp (p terms : Nat) (I : SInterval) : SInterval :=
  if I.isEmpty then empty
  else
    match I with
    | ⟨.finite a, .finite b⟩ =>
        ofRatInterval p (expBounds (toRatInterval p a b) terms)
    | ⟨.negInf, .finite b⟩ =>
        let J := Enclosure.exp (BinaryGrid.toRat p b) terms
        ⟨.finite 0, .finite (BinaryGrid.enclose p J.hi).hi⟩
    | ⟨.finite a, .posInf⟩ =>
        let J := Enclosure.exp (BinaryGrid.toRat p a) terms
        let lo : ℚ := Max.max 0 J.lo
        ⟨.finite (BinaryGrid.enclose p lo).lo, .posInf⟩
    | _ => nonnegRay

theorem mem_exp {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.exp x) (exp p terms I) := by
  unfold exp
  by_cases hemp : I.isEmpty = true
  · exact False.elim (not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i a b
    exact mem_ofRatInterval (containsReal_expBounds (toRatInterval p a b) terms
      (toRatInterval_containsReal hx))
  · rename_i b
    have hxb : x ≤ (BinaryGrid.toRat p b : ℝ) := by
      have := hx.2; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
    have hexp := Enclosure.contains_exp (BinaryGrid.toRat p b) terms
    have hhi := (BinaryGrid.containsReal_iff p _ _).1
      (BinaryGrid.containsReal_enclose p (Enclosure.exp (BinaryGrid.toRat p b) terms).hi)
    refine ⟨?_, ?_⟩
    · simp only [EBound.toEReal_finite, BinaryGrid.value_zero]
      exact_mod_cast (Real.exp_pos x).le
    · simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
      exact (Real.exp_le_exp.mpr hxb).trans (hexp.2.trans hhi.2)
  · rename_i a
    have hax : (BinaryGrid.toRat p a : ℝ) ≤ x := by
      have := hx.1; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
    have hexp := Enclosure.contains_exp (BinaryGrid.toRat p a) terms
    have hlo := (BinaryGrid.containsReal_iff p _ _).1
      (BinaryGrid.containsReal_enclose p (Max.max (0 : ℚ) (Enclosure.exp (BinaryGrid.toRat p a) terms).lo))
    refine ⟨?_, by simp⟩
    simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
    have hmax : ((Max.max (0 : ℚ) (Enclosure.exp (BinaryGrid.toRat p a) terms).lo : ℚ) : ℝ) ≤
        Real.exp (BinaryGrid.toRat p a : ℝ) := by
      rw [Rat.cast_max, Rat.cast_zero]
      exact max_le (Real.exp_pos _).le hexp.1
    exact hlo.1.trans (hmax.trans (Real.exp_le_exp.mpr hax))
  · refine ⟨?_, by simp [nonnegRay]⟩
    simp only [nonnegRay, EBound.toEReal_finite, BinaryGrid.value_zero]
    exact_mod_cast (Real.exp_pos x).le

/-- Interval `log` preserving sharp ray bounds on `[a, +∞)` for `a > 0`. -/
def log (p terms : Nat) (I : SInterval) : SInterval :=
  if I.isEmpty then empty
  else
    match I with
    | ⟨.finite a, .finite b⟩ =>
        match logBounds? (toRatInterval p a b) terms with
        | some K => ofRatInterval p K
        | none => realLine
    | ⟨.finite a, .posInf⟩ =>
        if 0 < a then
          let J := Enclosure.log (BinaryGrid.toRat p a) terms
          ⟨.finite (BinaryGrid.enclose p J.lo).lo, .posInf⟩
        else realLine
    | _ => realLine

theorem mem_log {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.log x) (log p terms I) := by
  unfold log
  by_cases hemp : I.isEmpty = true
  · exact False.elim (not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i a b
    match hlog : logBounds? (toRatInterval p a b) terms with
    | some K =>
        exact mem_ofRatInterval (containsReal_logBounds? hlog (toRatInterval_containsReal hx))
    | none => exact mem_realLine p (Real.log x)
  · rename_i a
    by_cases ha : 0 < a
    · simp only [ha, ↓reduceIte]
      have hax : (BinaryGrid.toRat p a : ℝ) ≤ x := by
        have := hx.1; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
      have haq : (0 : ℚ) < BinaryGrid.toRat p a := by
        have hpos : (0 : ℝ) < BinaryGrid.value p a := by
          simpa [BinaryGrid.value_zero] using (BinaryGrid.value_lt_value_iff p 0 a).2 ha
        rw [← BinaryGrid.cast_toRat] at hpos
        exact_mod_cast hpos
      have har : (0 : ℝ) < (BinaryGrid.toRat p a : ℝ) := by exact_mod_cast haq
      have hlog := Enclosure.contains_log (BinaryGrid.toRat p a) terms haq
      have hlo := (BinaryGrid.containsReal_iff p _ _).1
        (BinaryGrid.containsReal_enclose p (Enclosure.log (BinaryGrid.toRat p a) terms).lo)
      refine ⟨?_, by simp⟩
      simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
      exact hlo.1.trans (hlog.1.trans (Real.log_le_log har hax))
    · simp only [ha, ↓reduceIte]
      exact mem_realLine p (Real.log x)
  · exact mem_realLine p (Real.log x)

/-- Upper-bounded `sqrt` enclosure for `x ≤ b`: `[0, √b]` when `b ≥ 0`, else `[0, 0]`. -/
def sqrtUpperRay (p : Nat) (b : Int) : SInterval :=
  if 0 ≤ b then
    let hi := (sqrtPointBounds (BinaryGrid.toRat p b) p).hi
    ⟨.finite 0, .finite (BinaryGrid.enclose p hi).hi⟩
  else zero

private theorem mem_sqrtUpperRay {p : Nat} {b : Int} {x : ℝ}
    (hxb : x ≤ BinaryGrid.value p b) : mem p (Real.sqrt x) (sqrtUpperRay p b) := by
  unfold sqrtUpperRay
  by_cases hb : 0 ≤ b
  · simp only [hb, ↓reduceIte]
    have hxb' : x ≤ (BinaryGrid.toRat p b : ℝ) := by rwa [BinaryGrid.cast_toRat]
    have hbq : (0 : ℚ) ≤ BinaryGrid.toRat p b := by
      have hnn : (0 : ℝ) ≤ BinaryGrid.value p b := by
        simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 b).2 hb
      rw [← BinaryGrid.cast_toRat] at hnn
      exact_mod_cast hnn
    have hpt := (containsReal_some_iff _ _).1 (containsReal_sqrtPointBounds (BinaryGrid.toRat p b) p hbq)
    have hhi := (BinaryGrid.containsReal_iff p _ _).1
      (BinaryGrid.containsReal_enclose p (sqrtPointBounds (BinaryGrid.toRat p b) p).hi)
    refine ⟨?_, ?_⟩
    · simp only [EBound.toEReal_finite, BinaryGrid.value_zero]
      exact_mod_cast Real.sqrt_nonneg x
    · simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
      exact (Real.sqrt_le_sqrt hxb').trans (hpt.2.trans hhi.2)
  · simp only [hb, ↓reduceIte]
    have hb0 : BinaryGrid.value p b ≤ 0 := by
      simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p b 0).2 (by omega)
    rw [mem_zero_iff, Real.sqrt_eq_zero_of_nonpos (hxb.trans hb0)]

/-- Interval `sqrt`, always bounded below by `0` since `Real.sqrt x ≥ 0` on all of `ℝ`. -/
def sqrt (p : Nat) (I : SInterval) : SInterval :=
  if I.isEmpty then empty
  else
    match I with
    | ⟨.finite a, .finite b⟩ =>
        match sqrtBounds? (toRatInterval p a b) p with
        | some K => ofRatInterval p K
        | none => sqrtUpperRay p b
    | ⟨.finite a, .posInf⟩ =>
        if 0 ≤ a then
          let lo := (sqrtPointBounds (BinaryGrid.toRat p a) p).lo
          ⟨.finite (BinaryGrid.enclose p lo).lo, .posInf⟩
        else nonnegRay
    | ⟨.negInf, .finite b⟩ => sqrtUpperRay p b
    | _ => nonnegRay

theorem mem_sqrt {p : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.sqrt x) (sqrt p I) := by
  unfold sqrt
  by_cases hemp : I.isEmpty = true
  · exact False.elim (not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i a b
    match hsq : sqrtBounds? (toRatInterval p a b) p with
    | some K =>
        exact mem_ofRatInterval (containsReal_sqrtBounds? hsq (toRatInterval_containsReal hx))
    | none =>
        have hxb : x ≤ BinaryGrid.value p b := by simpa using hx.2
        exact mem_sqrtUpperRay hxb
  · rename_i a
    by_cases ha : 0 ≤ a
    · simp only [ha, ↓reduceIte]
      have hax : (BinaryGrid.toRat p a : ℝ) ≤ x := by
        have := hx.1; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
      have haq : (0 : ℚ) ≤ BinaryGrid.toRat p a := by
        have hnn : (0 : ℝ) ≤ BinaryGrid.value p a := by
          simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 a).2 ha
        rw [← BinaryGrid.cast_toRat] at hnn
        exact_mod_cast hnn
      have hpt := (containsReal_some_iff _ _).1 (containsReal_sqrtPointBounds (BinaryGrid.toRat p a) p haq)
      have hlo := (BinaryGrid.containsReal_iff p _ _).1
        (BinaryGrid.containsReal_enclose p (sqrtPointBounds (BinaryGrid.toRat p a) p).lo)
      refine ⟨?_, by simp⟩
      simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
      exact hlo.1.trans (hpt.1.trans (Real.sqrt_le_sqrt hax))
    · simp only [ha, ↓reduceIte]
      refine ⟨?_, by simp [nonnegRay]⟩
      simp only [nonnegRay, EBound.toEReal_finite, BinaryGrid.value_zero]
      exact_mod_cast Real.sqrt_nonneg x
  · rename_i b
    have hxb : x ≤ BinaryGrid.value p b := by simpa using hx.2
    exact mem_sqrtUpperRay hxb
  · refine ⟨?_, by simp [nonnegRay]⟩
    simp only [nonnegRay, EBound.toEReal_finite, BinaryGrid.value_zero]
    exact_mod_cast Real.sqrt_nonneg x

/-- Interval `[-1, 1]` at precision `p`. -/
def unitSym (p : Nat) : SInterval :=
  ⟨.finite (-BinaryGrid.scale p), .finite (BinaryGrid.scale p)⟩

theorem mem_unitSym {p : Nat} {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : mem p x (unitSym p) := by
  simp only [mem, unitSym, EBound.toEReal_finite, BinaryGrid.value_neg, BinaryGrid.value_scale]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Interval `sin`, always bounded in `[-1, 1]`. -/
def sin (p terms : Nat) (I : SInterval) : SInterval :=
  liftRatTotal p (fun J => sinBounds J terms) (unitSym p) I

theorem mem_sin {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.sin x) (sin p terms I) :=
  mem_liftRatTotal hx (fun J hJ => containsReal_sinBounds J terms hJ)
    (mem_unitSym (Real.neg_one_le_sin x) (Real.sin_le_one x))

/-- Interval `cos`, always bounded in `[-1, 1]`. -/
def cos (p terms : Nat) (I : SInterval) : SInterval :=
  liftRatTotal p (fun J => cosBounds J terms) (unitSym p) I

theorem mem_cos {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.cos x) (cos p terms I) :=
  mem_liftRatTotal hx (fun J hJ => containsReal_cosBounds J terms hJ)
    (mem_unitSym (Real.neg_one_le_cos x) (Real.cos_le_one x))

/-- Interval `tan`. -/
def tan (p terms : Nat) (I : SInterval) : SInterval :=
  liftRatPartial p (fun J => tanBounds? J terms) realLine I

theorem mem_tan {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.tan x) (tan p terms I) :=
  mem_liftRatPartial hx (fun _ _ ht hJ => containsReal_tanBounds? ht hJ)
    (mem_realLine p (Real.tan x))

/-- Interval `atan`, preserving sharp ray bounds and global `[-π/2, π/2]` range. -/
def atan (p terms : Nat) (I : SInterval) : SInterval :=
  let q := Enclosure.piQuarter terms
  let hi := (BinaryGrid.enclose p (2 * q.hi)).hi
  let lo := (BinaryGrid.enclose p (-(2 * q.hi))).lo
  liftRatMono p (fun J => atanBounds J terms) (.finite lo) (.finite hi) I

theorem mem_atan {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.arctan x) (atan p terms I) :=
  mem_liftRatMono hx Real.arctan_strictMono.monotone
    (fun J _ hJ => containsReal_atanBounds J terms hJ) (by
      have hpi := Enclosure.contains_piQuarter terms
      have h1 := Real.neg_pi_div_two_lt_arctan x
      have h2 := Real.arctan_lt_pi_div_two x
      have hlo := (BinaryGrid.containsReal_iff p _ _).1
        (BinaryGrid.containsReal_enclose p (-(2 * (Enclosure.piQuarter terms).hi)))
      have hhi := (BinaryGrid.containsReal_iff p _ _).1
        (BinaryGrid.containsReal_enclose p (2 * (Enclosure.piQuarter terms).hi))
      refine ⟨?_, ?_⟩
      · simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
        push_cast at hlo; linarith [hlo.1, hpi.2, h1]
      · simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
        push_cast at hhi; linarith [hhi.2, hpi.2, h2])

/-- Interval `asin`, globally bounded in `[-π/2, π/2]`. -/
def asin (p terms : Nat) (I : SInterval) : SInterval :=
  let q := Enclosure.piQuarter terms
  liftRatPartial p (fun J => asinBounds? J terms p) (ofRatInterval p ⟨-(2 * q.hi), 2 * q.hi⟩) I

theorem mem_asin {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.arcsin x) (asin p terms I) :=
  mem_liftRatPartial hx (fun _ _ ha hJ => containsReal_asinBounds? ha hJ) (by
    apply mem_ofRatInterval
    rw [containsReal_some_iff]
    have hpi := Enclosure.contains_piQuarter terms
    have h1 := Real.neg_pi_div_two_le_arcsin x
    have h2 := Real.arcsin_le_pi_div_two x
    push_cast
    constructor <;> linarith [hpi.2, h1, h2])

/-- Interval `acos`, globally bounded in `[0, π]`. -/
def acos (p terms : Nat) (I : SInterval) : SInterval :=
  let q := Enclosure.piQuarter terms
  liftRatPartial p (fun J => acosBounds? J terms p) (ofRatInterval p ⟨0, 4 * q.hi⟩) I

theorem mem_acos {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.arccos x) (acos p terms I) :=
  mem_liftRatPartial hx (fun _ _ ha hJ => containsReal_acosBounds? ha hJ) (by
    apply mem_ofRatInterval
    rw [containsReal_some_iff]
    have hpi := Enclosure.contains_piQuarter terms
    have h1 := Real.arccos_nonneg x
    have h2 := Real.arccos_le_pi x
    push_cast
    constructor <;> linarith [hpi.2, h1, h2])

/-- Interval `sinh`, preserving sharp monotone ray bounds. -/
def sinh (p terms : Nat) (I : SInterval) : SInterval :=
  liftRatMono p (fun J => sinhBounds J terms) .negInf .posInf I

theorem mem_sinh {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.sinh x) (sinh p terms I) :=
  mem_liftRatMono hx (fun _ _ h => Real.sinh_le_sinh.mpr h)
    (fun J _ hJ => containsReal_sinhBounds J terms hJ) (mem_realLine p (Real.sinh x))

/-- Interval `cosh`, always `≥ 1` and preserving sharp sign-definite ray bounds. -/
def cosh (p terms : Nat) (I : SInterval) : SInterval :=
  if I.isEmpty then empty
  else
    match I with
    | ⟨.finite a, .finite b⟩ => ofRatInterval p (coshBounds (toRatInterval p a b) terms)
    | ⟨.finite a, .posInf⟩ =>
        if Int.ble' 0 a then
          let J := coshBounds (toRatInterval p a a) terms
          let lo : ℚ := Max.max 1 J.lo
          ⟨.finite (BinaryGrid.enclose p lo).lo, .posInf⟩
        else ⟨.finite (BinaryGrid.scale p), .posInf⟩
    | ⟨.negInf, .finite b⟩ =>
        if Int.ble' b 0 then
          let J := coshBounds (toRatInterval p b b) terms
          let lo : ℚ := Max.max 1 J.lo
          ⟨.finite (BinaryGrid.enclose p lo).lo, .posInf⟩
        else ⟨.finite (BinaryGrid.scale p), .posInf⟩
    | _ => ⟨.finite (BinaryGrid.scale p), .posInf⟩

theorem mem_cosh {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.cosh x) (cosh p terms I) := by
  unfold cosh
  by_cases hemp : I.isEmpty = true
  · exact False.elim (not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  have hge1 : mem p (Real.cosh x) ⟨.finite (BinaryGrid.scale p), .posInf⟩ := by
    refine ⟨?_, by simp⟩
    simp only [EBound.toEReal_finite, BinaryGrid.value_scale]
    exact_mod_cast Real.one_le_cosh x
  split
  · rename_i a b
    exact mem_ofRatInterval (containsReal_coshBounds (toRatInterval p a b) terms
      (toRatInterval_containsReal hx))
  · rename_i a
    by_cases ha : Int.ble' 0 a = true
    · simp only [ha, ↓reduceIte]
      have ha0 : (0 : ℝ) ≤ (BinaryGrid.toRat p a : ℝ) := by
        rw [Int.ble'_eq_true] at ha
        have := (BinaryGrid.value_le_value_iff p 0 a).2 ha
        simpa [BinaryGrid.value_zero, BinaryGrid.cast_toRat] using this
      have hax : (BinaryGrid.toRat p a : ℝ) ≤ x := by
        have := hx.1; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
      have hcosh_a := (containsReal_some_iff _ _).1 (containsReal_coshBounds (toRatInterval p a a) terms
        (toRatInterval_self_containsReal p a))
      have hlo := (BinaryGrid.containsReal_iff p _ _).1
        (BinaryGrid.containsReal_enclose p (Max.max (1 : ℚ) (coshBounds (toRatInterval p a a) terms).lo))
      refine ⟨?_, by simp⟩
      simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
      have hmax : ((Max.max (1 : ℚ) (coshBounds (toRatInterval p a a) terms).lo : ℚ) : ℝ) ≤
          Real.cosh (BinaryGrid.toRat p a : ℝ) := by
        rw [Rat.cast_max, Rat.cast_one]
        exact max_le (Real.one_le_cosh _) hcosh_a.1
      have hmono : Real.cosh (BinaryGrid.toRat p a : ℝ) ≤ Real.cosh x := by
        rw [Real.cosh_le_cosh, abs_of_nonneg ha0, abs_of_nonneg (ha0.trans hax)]
        exact hax
      exact hlo.1.trans (hmax.trans hmono)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact hge1
  · rename_i b
    by_cases hb : Int.ble' b 0 = true
    · simp only [hb, ↓reduceIte]
      have hb0 : (BinaryGrid.toRat p b : ℝ) ≤ 0 := by
        rw [Int.ble'_eq_true] at hb
        have := (BinaryGrid.value_le_value_iff p b 0).2 hb
        simpa [BinaryGrid.value_zero, BinaryGrid.cast_toRat] using this
      have hxb : x ≤ (BinaryGrid.toRat p b : ℝ) := by
        have := hx.2; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
      have hcosh_b := (containsReal_some_iff _ _).1 (containsReal_coshBounds (toRatInterval p b b) terms
        (toRatInterval_self_containsReal p b))
      have hlo := (BinaryGrid.containsReal_iff p _ _).1
        (BinaryGrid.containsReal_enclose p (Max.max (1 : ℚ) (coshBounds (toRatInterval p b b) terms).lo))
      refine ⟨?_, by simp⟩
      simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
      have hmax : ((Max.max (1 : ℚ) (coshBounds (toRatInterval p b b) terms).lo : ℚ) : ℝ) ≤
          Real.cosh (BinaryGrid.toRat p b : ℝ) := by
        rw [Rat.cast_max, Rat.cast_one]
        exact max_le (Real.one_le_cosh _) hcosh_b.1
      have hmono : Real.cosh (BinaryGrid.toRat p b : ℝ) ≤ Real.cosh x := by
        rw [Real.cosh_le_cosh, abs_of_nonpos hb0, abs_of_nonpos (hxb.trans hb0)]
        exact neg_le_neg hxb
      exact hlo.1.trans (hmax.trans hmono)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact hge1
  · exact hge1

/-- Interval `tanh`, always bounded in `[-1, 1]` and preserving sharp ray bounds. -/
def tanh (p terms : Nat) (I : SInterval) : SInterval :=
  liftRatMono p (fun J => tanhBounds J terms)
    (.finite (-BinaryGrid.scale p)) (.finite (BinaryGrid.scale p)) I

private theorem abs_tanh_le_one (x : ℝ) : -1 ≤ Real.tanh x ∧ Real.tanh x ≤ 1 := by
  rw [Real.tanh_eq]
  have hpos : 0 < Real.exp x + Real.exp (-x) := by positivity
  constructor
  · rw [le_div_iff₀ hpos]; linarith [Real.exp_pos x, Real.exp_pos (-x)]
  · rw [div_le_iff₀ hpos]; linarith [Real.exp_pos x, Real.exp_pos (-x)]

private theorem tanh_mono : Monotone Real.tanh := by
  intro x y hxy
  rw [Real.tanh_eq, Real.tanh_eq]
  have hxpos : 0 < Real.exp x + Real.exp (-x) := by positivity
  have hypos : 0 < Real.exp y + Real.exp (-y) := by positivity
  rw [div_le_div_iff₀ hxpos hypos]
  have h1 : Real.exp (x - y) ≤ Real.exp (y - x) := Real.exp_le_exp.mpr (by linarith)
  have hmul : (Real.exp x - Real.exp (-x)) * (Real.exp y + Real.exp (-y)) -
      (Real.exp y - Real.exp (-y)) * (Real.exp x + Real.exp (-x)) =
      2 * (Real.exp (x - y) - Real.exp (y - x)) := by
    rw [Real.exp_sub, Real.exp_sub]
    have hex : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hey : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
    rw [Real.exp_neg, Real.exp_neg]
    field_simp [hex, hey]
    ring
  linarith

theorem mem_tanh {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.tanh x) (tanh p terms I) :=
  mem_liftRatMono hx tanh_mono
    (fun J _ hJ => containsReal_tanhBounds J terms hJ)
    (mem_unitSym (abs_tanh_le_one x).1 (abs_tanh_le_one x).2)

/-- Interval `asinh`, preserving sharp monotone ray bounds. -/
def asinh (p terms : Nat) (I : SInterval) : SInterval :=
  if I.isEmpty then empty
  else
    match I with
    | ⟨.finite a, .finite b⟩ =>
        match asinhBounds? (toRatInterval p a b) terms p with
        | some K => ofRatInterval p K
        | none => realLine
    | ⟨.finite a, .posInf⟩ =>
        match asinhBounds? (toRatInterval p a a) terms p with
        | some K => ⟨.finite (BinaryGrid.enclose p K.lo).lo, .posInf⟩
        | none => realLine
    | ⟨.negInf, .finite b⟩ =>
        match asinhBounds? (toRatInterval p b b) terms p with
        | some K => ⟨.negInf, .finite (BinaryGrid.enclose p K.hi).hi⟩
        | none => realLine
    | _ => realLine

theorem mem_asinh {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.arsinh x) (asinh p terms I) := by
  unfold asinh
  by_cases hemp : I.isEmpty = true
  · exact False.elim (not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i a b
    match ha : asinhBounds? (toRatInterval p a b) terms p with
    | some K => exact mem_ofRatInterval (containsReal_asinhBounds? ha (toRatInterval_containsReal hx))
    | none => exact mem_realLine p (Real.arsinh x)
  · rename_i a
    match ha : asinhBounds? (toRatInterval p a a) terms p with
    | some K =>
        have hax : (BinaryGrid.toRat p a : ℝ) ≤ x := by
          have := hx.1; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
        have hK := (containsReal_some_iff _ _).1 (containsReal_asinhBounds? ha
          (toRatInterval_self_containsReal p a))
        have hlo := (BinaryGrid.containsReal_iff p _ _).1 (BinaryGrid.containsReal_enclose p K.lo)
        refine ⟨?_, by simp⟩
        simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
        exact hlo.1.trans (hK.1.trans (Real.arsinh_strictMono.monotone hax))
    | none => exact mem_realLine p (Real.arsinh x)
  · rename_i b
    match hb : asinhBounds? (toRatInterval p b b) terms p with
    | some K =>
        have hxb : x ≤ (BinaryGrid.toRat p b : ℝ) := by
          have := hx.2; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
        have hK := (containsReal_some_iff _ _).1 (containsReal_asinhBounds? hb
          (toRatInterval_self_containsReal p b))
        have hhi := (BinaryGrid.containsReal_iff p _ _).1 (BinaryGrid.containsReal_enclose p K.hi)
        refine ⟨by simp, ?_⟩
        simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
        exact ((Real.arsinh_strictMono.monotone hxb).trans hK.2).trans hhi.2
    | none => exact mem_realLine p (Real.arsinh x)
  · exact mem_realLine p (Real.arsinh x)

/-- Interval `acosh`, preserving sharp ray bounds on `[a, +∞)` for `a ≥ 1`. -/
def acosh (p terms : Nat) (I : SInterval) : SInterval :=
  if I.isEmpty then empty
  else
    match I with
    | ⟨.finite a, .finite b⟩ =>
        match acoshBounds? (toRatInterval p a b) terms p with
        | some K => ofRatInterval p K
        | none =>
            if Int.ble' (BinaryGrid.scale p) a then nonnegRay else realLine
    | ⟨.finite a, .posInf⟩ =>
        if Int.ble' (BinaryGrid.scale p) a then
          match acoshBounds? (toRatInterval p a a) terms p with
          | some K =>
              let lo : ℚ := Max.max 0 K.lo
              ⟨.finite (BinaryGrid.enclose p lo).lo, .posInf⟩
          | none => nonnegRay
        else realLine
    | _ => realLine

private theorem arcosh_mono_on_ge_one {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.arcosh x ≤ Real.arcosh y := by
  have hy : 1 ≤ y := hx.trans hxy
  have h1 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have h2 : x ^ 2 - 1 ≤ y ^ 2 - 1 := by nlinarith
  have hsqrt : Real.sqrt (x ^ 2 - 1) ≤ Real.sqrt (y ^ 2 - 1) := Real.sqrt_le_sqrt h2
  have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  exact Real.log_le_log hpos (by linarith)

theorem mem_acosh {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.arcosh x) (acosh p terms I) := by
  unfold acosh
  by_cases hemp : I.isEmpty = true
  · exact False.elim (not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i a b
    match ha : acoshBounds? (toRatInterval p a b) terms p with
    | some K => exact mem_ofRatInterval (containsReal_acoshBounds? ha (toRatInterval_containsReal hx))
    | none =>
        by_cases h1 : Int.ble' (BinaryGrid.scale p) a = true
        · simp only [h1, ↓reduceIte]
          have hax : (1 : ℝ) ≤ x := by
            rw [Int.ble'_eq_true] at h1
            have h1a : (1 : ℝ) ≤ BinaryGrid.value p a := by
              simpa [BinaryGrid.value_scale] using (BinaryGrid.value_le_value_iff p (BinaryGrid.scale p) a).2 h1
            have := hx.1; simp at this; exact h1a.trans this
          refine ⟨?_, by simp [nonnegRay]⟩
          simp only [nonnegRay, EBound.toEReal_finite, BinaryGrid.value_zero]
          exact_mod_cast Real.arcosh_nonneg hax
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          exact mem_realLine p (Real.arcosh x)
  · rename_i a
    by_cases h1 : Int.ble' (BinaryGrid.scale p) a = true
    · simp only [h1, ↓reduceIte]
      have ha1 : (1 : ℝ) ≤ (BinaryGrid.toRat p a : ℝ) := by
        rw [Int.ble'_eq_true] at h1
        have := (BinaryGrid.value_le_value_iff p (BinaryGrid.scale p) a).2 h1
        simpa [BinaryGrid.value_scale, BinaryGrid.cast_toRat] using this
      have hax : (BinaryGrid.toRat p a : ℝ) ≤ x := by
        have := hx.1; simp [BinaryGrid.cast_toRat] at this ⊢; exact this
      match ha : acoshBounds? (toRatInterval p a a) terms p with
      | some K =>
          have hK := (containsReal_some_iff _ _).1 (containsReal_acoshBounds? ha
            (toRatInterval_self_containsReal p a))
          have hlo := (BinaryGrid.containsReal_iff p _ _).1
            (BinaryGrid.containsReal_enclose p (Max.max (0 : ℚ) K.lo))
          refine ⟨?_, by simp⟩
          simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
          have hmax : ((Max.max (0 : ℚ) K.lo : ℚ) : ℝ) ≤ Real.arcosh (BinaryGrid.toRat p a : ℝ) := by
            rw [Rat.cast_max, Rat.cast_zero]
            exact max_le (Real.arcosh_nonneg ha1) hK.1
          exact hlo.1.trans (hmax.trans (arcosh_mono_on_ge_one ha1 hax))
      | none =>
          refine ⟨?_, by simp [nonnegRay]⟩
          simp only [nonnegRay, EBound.toEReal_finite, BinaryGrid.value_zero]
          exact_mod_cast Real.arcosh_nonneg (ha1.trans hax)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact mem_realLine p (Real.arcosh x)
  · exact mem_realLine p (Real.arcosh x)

/-- Interval `atanh`. -/
def atanh (p terms : Nat) (I : SInterval) : SInterval :=
  liftRatPartial p (fun J => atanhBounds? J terms) realLine I

theorem mem_atanh {p terms : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (Real.artanh x) (atanh p terms I) :=
  mem_liftRatPartial hx (fun _ _ ha hJ => containsReal_atanhBounds? ha hJ)
    (mem_realLine p (Real.artanh x))

end Smooth.SInterval
