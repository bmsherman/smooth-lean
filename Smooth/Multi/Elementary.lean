module

public import Smooth.Multi.Box
public import Smooth.Interval.Elementary

@[expose] public section

/-!
# Elementary Box Checks (`Smooth.Multi.Elementary`)

`FExpr` extends box expressions with powers, division, `sin`, `cos`, and `exp`. Its enclosures use
the repository's verified `SInterval` functions, and `posF` splits along the widest axis until
every cell is certified positive. Division follows Lean's convention `x / 0 = 0`.

`MExpr` is the polynomial fragment of `FExpr`. `MExpr.toF` embeds it, and `FExpr.toPoly?` recovers
the polynomial when an expression uses only `+`, `-`, `*`, natural powers, and division by a
rational constant, so polynomial checks can take an `FExpr`.
-/

namespace Smooth.Multi

open Smooth Smooth.SInterval

/-- Elementary expressions in `n` variables. -/
inductive FExpr (n : ℕ) where
  | const (q : ℚ)
  | var (i : Fin n)
  | neg (a : FExpr n)
  | add (a b : FExpr n)
  | sub (a b : FExpr n)
  | mul (a b : FExpr n)
  | div (a b : FExpr n)
  | pow (a : FExpr n) (k : ℕ)
  | sin (a : FExpr n)
  | cos (a : FExpr n)
  | exp (a : FExpr n)

namespace FExpr

variable {n : ℕ}

/-- Real denotation. -/
noncomputable def denote : FExpr n → (Fin n → ℝ) → ℝ
  | .const q, _ => q
  | .var i, x => x i
  | .neg a, x => -a.denote x
  | .add a b, x => a.denote x + b.denote x
  | .sub a b, x => a.denote x - b.denote x
  | .mul a b, x => a.denote x * b.denote x
  | .div a b, x => a.denote x / b.denote x
  | .pow a k, x => a.denote x ^ k
  | .sin a, x => Real.sin (a.denote x)
  | .cos a, x => Real.cos (a.denote x)
  | .exp a, x => Real.exp (a.denote x)

/-- Interval power by repeated multiplication. -/
def powI (p : ℕ) (I : SInterval) : ℕ → SInterval
  | 0 => SInterval.ofRat p 1
  | 1 => I
  | k + 2 => SInterval.mul p (powI p I (k + 1)) I

theorem mem_powI {p : ℕ} {I : SInterval} {v : ℝ} (h : SInterval.mem p v I) (k : ℕ) :
    SInterval.mem p (v ^ k) (powI p I k) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [powI] using SInterval.mem_ofRat p 1
  | one => simpa [powI] using h
  | more k _ ih =>
      have := SInterval.mem_mul ih h
      simpa [powI, pow_succ] using this

/-- Natural interval extension. -/
def eval (p terms : ℕ) (B : Fin n → SInterval) : FExpr n → SInterval
  | .const q => SInterval.ofRat p q
  | .var i => B i
  | .neg a => SInterval.neg (a.eval p terms B)
  | .add a b => SInterval.add (a.eval p terms B) (b.eval p terms B)
  | .sub a b => SInterval.sub (a.eval p terms B) (b.eval p terms B)
  | .mul a b => SInterval.mul p (a.eval p terms B) (b.eval p terms B)
  | .div a b => SInterval.div p (a.eval p terms B) (b.eval p terms B)
  | .pow a k => powI p (a.eval p terms B) k
  | .sin a => SInterval.sin p terms (a.eval p terms B)
  | .cos a => SInterval.cos p terms (a.eval p terms B)
  | .exp a => SInterval.exp p terms (a.eval p terms B)

theorem eval_sound (e : FExpr n) {p terms : ℕ} {B : Fin n → SInterval} {x : Fin n → ℝ}
    (hx : ∀ i, SInterval.mem p (x i) (B i)) : SInterval.mem p (e.denote x) (e.eval p terms B) := by
  induction e with
  | const q => exact SInterval.mem_ofRat p q
  | var i => exact hx i
  | neg a ih => exact SInterval.mem_neg ih
  | add a b iha ihb => exact SInterval.mem_add iha ihb
  | sub a b iha ihb => exact SInterval.mem_sub iha ihb
  | mul a b iha ihb => exact SInterval.mem_mul iha ihb
  | div a b iha ihb => exact SInterval.mem_div iha ihb
  | pow a k ih => exact mem_powI ih k
  | sin a ih => exact SInterval.mem_sin ih
  | cos a ih => exact SInterval.mem_cos ih
  | exp a ih => exact SInterval.mem_exp ih

/-! ### Polynomial fragment -/

/-- `p ^ k` as a product, with no factor of `1` for `k ≥ 1`. -/
def _root_.Smooth.Multi.MExpr.npow (p : MExpr n) : ℕ → MExpr n
  | 0 => .const 1
  | 1 => p
  | k + 2 => .mul (p.npow (k + 1)) p

@[simp] theorem _root_.Smooth.Multi.MExpr.denote_npow (p : MExpr n) (k : ℕ) (x : Fin n → ℝ) :
    (p.npow k).denote x = p.denote x ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [MExpr.npow, MExpr.denote]
  | one => simp [MExpr.npow]
  | more k _ ih => simp [MExpr.npow, MExpr.denote, ih, pow_succ]

/-- The polynomial an elementary expression denotes, if it uses only `+`, `-`, `*`, natural
powers, and division by a rational constant. The box engine checks polynomials with first-order
slopes, so `smooth_box` routes such goals to `posBox`. -/
def toPoly? : FExpr n → Option (MExpr n)
  | .const q => some (.const q)
  | .var i => some (.var i)
  | .neg a => (toPoly? a).map (.sub (.const 0))
  | .add a b => match toPoly? a, toPoly? b with
    | some p, some q => some (.add p q)
    | _, _ => none
  | .sub a b => match toPoly? a, toPoly? b with
    | some p, some q => some (.sub p q)
    | _, _ => none
  | .mul a b => match toPoly? a, toPoly? b with
    | some p, some q => some (.mul p q)
    | _, _ => none
  | .div a (.const q) => (toPoly? a).map fun p => .mul p (.const q⁻¹)
  | .pow a k => (toPoly? a).map (·.npow k)
  | _ => none

theorem denote_toPoly? {e : FExpr n} {p : MExpr n} (h : e.toPoly? = some p) :
    p.denote = e.denote := by
  induction e generalizing p with
  | const q => cases h; rfl
  | var i => cases h; rfl
  | neg a ih =>
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp h
      funext x
      simp [MExpr.denote, denote, ih hp']
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      simp only [toPoly?] at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      subst h
      funext x
      simp [MExpr.denote, denote, iha ‹_›, ihb ‹_›]
  | div a b iha _ =>
      cases b <;> simp only [toPoly?, reduceCtorEq] at h
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp h
      funext x
      simp [MExpr.denote, denote, iha hp', div_eq_mul_inv]
  | pow a k ih =>
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp h
      funext x
      simp [denote, ih hp']
  | sin | cos | exp => simp [toPoly?] at h

/-- A polynomial as an elementary expression. -/
def _root_.Smooth.Multi.MExpr.toF : MExpr n → FExpr n
  | .const q => .const q
  | .var i => .var i
  | .add a b => .add a.toF b.toF
  | .sub a b => .sub a.toF b.toF
  | .mul a b => .mul a.toF b.toF

@[simp] theorem _root_.Smooth.Multi.MExpr.denote_toF (e : MExpr n) (x : Fin n → ℝ) :
    e.toF.denote x = e.denote x := by
  induction e <;> simp_all [MExpr.toF, denote, MExpr.denote]

@[simp] theorem toPoly?_toF (e : MExpr n) : e.toF.toPoly? = some e := by
  induction e <;> simp_all [MExpr.toF, toPoly?]

end FExpr

variable {n : ℕ}

/-- An interval enclosing one coordinate of a cell. -/
def cellI (p : ℕ) (c r : Fin n → ℚ) (i : Fin n) : SInterval :=
  ⟨(SInterval.ofRat p (c i - r i)).lo, (SInterval.ofRat p (c i + r i)).hi⟩

theorem mem_cellI {p : ℕ} {c r : Fin n → ℚ} {x : Fin n → ℝ} (hx : InBox c r x) (i : Fin n) :
    SInterval.mem p (x i) (cellI p c r i) := by
  have hb := abs_le.mp (hx i)
  have hlo : (((c i - r i : ℚ) : ℝ) : EReal) ≤ (x i : EReal) := by
    apply EReal.coe_le_coe_iff.mpr
    push_cast
    linarith [hb.1]
  have hhi : (x i : EReal) ≤ (((c i + r i : ℚ) : ℝ) : EReal) := by
    apply EReal.coe_le_coe_iff.mpr
    push_cast
    linarith [hb.2]
  exact ⟨(SInterval.mem_ofRat p (c i - r i)).1.trans hlo,
    hhi.trans (SInterval.mem_ofRat p (c i + r i)).2⟩

/-- The widest axis of a cell. -/
def widestAxis (r : Fin n → ℚ) : Option (Fin n) :=
  (List.finRange n).foldl
    (fun best i =>
      match best with
      | none => some i
      | some j => if r j < r i then some i else some j)
    none

/-- Checks `0 < e` on a cell by adaptive splitting. -/
def posF (e : FExpr n) (p terms fuel : ℕ) (c r : Fin n → ℚ) : Bool :=
  refine (fun c r => (e.eval p terms (cellI p c r)).isPos) (fun _ r => widestAxis r) fuel c r

theorem posF_sound {e : FExpr n} {p terms fuel : ℕ} {c r : Fin n → ℚ}
    (h : posF e p terms fuel c r = true) {x : Fin n → ℝ} (hx : InBox c r x) :
    0 < e.denote x := by
  refine refine_sound (P := fun x => 0 < e.denote x) ?_ h hx
  intro c r ht x hx
  exact SInterval.pos_of_isPos ht (e.eval_sound fun i => mem_cellI hx i)

/-- Checks `0 < e` on the box `[lo, hi]`. -/
def posFIcc (e : FExpr n) (p terms fuel : ℕ) (lo hi : Fin n → ℚ) : Bool :=
  posF e p terms fuel (fun i => (lo i + hi i) / 2) (fun i => (hi i - lo i) / 2)

theorem posFIcc_sound {e : FExpr n} {p terms fuel : ℕ} {lo hi : Fin n → ℚ}
    (h : posFIcc e p terms fuel lo hi = true) {x : Fin n → ℝ}
    (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ)) : 0 < e.denote x := by
  refine posF_sound h fun i => ?_
  push_cast
  exact abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

end Smooth.Multi
