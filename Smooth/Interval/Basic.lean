module

public import FloatLib.Numerics.Enclosure.Interval.BinaryGridProof
public import Mathlib.Data.EReal.Operations

@[expose] public section

/-!
# Extended Binary-Grid Intervals (`SInterval`)

`SInterval` wraps `FloatLib.Numerics.Interval.BinaryGrid` (arbitrary-precision integer
binary-grid intervals `z / 2^p` optimized for both Lean kernel reduction and compiled code)
with `±∞` endpoints (`EBound`), supporting:

- `realLine = [-∞, +∞]` (fallback at singularities/kinks)
- half-infinite rays `[0, +∞)`, `[r, +∞)`, `(-∞, -r]` (for unbounded integrals & tails)
- empty intervals (`hi < lo`, from `join` / Newton contraction)
- structural exact zero `[0, 0] * [-∞, +∞] = [0, 0]` (sound over finite `ℝ`!)
-/

namespace Smooth

open FloatLib.Numerics.Interval
open FloatLib.Numerics.Kernel

/-- An extended integer coordinate on the binary grid `2^(-p)`. -/
inductive EBound where
  | negInf
  | finite (z : Int)
  | posInf
  deriving DecidableEq, Repr

namespace EBound

/-- Interpret an extended bound in `EReal` at grid precision `p`. -/
noncomputable def toEReal (p : Nat) : EBound → EReal
  | .negInf => ⊥
  | .finite z => (BinaryGrid.value p z : ℝ)
  | .posInf => ⊤

/-- Boolean `≤` order on extended bounds. -/
def ble : EBound → EBound → Bool
  | .negInf, _ => true
  | _, .posInf => true
  | .finite a, .finite b => Int.ble' a b
  | _, _ => false

/-- Boolean `<` order on extended bounds. -/
def blt : EBound → EBound → Bool
  | .negInf, .negInf => false
  | .negInf, _ => true
  | .posInf, .posInf => false
  | _, .posInf => true
  | .finite a, .finite b => Int.blt' a b
  | _, _ => false

/-- Minimum of two extended bounds. -/
def min : EBound → EBound → EBound
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .posInf, b => b
  | a, .posInf => a
  | .finite a, .finite b => .finite (Z.min a b)

/-- Maximum of two extended bounds. -/
def max : EBound → EBound → EBound
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .negInf, b => b
  | a, .negInf => a
  | .finite a, .finite b => .finite (Z.max a b)

/-- Exact negation on extended bounds. -/
def neg : EBound → EBound
  | .negInf => .posInf
  | .finite z => .finite (Z.neg z)
  | .posInf => .negInf

/-- Lower-conservative addition (`negInf + posInf = negInf`). -/
def addLo : EBound → EBound → EBound
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .finite a, .finite b => .finite (Z.add a b)

/-- Upper-conservative addition (`negInf + posInf = posInf`). -/
def addHi : EBound → EBound → EBound
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .finite a, .finite b => .finite (Z.add a b)

/-- Lower-conservative subtraction `a - b`. -/
def subLo : EBound → EBound → EBound
  | .negInf, _ => .negInf
  | _, .posInf => .negInf
  | .posInf, _ => .posInf
  | _, .negInf => .posInf
  | .finite a, .finite b => .finite (Z.sub a b)

/-- Upper-conservative subtraction `a - b`. -/
def subHi : EBound → EBound → EBound
  | .posInf, _ => .posInf
  | _, .negInf => .posInf
  | .negInf, _ => .negInf
  | _, .posInf => .negInf
  | .finite a, .finite b => .finite (Z.sub a b)

/-- Exact left shift (promotes precision from `p` to `p + k`). -/
def shiftLeft (k : Nat) : EBound → EBound
  | .negInf => .negInf
  | .finite z => .finite (Z.shiftLeft z k)
  | .posInf => .posInf

/-- Sign classification for interval multiplication. -/
def isPos : EBound → Bool
  | .posInf => true
  | .finite z => Int.blt' 0 z
  | .negInf => false

def isNeg : EBound → Bool
  | .negInf => true
  | .finite z => Int.blt' z 0
  | .posInf => false

def isNonneg : EBound → Bool
  | .posInf => true
  | .finite z => Int.ble' 0 z
  | .negInf => false

def isNonpos : EBound → Bool
  | .negInf => true
  | .finite z => Int.ble' z 0
  | .posInf => false

@[simp] theorem toEReal_negInf (p : Nat) : toEReal p .negInf = ⊥ := rfl
@[simp] theorem toEReal_posInf (p : Nat) : toEReal p .posInf = ⊤ := rfl
@[simp] theorem toEReal_finite (p : Nat) (z : Int) :
    toEReal p (.finite z) = (BinaryGrid.value p z : ℝ) := rfl

theorem ble_iff (p : Nat) (a b : EBound) :
    a.ble b = true ↔ a.toEReal p ≤ b.toEReal p := by
  cases a <;> cases b <;> simp [ble, toEReal, Int.ble'_eq_true]

theorem blt_iff (p : Nat) (a b : EBound) :
    a.blt b = true ↔ a.toEReal p < b.toEReal p := by
  cases a <;> cases b <;> simp [blt, toEReal, Int.blt'_eq_true]

theorem toEReal_min (p : Nat) (a b : EBound) :
    (a.min b).toEReal p = Min.min (a.toEReal p) (b.toEReal p) := by
  cases a <;> cases b <;> simp [min, toEReal, Z.min_eq]
  norm_cast

theorem toEReal_max (p : Nat) (a b : EBound) :
    (a.max b).toEReal p = Max.max (a.toEReal p) (b.toEReal p) := by
  cases a <;> cases b <;> simp [max, toEReal, Z.max_eq]
  norm_cast

theorem toEReal_neg (p : Nat) (a : EBound) :
    a.neg.toEReal p = -(a.toEReal p) := by
  cases a <;> simp [neg, toEReal, Z.neg_eq]

theorem toEReal_shiftLeft (p k : Nat) (a : EBound) :
    (a.shiftLeft k).toEReal (p + k) = a.toEReal p := by
  cases a <;> simp [shiftLeft, toEReal, Z.shiftLeft_eq, BinaryGrid.value_shiftLeft]

theorem addLo_le (p : Nat) {a b : EBound} {x y : ℝ}
    (hx : a.toEReal p ≤ (x : EReal)) (hy : b.toEReal p ≤ (y : EReal)) :
    (a.addLo b).toEReal p ≤ ((x + y : ℝ) : EReal) := by
  cases a <;> cases b <;> simp [addLo, toEReal, Z.add_eq] at hx hy ⊢
  exact_mod_cast add_le_add hx hy

theorem le_addHi (p : Nat) {a b : EBound} {x y : ℝ}
    (hx : (x : EReal) ≤ a.toEReal p) (hy : (y : EReal) ≤ b.toEReal p) :
    ((x + y : ℝ) : EReal) ≤ (a.addHi b).toEReal p := by
  cases a <;> cases b <;> simp [addHi, toEReal, Z.add_eq] at hx hy ⊢
  exact_mod_cast add_le_add hx hy

theorem subLo_eq_addLo_neg (a b : EBound) : a.subLo b = a.addLo b.neg := by
  cases a <;> cases b <;> simp [subLo, addLo, neg, Z.sub_eq, Z.add_eq, Z.neg_eq, Int.sub_eq_add_neg]

theorem subHi_eq_addHi_neg (a b : EBound) : a.subHi b = a.addHi b.neg := by
  cases a <;> cases b <;> simp [subHi, addHi, neg, Z.sub_eq, Z.add_eq, Z.neg_eq, Int.sub_eq_add_neg]

end EBound

/-- An extended interval on the binary grid `2^(-p)`. -/
structure SInterval where
  lo : EBound
  hi : EBound
  deriving DecidableEq, Repr

namespace SInterval

/-- Membership of a classical real number `x : ℝ` in `I` at grid precision `p`. -/
def mem (p : Nat) (x : ℝ) (I : SInterval) : Prop :=
  I.lo.toEReal p ≤ (x : EReal) ∧ (x : EReal) ≤ I.hi.toEReal p

/-- The entire real line `(-∞, +∞)`. -/
def realLine : SInterval := ⟨.negInf, .posInf⟩

/-- The canonical empty interval. -/
def empty : SInterval := ⟨.posInf, .negInf⟩

/-- The nonnegative half-line `[0, +∞)`. -/
def nonnegRay : SInterval := ⟨.finite 0, .posInf⟩

/-- The right tail `[r, +∞)` on grid `p`. -/
def rightTail (r : Int) : SInterval := ⟨.finite r, .posInf⟩

/-- The left tail `(-∞, -r]` on grid `p`. -/
def leftTail (r : Int) : SInterval := ⟨.negInf, .finite (-r)⟩

/-- Exact point interval `[z / 2^p, z / 2^p]`. -/
def point (z : Int) : SInterval := ⟨.finite z, .finite z⟩

/-- The exact zero interval `[0, 0]`. -/
def zero : SInterval := point 0

/-- The exact unit interval `[0, 1]` at precision `p`. -/
def unitInterval (p : Nat) : SInterval := ⟨.finite 0, .finite (BinaryGrid.scale p)⟩

/-- Exact integer interval `[n, n]` at precision `p`. -/
def ofInt (p : Nat) (n : Int) : SInterval := point (Z.shiftLeft n p)

/-- Convert a bounded `FloatLib` binary-grid interval to `SInterval`. -/
def ofGrid (b : FloatLib.Numerics.Interval Int) : SInterval :=
  ⟨.finite b.lo, .finite b.hi⟩

/-- Outward-rounded rational interval at precision `p`. -/
def ofRat (p : Nat) (q : ℚ) : SInterval :=
  ofGrid (BinaryGrid.enclose p q)

/-- Check whether `I` is empty (no finite real `x` belongs to `I`). -/
def isEmpty : SInterval → Bool
  | ⟨.finite a, .finite b⟩ => Int.blt' b a
  | ⟨.posInf, _⟩ | ⟨_, .negInf⟩ => true
  | _ => false

/-- Extract finite non-empty bounds `(a, b)` with `a ≤ b`, or `none` if unbounded or empty. -/
def toFiniteBounds? : SInterval → Option (Int × Int)
  | ⟨.finite a, .finite b⟩ => if Int.ble' a b then some (a, b) else none
  | _ => none

/-- Check whether `I` is bounded (both endpoints finite). -/
def isBounded : SInterval → Bool
  | ⟨.finite _, .finite _⟩ => true
  | _ => false

/-- Check whether `I` is the exact point `[0, 0]`. -/
def isExactZero : SInterval → Bool
  | ⟨.finite 0, .finite 0⟩ => true
  | _ => false

/-- Check whether every element of `I` is strictly positive (`0 < lo`). -/
def isPos (I : SInterval) : Bool := I.lo.isPos

/-- Check whether every element of `I` is strictly negative (`hi < 0`). -/
def isNeg (I : SInterval) : Bool := I.hi.isNeg

/-- Check whether every element of `I` is nonnegative (`0 ≤ lo`). -/
def isNonneg (I : SInterval) : Bool := I.lo.isNonneg

/-- Check whether every element of `I` is nonpositive (`hi ≤ 0`). -/
def isNonpos (I : SInterval) : Bool := I.hi.isNonpos

/-- Promote precision from `p` to `p + k` losslessly. -/
def shiftLeft (k : Nat) (I : SInterval) : SInterval :=
  ⟨I.lo.shiftLeft k, I.hi.shiftLeft k⟩

/-- Exact negation `[-hi, -lo]`. -/
def neg (I : SInterval) : SInterval := ⟨I.hi.neg, I.lo.neg⟩

/-- Conservative interval addition. -/
def add (I J : SInterval) : SInterval :=
  if I.isEmpty || J.isEmpty then empty
  else ⟨I.lo.addLo J.lo, I.hi.addHi J.hi⟩

/-- Conservative interval subtraction. -/
def sub (I J : SInterval) : SInterval :=
  if I.isEmpty || J.isEmpty then empty
  else ⟨I.lo.subLo J.hi, I.hi.subHi J.lo⟩

/-- Interval hull (union) of two intervals. -/
def union (I J : SInterval) : SInterval :=
  if I.isEmpty then J
  else if J.isEmpty then I
  else ⟨I.lo.min J.lo, I.hi.max J.hi⟩

/-- Interval intersection (`join`). Produces an empty interval when disjoint. -/
def join (I J : SInterval) : SInterval :=
  ⟨I.lo.max J.lo, I.hi.min J.hi⟩

/-- Pointwise minimum of two intervals. -/
def min (I J : SInterval) : SInterval :=
  if I.isEmpty || J.isEmpty then empty
  else ⟨I.lo.min J.lo, I.hi.min J.hi⟩

/-- Pointwise maximum of two intervals. -/
def max (I J : SInterval) : SInterval :=
  if I.isEmpty || J.isEmpty then empty
  else ⟨I.lo.max J.lo, I.hi.max J.hi⟩

/-- Interval absolute value. -/
def abs (I : SInterval) : SInterval :=
  if I.isEmpty then empty
  else if I.lo.isNonneg then I
  else if I.hi.isNonpos then I.neg
  else ⟨.finite 0, I.lo.neg.max I.hi⟩

/-- Helper: multiply a finite sign-definite interval `[a, b]` by a half-infinite ray
    that crosses zero. -/
def mulFiniteSignRay (p : Nat) (a b : Int) (R : SInterval) : SInterval :=
  if Int.ble' 0 a then
    match R with
    | ⟨.finite c, .posInf⟩ =>
        if Int.ble' c 0 then ⟨.finite (BinaryGrid.roundDown p (Z.mul b c)), .posInf⟩
        else realLine
    | ⟨.negInf, .finite d⟩ =>
        if Int.ble' 0 d then ⟨.negInf, .finite (BinaryGrid.roundUp p (Z.mul b d))⟩
        else realLine
    | _ => realLine
  else if Int.ble' b 0 then
    match R with
    | ⟨.finite c, .posInf⟩ =>
        if Int.ble' c 0 then ⟨.negInf, .finite (BinaryGrid.roundUp p (Z.mul a c))⟩
        else realLine
    | ⟨.negInf, .finite d⟩ =>
        if Int.ble' 0 d then ⟨.finite (BinaryGrid.roundDown p (Z.mul a d)), .posInf⟩
        else realLine
    | _ => realLine
  else realLine

/-- Conservative interval multiplication at precision `p`.
    Preserves structural zeros (`[0, 0] * realLine = [0, 0]`) and delegates finite
    intervals directly to `FloatLib.Numerics.Interval.BinaryGrid.mul`. -/
def mul (p : Nat) (I J : SInterval) : SInterval :=
  if I.isEmpty || J.isEmpty then empty
  else if I.isExactZero || J.isExactZero then zero
  else
    match I, J with
    | ⟨.finite a, .finite b⟩, ⟨.finite c, .finite d⟩ =>
        ofGrid (BinaryGrid.mul p ⟨a, b⟩ ⟨c, d⟩)
    | _, _ =>
        if I.lo.isNonneg && J.lo.isNonneg then
          -- Both nonnegative, at least one unbounded above
          let lo := match I.lo, J.lo with
            | .finite a, .finite c => .finite (BinaryGrid.roundDown p (Z.mul a c))
            | _, _ => .finite 0
          ⟨lo, .posInf⟩
        else if I.hi.isNonpos && J.hi.isNonpos then
          -- Both nonpositive, at least one unbounded below
          let lo := match I.hi, J.hi with
            | .finite b, .finite d => .finite (BinaryGrid.roundDown p (Z.mul b d))
            | _, _ => .finite 0
          ⟨lo, .posInf⟩
        else if I.lo.isNonneg && J.hi.isNonpos then
          let hi := match I.lo, J.hi with
            | .finite a, .finite d => .finite (BinaryGrid.roundUp p (Z.mul a d))
            | _, _ => .finite 0
          ⟨.negInf, hi⟩
        else if I.hi.isNonpos && J.lo.isNonneg then
          let hi := match I.hi, J.lo with
            | .finite b, .finite c => .finite (BinaryGrid.roundUp p (Z.mul b c))
            | _, _ => .finite 0
          ⟨.negInf, hi⟩
        else
          match I, J with
          | ⟨.finite a, .finite b⟩, _ => mulFiniteSignRay p a b J
          | _, ⟨.finite c, .finite d⟩ => mulFiniteSignRay p c d I
          | _, _ => realLine

/-- Conservative interval reciprocal `1 / I` at precision `p`.
    Handles bounded sign-definite intervals in 2 divisions and half-infinite rays sharply. -/
def recip (p : Nat) (I : SInterval) : SInterval :=
  if I.isEmpty then empty
  else
    match I with
    | ⟨.finite a, .finite b⟩ =>
        if Int.blt' 0 a || Int.blt' b 0 then
          let s2 := Z.shiftLeft (BinaryGrid.scale p) p
          ⟨.finite (BinaryGrid.divBounds s2 b).lo, .finite (BinaryGrid.divBounds s2 a).hi⟩
        else realLine
    | ⟨.finite a, .posInf⟩ =>
        if Int.blt' 0 a then
          let hi := (BinaryGrid.divBounds (Z.shiftLeft (BinaryGrid.scale p) p) a).hi
          ⟨.finite 0, .finite hi⟩
        else realLine
    | ⟨.negInf, .finite b⟩ =>
        if Int.blt' b 0 then
          let lo := (BinaryGrid.divBounds (Z.shiftLeft (BinaryGrid.scale p) p) b).lo
          ⟨.finite lo, .finite 0⟩
        else realLine
    | _ => realLine

/-- Conservative interval division `I / J` at precision `p`.
    Uses direct `BinaryGrid.div?` when both operands are finite (tighter than `I * (1/J)`). -/
def div (p : Nat) (I J : SInterval) : SInterval :=
  if I.isEmpty || J.isEmpty then empty
  else
    match I, J with
    | ⟨.finite a, .finite b⟩, ⟨.finite c, .finite d⟩ =>
        match BinaryGrid.div? p ⟨a, b⟩ ⟨c, d⟩ with
        | some res => ofGrid res
        | none => realLine
    | _, _ => mul p I (recip p J)

/-- Conservative natural power `I ^ n` at precision `p`. -/
def pow (p : Nat) (I : SInterval) : Nat → SInterval
  | 0 => if I.isEmpty then empty else ofInt p 1
  | 1 => I
  | n + 2 =>
      if I.isEmpty then empty
      else
        match I with
        | ⟨.finite a, .finite b⟩ =>
            let k := n + 2
            ofGrid (if k = 2 then BinaryGrid.square p ⟨a, b⟩ else BinaryGrid.pow p ⟨a, b⟩ k)
        | _ =>
            let k := n + 2
            if k % 2 = 0 then
              if I.lo.isNonneg then
                match I.lo with
                | .finite a => ⟨.finite (BinaryGrid.pow p ⟨a, a⟩ k).lo, .posInf⟩
                | _ => nonnegRay
              else if I.hi.isNonpos then
                match I.hi with
                | .finite b => ⟨.finite (BinaryGrid.pow p ⟨b, b⟩ k).lo, .posInf⟩
                | _ => nonnegRay
              else nonnegRay
            else
              match I with
              | ⟨.finite a, .posInf⟩ => ⟨.finite (BinaryGrid.pow p ⟨a, a⟩ k).lo, .posInf⟩
              | ⟨.negInf, .finite b⟩ => ⟨.negInf, .finite (BinaryGrid.pow p ⟨b, b⟩ k).hi⟩
              | _ => realLine

/-- Exact multiplication by `2^k` (`k : Int`) at precision `p`. -/
def mulPow2 (k : Int) (I : SInterval) : SInterval :=
  if I.isEmpty then empty
  else
    match k with
    | Int.ofNat m =>
        let scaleBound : EBound → EBound
          | .negInf => .negInf
          | .finite z => .finite (Z.shiftLeft z m)
          | .posInf => .posInf
        ⟨scaleBound I.lo, scaleBound I.hi⟩
    | Int.negSucc m =>
        let s := m + 1
        let lo := match I.lo with
          | .negInf => .negInf
          | .finite z => .finite (BinaryGrid.roundDown s z)
          | .posInf => .posInf
        let hi := match I.hi with
          | .negInf => .negInf
          | .finite z => .finite (BinaryGrid.roundUp s z)
          | .posInf => .posInf
        ⟨lo, hi⟩

/-- Midpoint of a bounded interval on grid `p`.
    Returns `none` if unbounded or empty. -/
def midpoint? (I : SInterval) : Option Int :=
  match I with
  | ⟨.finite a, .finite b⟩ => if a ≤ b then some ((a + b) / 2) else none
  | _ => none

/-- Split a bounded interval at its grid midpoint. -/
def split (I : SInterval) : SInterval × SInterval :=
  match I with
  | ⟨.finite a, .finite b⟩ =>
      if a ≤ b then
        let m := (a + b) / 2
        (⟨.finite a, .finite m⟩, ⟨.finite m, .finite b⟩)
      else (empty, empty)
  | _ => (I, I)

/-! ### Soundness Theorems -/

theorem mem_realLine (p : Nat) (x : ℝ) : mem p x realLine := by
  simp [mem, realLine]

theorem not_mem_empty (p : Nat) (x : ℝ) : ¬ mem p x empty := by
  simp [mem, empty]

theorem not_mem_of_isEmpty {p : Nat} {x : ℝ} {I : SInterval} (h : I.isEmpty = true) :
    ¬ mem p x I := by
  intro ⟨hlo, hhi⟩
  rcases I with ⟨lo, hi⟩
  cases lo <;> cases hi <;> simp [isEmpty, Int.blt'_eq_true] at h hlo hhi
  have hle : BinaryGrid.value p _ ≤ BinaryGrid.value p _ := hlo.trans hhi
  exact not_lt_of_ge ((BinaryGrid.value_le_value_iff p _ _).1 hle) h

theorem toFiniteBounds?_eq_some {I : SInterval} {a b : Int} :
    I.toFiniteBounds? = some (a, b) ↔ I = ⟨.finite a, .finite b⟩ ∧ a ≤ b := by
  rcases I with ⟨lo, hi⟩
  cases lo <;> cases hi <;> simp [toFiniteBounds?, Int.ble'_eq_true]
  · constructor
    · rintro ⟨hle, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hle⟩
    · rintro ⟨⟨rfl, rfl⟩, hle⟩; exact ⟨hle, rfl, rfl⟩

theorem mem_ofGrid_iff (p : Nat) (x : ℝ) (b : FloatLib.Numerics.Interval Int) :
    mem p x (ofGrid b) ↔ b.ContainsReal (BinaryGrid.decode p) x := by
  simp [mem, ofGrid, BinaryGrid.containsReal_iff]

theorem mem_point_iff (p : Nat) (x : ℝ) (z : Int) :
    mem p x (point z) ↔ x = BinaryGrid.value p z := by
  simp [mem, point, le_antisymm_iff, and_comm]

theorem mem_zero_iff (p : Nat) (x : ℝ) : mem p x zero ↔ x = 0 := by
  simp [zero, mem_point_iff]

theorem eq_zero_of_isExactZero {p : Nat} {x : ℝ} {I : SInterval}
    (hz : I.isExactZero = true) (hx : mem p x I) : x = 0 := by
  unfold isExactZero at hz
  split at hz
  · exact (mem_zero_iff p x).1 hx
  · simp at hz

theorem mem_unitInterval {p : Nat} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    mem p x (unitInterval p) := by
  simp only [mem, unitInterval, EBound.toEReal_finite, BinaryGrid.value_zero, BinaryGrid.value_scale]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

theorem mem_ofInt (p : Nat) (n : Int) : mem p (n : ℝ) (ofInt p n) := by
  rw [ofInt, Z.shiftLeft_eq, mem_point_iff]
  have h := BinaryGrid.value_shiftLeft 0 p n
  simp only [Nat.zero_add] at h
  rw [h]
  simp [BinaryGrid.value, BinaryGrid.scale_eq_pow]

theorem mem_ofRat (p : Nat) (q : ℚ) : mem p (q : ℝ) (ofRat p q) := by
  rw [ofRat, mem_ofGrid_iff]
  exact BinaryGrid.containsReal_enclose p q

theorem mem_shiftLeft {p k : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem (p + k) x (I.shiftLeft k) := by
  simpa [mem, shiftLeft, EBound.toEReal_shiftLeft] using hx

theorem pos_of_isPos {p : Nat} {x : ℝ} {I : SInterval}
    (hp : I.isPos = true) (hx : mem p x I) : 0 < x := by
  rcases hx with ⟨hlo, _⟩
  cases h : I.lo with
  | negInf => simp [isPos, h, EBound.isPos] at hp
  | posInf => simp [h] at hlo
  | finite a =>
      simp [isPos, h, EBound.isPos, Int.blt'_eq_true] at hp
      simp [h] at hlo
      have h0 : (0 : ℝ) < BinaryGrid.value p a := by
        simpa [BinaryGrid.value_zero] using (BinaryGrid.value_lt_value_iff p 0 a).2 hp
      exact lt_of_lt_of_le h0 hlo

theorem neg_of_isNeg {p : Nat} {x : ℝ} {I : SInterval}
    (hn : I.isNeg = true) (hx : mem p x I) : x < 0 := by
  rcases hx with ⟨_, hhi⟩
  cases h : I.hi with
  | posInf => simp [isNeg, h, EBound.isNeg] at hn
  | negInf => simp [h] at hhi
  | finite b =>
      simp [isNeg, h, EBound.isNeg, Int.blt'_eq_true] at hn
      simp [h] at hhi
      have h0 : BinaryGrid.value p b < 0 := by
        simpa [BinaryGrid.value_zero] using (BinaryGrid.value_lt_value_iff p b 0).2 hn
      exact lt_of_le_of_lt hhi h0

theorem nonneg_of_isNonneg {p : Nat} {x : ℝ} {I : SInterval}
    (h : I.lo.isNonneg = true) (hx : mem p x I) : 0 ≤ x := by
  rcases hx with ⟨hlo, _⟩
  cases hlo' : I.lo with
  | negInf => simp [hlo', EBound.isNonneg] at h
  | posInf => simp [hlo'] at hlo
  | finite a =>
      simp [hlo', EBound.isNonneg, Int.ble'_eq_true] at h
      simp [hlo'] at hlo
      have ha : (0 : ℝ) ≤ BinaryGrid.value p a := by
        simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 a).2 h
      exact ha.trans hlo

theorem nonpos_of_isNonpos {p : Nat} {x : ℝ} {I : SInterval}
    (h : I.hi.isNonpos = true) (hx : mem p x I) : x ≤ 0 := by
  rcases hx with ⟨_, hhi⟩
  cases hhi' : I.hi with
  | posInf => simp [hhi', EBound.isNonpos] at h
  | negInf => simp [hhi'] at hhi
  | finite b =>
      simp [hhi', EBound.isNonpos, Int.ble'_eq_true] at h
      simp [hhi'] at hhi
      have hb : BinaryGrid.value p b ≤ 0 := by
        simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p b 0).2 h
      exact hhi.trans hb

theorem mem_neg {p : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p (-x) (I.neg) := by
  rcases hx with ⟨hlo, hhi⟩
  refine ⟨?_, ?_⟩
  · simp only [neg, EBound.toEReal_neg]
    exact EReal.neg_le_neg_iff.mpr hhi
  · simp only [neg, EBound.toEReal_neg]
    exact EReal.neg_le_neg_iff.mpr hlo

theorem mem_add {p : Nat} {x y : ℝ} {I J : SInterval}
    (hx : mem p x I) (hy : mem p y J) : mem p (x + y) (I.add J) := by
  unfold add
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.1 h with hI | hJ
    · exact False.elim (not_mem_of_isEmpty hI hx)
    · exact False.elim (not_mem_of_isEmpty hJ hy)
  · exact ⟨EBound.addLo_le p hx.1 hy.1, EBound.le_addHi p hx.2 hy.2⟩

theorem mem_sub {p : Nat} {x y : ℝ} {I J : SInterval}
    (hx : mem p x I) (hy : mem p y J) : mem p (x - y) (I.sub J) := by
  unfold sub
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.1 h with hI | hJ
    · exact False.elim (not_mem_of_isEmpty hI hx)
    · exact False.elim (not_mem_of_isEmpty hJ hy)
  · rw [sub_eq_add_neg, EBound.subLo_eq_addLo_neg, EBound.subHi_eq_addHi_neg]
    have hny := mem_neg hy
    exact ⟨EBound.addLo_le p hx.1 hny.1, EBound.le_addHi p hx.2 hny.2⟩

theorem mem_union_left {p : Nat} {x : ℝ} {I J : SInterval} (hx : mem p x I) :
    mem p x (I.union J) := by
  unfold union
  split
  · rename_i h; exact False.elim (not_mem_of_isEmpty h hx)
  · split
    · exact hx
    · exact ⟨by rw [EBound.toEReal_min]; exact min_le_of_left_le hx.1,
             by rw [EBound.toEReal_max]; exact le_max_of_le_left hx.2⟩

theorem mem_union_right {p : Nat} {x : ℝ} {I J : SInterval} (hx : mem p x J) :
    mem p x (I.union J) := by
  unfold union
  split
  · exact hx
  · split
    · rename_i h; exact False.elim (not_mem_of_isEmpty h hx)
    · exact ⟨by rw [EBound.toEReal_min]; exact min_le_of_right_le hx.1,
             by rw [EBound.toEReal_max]; exact le_max_of_le_right hx.2⟩

theorem mem_join {p : Nat} {x : ℝ} {I J : SInterval}
    (hxI : mem p x I) (hxJ : mem p x J) : mem p x (I.join J) := by
  exact ⟨by rw [join, EBound.toEReal_max]; exact max_le hxI.1 hxJ.1,
         by rw [join, EBound.toEReal_min]; exact le_min hxI.2 hxJ.2⟩

theorem mem_min {p : Nat} {x y : ℝ} {I J : SInterval}
    (hx : mem p x I) (hy : mem p y J) : mem p (Min.min x y) (I.min J) := by
  unfold min
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.1 h with hI | hJ
    · exact False.elim (not_mem_of_isEmpty hI hx)
    · exact False.elim (not_mem_of_isEmpty hJ hy)
  · refine ⟨?_, ?_⟩
    · rw [EBound.toEReal_min]
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy]; exact min_le_of_left_le hx.1
      · rw [min_eq_right hyx]; exact min_le_of_right_le hy.1
    · rw [EBound.toEReal_min]
      exact le_min (le_trans (by exact_mod_cast min_le_left x y) hx.2)
                   (le_trans (by exact_mod_cast min_le_right x y) hy.2)

theorem mem_max {p : Nat} {x y : ℝ} {I J : SInterval}
    (hx : mem p x I) (hy : mem p y J) : mem p (Max.max x y) (I.max J) := by
  unfold max
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.1 h with hI | hJ
    · exact False.elim (not_mem_of_isEmpty hI hx)
    · exact False.elim (not_mem_of_isEmpty hJ hy)
  · refine ⟨?_, ?_⟩
    · rw [EBound.toEReal_max]
      exact max_le (le_trans hx.1 (by exact_mod_cast le_max_left x y))
                   (le_trans hy.1 (by exact_mod_cast le_max_right x y))
    · rw [EBound.toEReal_max]
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy]; exact le_max_of_le_right hy.2
      · rw [max_eq_left hyx]; exact le_max_of_le_left hx.2

theorem mem_abs {p : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p |x| (I.abs) := by
  unfold abs
  split
  · rename_i h; exact False.elim (not_mem_of_isEmpty h hx)
  · split
    · rename_i hnn
      have hx0 : 0 ≤ x := nonneg_of_isNonneg hnn hx
      rwa [abs_of_nonneg hx0]
    · split
      · rename_i hnp
        have hx0 : x ≤ 0 := nonpos_of_isNonpos hnp hx
        rw [abs_of_nonpos hx0]
        exact mem_neg hx
      · refine ⟨?_, ?_⟩
        · simp [EBound.toEReal]
        · rw [EBound.toEReal_max, EBound.toEReal_neg]
          rcases le_total 0 x with hx0 | hx0
          · rw [abs_of_nonneg hx0]; exact le_max_of_le_right hx.2
          · rw [abs_of_nonpos hx0]
            exact le_max_of_le_left (EReal.neg_le_neg_iff.mpr hx.1)

theorem mem_split {p : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p x (I.split).1 ∨ mem p x (I.split).2 := by
  unfold split
  cases I with
  | mk lo hi =>
    cases lo <;> cases hi
    all_goals try exact Or.inl hx
    rename_i a b
    dsimp only
    split
    · rcases hx with ⟨hlo, hhi⟩
      simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff] at hlo hhi
      rcases le_total x (BinaryGrid.value p ((a + b) / 2)) with hxm | hmx
      · left; exact ⟨by simpa, by simpa using hxm⟩
      · right; exact ⟨by simpa using hmx, by simpa⟩
    · rename_i hnot
      exfalso
      rcases hx with ⟨hlo, hhi⟩
      simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff] at hlo hhi
      exact hnot ((BinaryGrid.value_le_value_iff p a b).1 (hlo.trans hhi))

private theorem value_roundDown_mul_le (p : Nat) (a b : Int) :
    BinaryGrid.value p (BinaryGrid.roundDown p (a * b)) ≤
      BinaryGrid.value p a * BinaryGrid.value p b := by
  have h := BinaryGrid.containsReal_coarsen (shift := p) (precision := p)
    (I := FloatLib.Numerics.Interval.point (a * b)) (x := BinaryGrid.value (p + p) (a * b))
    (by simp [BinaryGrid.containsReal_iff, FloatLib.Numerics.Interval.point])
  rw [BinaryGrid.containsReal_iff, BinaryGrid.value_mul] at h
  exact h.1

private theorem le_value_roundUp_mul (p : Nat) (a b : Int) :
    BinaryGrid.value p a * BinaryGrid.value p b ≤
      BinaryGrid.value p (BinaryGrid.roundUp p (a * b)) := by
  have h := BinaryGrid.containsReal_coarsen (shift := p) (precision := p)
    (I := FloatLib.Numerics.Interval.point (a * b)) (x := BinaryGrid.value (p + p) (a * b))
    (by simp [BinaryGrid.containsReal_iff, FloatLib.Numerics.Interval.point])
  rw [BinaryGrid.containsReal_iff, BinaryGrid.value_mul] at h
  exact h.2

private theorem mem_mul_finite {p : Nat} {x y : ℝ} {a b c d : Int}
    (hx : mem p x ⟨.finite a, .finite b⟩) (hy : mem p y ⟨.finite c, .finite d⟩) :
    mem p (x * y) (ofGrid (BinaryGrid.mul p ⟨a, b⟩ ⟨c, d⟩)) := by
  rw [mem_ofGrid_iff]
  exact BinaryGrid.containsReal_mul p ((mem_ofGrid_iff p x ⟨a, b⟩).1 hx)
    ((mem_ofGrid_iff p y ⟨c, d⟩).1 hy)

private theorem mem_mulFiniteSignRay {p : Nat} {a b : Int} {x y : ℝ} {R : SInterval}
    (hx : mem p x ⟨.finite a, .finite b⟩) (hy : mem p y R) :
    mem p (x * y) (mulFiniteSignRay p a b R) := by
  have hax : BinaryGrid.value p a ≤ x := by have := hx.1; simp at this; exact this
  have hxb : x ≤ BinaryGrid.value p b := by have := hx.2; simp at this; exact this
  unfold mulFiniteSignRay
  by_cases ha : Int.ble' 0 a = true
  · simp only [ha, ↓reduceIte]
    have ha0 : 0 ≤ BinaryGrid.value p a := by
      rw [Int.ble'_eq_true] at ha
      simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 a).2 ha
    have hx0 : 0 ≤ x := ha0.trans hax
    match R with
    | ⟨.finite c, .posInf⟩ =>
        dsimp only
        by_cases hc : Int.ble' c 0 = true
        · simp only [hc, ↓reduceIte]
          have hc0 : BinaryGrid.value p c ≤ 0 := by
            rw [Int.ble'_eq_true] at hc
            simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p c 0).2 hc
          have hcy : BinaryGrid.value p c ≤ y := by have := hy.1; simp at this; exact this
          refine ⟨?_, by simp⟩
          simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff, Z.mul_eq]
          have h1 : BinaryGrid.value p b * BinaryGrid.value p c ≤ x * BinaryGrid.value p c :=
            mul_le_mul_of_nonpos_right hxb hc0
          have h2 : x * BinaryGrid.value p c ≤ x * y :=
            mul_le_mul_of_nonneg_left hcy hx0
          exact (value_roundDown_mul_le p b c).trans (h1.trans h2)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact mem_realLine p (x * y)
    | ⟨.negInf, .finite d⟩ =>
        dsimp only
        by_cases hd : Int.ble' 0 d = true
        · simp only [hd, ↓reduceIte]
          have hd0 : 0 ≤ BinaryGrid.value p d := by
            rw [Int.ble'_eq_true] at hd
            simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 d).2 hd
          have hyd : y ≤ BinaryGrid.value p d := by have := hy.2; simp at this; exact this
          refine ⟨by simp, ?_⟩
          simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff, Z.mul_eq]
          have h1 : x * y ≤ x * BinaryGrid.value p d :=
            mul_le_mul_of_nonneg_left hyd hx0
          have h2 : x * BinaryGrid.value p d ≤ BinaryGrid.value p b * BinaryGrid.value p d :=
            mul_le_mul_of_nonneg_right hxb hd0
          exact (h1.trans h2).trans (le_value_roundUp_mul p b d)
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          exact mem_realLine p (x * y)
    | ⟨.finite _, .finite _⟩ | ⟨.finite _, .negInf⟩ | ⟨.negInf, .negInf⟩ |
      ⟨.negInf, .posInf⟩ | ⟨.posInf, _⟩ => exact mem_realLine p (x * y)
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : Int.ble' b 0 = true
    · simp only [hb, ↓reduceIte]
      have hb0 : BinaryGrid.value p b ≤ 0 := by
        rw [Int.ble'_eq_true] at hb
        simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p b 0).2 hb
      have hx0 : x ≤ 0 := hxb.trans hb0
      match R with
      | ⟨.finite c, .posInf⟩ =>
          dsimp only
          by_cases hc : Int.ble' c 0 = true
          · simp only [hc, ↓reduceIte]
            have hc0 : BinaryGrid.value p c ≤ 0 := by
              rw [Int.ble'_eq_true] at hc
              simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p c 0).2 hc
            have hcy : BinaryGrid.value p c ≤ y := by have := hy.1; simp at this; exact this
            refine ⟨by simp, ?_⟩
            simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff, Z.mul_eq]
            have h1 : x * y ≤ x * BinaryGrid.value p c :=
              mul_le_mul_of_nonpos_left hcy hx0
            have h2 : x * BinaryGrid.value p c ≤ BinaryGrid.value p a * BinaryGrid.value p c :=
              mul_le_mul_of_nonpos_right hax hc0
            exact (h1.trans h2).trans (le_value_roundUp_mul p a c)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact mem_realLine p (x * y)
      | ⟨.negInf, .finite d⟩ =>
          dsimp only
          by_cases hd : Int.ble' 0 d = true
          · simp only [hd, ↓reduceIte]
            have hd0 : 0 ≤ BinaryGrid.value p d := by
              rw [Int.ble'_eq_true] at hd
              simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 d).2 hd
            have hyd : y ≤ BinaryGrid.value p d := by have := hy.2; simp at this; exact this
            refine ⟨?_, by simp⟩
            simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff, Z.mul_eq]
            have h1 : BinaryGrid.value p a * BinaryGrid.value p d ≤ x * BinaryGrid.value p d :=
              mul_le_mul_of_nonneg_right hax hd0
            have h2 : x * BinaryGrid.value p d ≤ x * y :=
              mul_le_mul_of_nonpos_left hyd hx0
            exact (value_roundDown_mul_le p a d).trans (h1.trans h2)
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            exact mem_realLine p (x * y)
      | ⟨.finite _, .finite _⟩ | ⟨.finite _, .negInf⟩ | ⟨.negInf, .negInf⟩ |
        ⟨.negInf, .posInf⟩ | ⟨.posInf, _⟩ => exact mem_realLine p (x * y)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact mem_realLine p (x * y)

theorem mem_mul {p : Nat} {x y : ℝ} {I J : SInterval}
    (hx : mem p x I) (hy : mem p y J) : mem p (x * y) (mul p I J) := by
  unfold mul
  by_cases hemp : (I.isEmpty || J.isEmpty) = true
  · rcases Bool.or_eq_true_iff.1 hemp with hI | hJ
    · exact False.elim (not_mem_of_isEmpty hI hx)
    · exact False.elim (not_mem_of_isEmpty hJ hy)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  by_cases hzero : (I.isExactZero || J.isExactZero) = true
  · simp only [hzero, ↓reduceIte, mem_zero_iff]
    rcases Bool.or_eq_true_iff.1 hzero with hI | hJ
    · rw [eq_zero_of_isExactZero hI hx, zero_mul]
    · rw [eq_zero_of_isExactZero hJ hy, mul_zero]
  simp only [hzero, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i a b c d
    exact mem_mul_finite hx hy
  · by_cases hnn : (I.lo.isNonneg && J.lo.isNonneg) = true
    · simp only [hnn, ↓reduceIte]
      rcases Bool.and_eq_true_iff.1 hnn with ⟨hIx, hJy⟩
      have hx0 : 0 ≤ x := nonneg_of_isNonneg hIx hx
      have hy0 : 0 ≤ y := nonneg_of_isNonneg hJy hy
      refine ⟨?_, by simp⟩
      match hIlo : I.lo, hJlo : J.lo with
      | .finite a, .finite c =>
          simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff, Z.mul_eq]
          have hc : 0 ≤ BinaryGrid.value p c := by
            simp [hJlo, EBound.isNonneg, Int.ble'_eq_true] at hJy
            simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 c).2 hJy
          have hax : BinaryGrid.value p a ≤ x := by
            have := hx.1; simp [hIlo] at this; exact this
          have hcy : BinaryGrid.value p c ≤ y := by
            have := hy.1; simp [hJlo] at this; exact this
          exact (value_roundDown_mul_le p a c).trans (mul_le_mul hax hcy hc hx0)
      | .negInf, _ | _, .negInf | .posInf, _ | _, .posInf =>
          simp only [EBound.toEReal_finite, BinaryGrid.value_zero]
          exact_mod_cast mul_nonneg hx0 hy0
    · simp only [hnn, Bool.false_eq_true, ↓reduceIte]
      by_cases hnp : (I.hi.isNonpos && J.hi.isNonpos) = true
      · simp only [hnp, ↓reduceIte]
        rcases Bool.and_eq_true_iff.1 hnp with ⟨hIx, hJy⟩
        have hx0 : x ≤ 0 := nonpos_of_isNonpos hIx hx
        have hy0 : y ≤ 0 := nonpos_of_isNonpos hJy hy
        refine ⟨?_, by simp⟩
        match hIhi : I.hi, hJhi : J.hi with
        | .finite b, .finite d =>
            simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff, Z.mul_eq]
            have hd : BinaryGrid.value p d ≤ 0 := by
              simp [hJhi, EBound.isNonpos, Int.ble'_eq_true] at hJy
              simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p d 0).2 hJy
            have hxb : x ≤ BinaryGrid.value p b := by
              have := hx.2; simp [hIhi] at this; exact this
            have hyd : y ≤ BinaryGrid.value p d := by
              have := hy.2; simp [hJhi] at this; exact this
            have hmul : BinaryGrid.value p b * BinaryGrid.value p d ≤ x * y := by
              have := mul_le_mul (neg_le_neg hxb) (neg_le_neg hyd) (neg_nonneg.mpr hd) (neg_nonneg.mpr hx0)
              simpa only [neg_mul_neg] using this
            exact (value_roundDown_mul_le p b d).trans hmul
        | .negInf, _ | _, .negInf | .posInf, _ | _, .posInf =>
            simp only [EBound.toEReal_finite, BinaryGrid.value_zero]
            exact_mod_cast mul_nonneg_of_nonpos_of_nonpos hx0 hy0
      · simp only [hnp, Bool.false_eq_true, ↓reduceIte]
        by_cases hmp : (I.lo.isNonneg && J.hi.isNonpos) = true
        · simp only [hmp, ↓reduceIte]
          rcases Bool.and_eq_true_iff.1 hmp with ⟨hIx, hJy⟩
          have hx0 : 0 ≤ x := nonneg_of_isNonneg hIx hx
          have hy0 : y ≤ 0 := nonpos_of_isNonpos hJy hy
          refine ⟨by simp, ?_⟩
          match hIlo : I.lo, hJhi : J.hi with
          | .finite a, .finite d =>
              simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff, Z.mul_eq]
              have hd : BinaryGrid.value p d ≤ 0 := by
                simp [hJhi, EBound.isNonpos, Int.ble'_eq_true] at hJy
                simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p d 0).2 hJy
              have hax : BinaryGrid.value p a ≤ x := by
                have := hx.1; simp [hIlo] at this; exact this
              have hyd : y ≤ BinaryGrid.value p d := by
                have := hy.2; simp [hJhi] at this; exact this
              have hmul : x * y ≤ BinaryGrid.value p a * BinaryGrid.value p d := by
                have := mul_le_mul hax (neg_le_neg hyd) (neg_nonneg.mpr hd) hx0
                linarith
              exact hmul.trans (le_value_roundUp_mul p a d)
          | .negInf, _ | _, .negInf | .posInf, _ | _, .posInf =>
              simp only [EBound.toEReal_finite, BinaryGrid.value_zero]
              exact_mod_cast mul_nonpos_of_nonneg_of_nonpos hx0 hy0
        · simp only [hmp, Bool.false_eq_true, ↓reduceIte]
          by_cases hpm : (I.hi.isNonpos && J.lo.isNonneg) = true
          · simp only [hpm, ↓reduceIte]
            rcases Bool.and_eq_true_iff.1 hpm with ⟨hIx, hJy⟩
            have hx0 : x ≤ 0 := nonpos_of_isNonpos hIx hx
            have hy0 : 0 ≤ y := nonneg_of_isNonneg hJy hy
            refine ⟨by simp, ?_⟩
            match hIhi : I.hi, hJlo : J.lo with
            | .finite b, .finite c =>
                simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff, Z.mul_eq]
                have hc : 0 ≤ BinaryGrid.value p c := by
                  simp [hJlo, EBound.isNonneg, Int.ble'_eq_true] at hJy
                  simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 c).2 hJy
                have hxb : x ≤ BinaryGrid.value p b := by
                  have := hx.2; simp [hIhi] at this; exact this
                have hcy : BinaryGrid.value p c ≤ y := by
                  have := hy.1; simp [hJlo] at this; exact this
                have hmul : x * y ≤ BinaryGrid.value p b * BinaryGrid.value p c := by
                  have := mul_le_mul (neg_le_neg hxb) hcy hc (neg_nonneg.mpr hx0)
                  linarith
                exact hmul.trans (le_value_roundUp_mul p b c)
            | .negInf, _ | _, .negInf | .posInf, _ | _, .posInf =>
                simp only [EBound.toEReal_finite, BinaryGrid.value_zero]
                exact_mod_cast mul_nonpos_of_nonpos_of_nonneg hx0 hy0
          · simp only [hpm, Bool.false_eq_true, ↓reduceIte]
            split
            · exact mem_mulFiniteSignRay hx hy
            · rw [mul_comm]
              exact mem_mulFiniteSignRay hy hx
            · exact mem_realLine p (x * y)

theorem mem_recip {p : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) :
    mem p x⁻¹ (recip p I) := by
  unfold recip
  by_cases hemp : I.isEmpty = true
  · exact False.elim (not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  match I with
  | ⟨.finite a, .finite b⟩ =>
      dsimp only
      by_cases hsign : (Int.blt' 0 a || Int.blt' b 0) = true
      · simp only [hsign, ↓reduceIte, Z.shiftLeft_eq]
        have hax : BinaryGrid.value p a ≤ x := by have := hx.1; simp at this; exact this
        have hxb : x ≤ BinaryGrid.value p b := by have := hx.2; simp at this; exact this
        have hinv_le : ∀ {z : Int}, z ≠ 0 →
            BinaryGrid.value p (BinaryGrid.divBounds ((BinaryGrid.scale p) <<< p) z).lo ≤
              (BinaryGrid.value p z)⁻¹ ∧
            (BinaryGrid.value p z)⁻¹ ≤
              BinaryGrid.value p (BinaryGrid.divBounds ((BinaryGrid.scale p) <<< p) z).hi := by
          intro z hz
          have hdb := BinaryGrid.divBounds_shiftLeft_bounds (α := ℝ) p (BinaryGrid.scale p) z hz
          have hinv : (BinaryGrid.value p z)⁻¹ = (BinaryGrid.scale p : ℝ) / (z : ℝ) := by
            simp [BinaryGrid.value]
          rwa [hinv]
        simp only [Bool.or_eq_true, Int.blt'_eq_true] at hsign
        rcases hsign with ha | hb
        · have ha0 : (0 : ℝ) < BinaryGrid.value p a := by
            simpa [BinaryGrid.value_zero] using (BinaryGrid.value_lt_value_iff p 0 a).2 ha
          have hx0 : 0 < x := lt_of_lt_of_le ha0 hax
          have hb0 : (0 : ℝ) < BinaryGrid.value p b := lt_of_lt_of_le hx0 hxb
          have hbnz : b ≠ 0 := by
            intro h0; subst h0; simp [BinaryGrid.value_zero] at hb0
          refine ⟨?_, ?_⟩
          · simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
            exact (hinv_le hbnz).1.trans (inv_anti₀ hx0 hxb)
          · simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
            exact (inv_anti₀ ha0 hax).trans (hinv_le (ne_of_gt ha)).2
        · have hb0 : BinaryGrid.value p b < 0 := by
            simpa [BinaryGrid.value_zero] using (BinaryGrid.value_lt_value_iff p b 0).2 hb
          have hx0 : x < 0 := lt_of_le_of_lt hxb hb0
          have ha0 : BinaryGrid.value p a < 0 := lt_of_le_of_lt hax hx0
          have hanz : a ≠ 0 := by
            intro h0; subst h0; simp [BinaryGrid.value_zero] at ha0
          refine ⟨?_, ?_⟩
          · simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
            have hle : (BinaryGrid.value p b)⁻¹ ≤ x⁻¹ := by
              have := inv_anti₀ (neg_pos.mpr hb0) (neg_le_neg hxb)
              simpa using neg_le_neg this
            exact (hinv_le (ne_of_lt hb)).1.trans hle
          · simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
            have hle : x⁻¹ ≤ (BinaryGrid.value p a)⁻¹ := by
              have := inv_anti₀ (neg_pos.mpr hx0) (neg_le_neg hax)
              simpa using neg_le_neg this
            exact hle.trans (hinv_le hanz).2
      · simp only [hsign, Bool.false_eq_true, ↓reduceIte]
        exact mem_realLine p x⁻¹
  | ⟨.finite a, .posInf⟩ =>
      dsimp only
      by_cases ha : Int.blt' 0 a = true
      · simp only [ha, ↓reduceIte, Z.shiftLeft_eq]
        have ha' : 0 < a := by simpa [Int.blt'_eq_true] using ha
        have hax : BinaryGrid.value p a ≤ x := by
          have := hx.1; simp at this; exact this
        have ha0 : (0 : ℝ) < BinaryGrid.value p a := by
          simpa [BinaryGrid.value_zero] using (BinaryGrid.value_lt_value_iff p 0 a).2 ha'
        have hx0 : 0 < x := lt_of_lt_of_le ha0 hax
        refine ⟨?_, ?_⟩
        · simp only [EBound.toEReal_finite, BinaryGrid.value_zero]
          exact_mod_cast inv_nonneg.mpr hx0.le
        · simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
          have hdb := BinaryGrid.divBounds_shiftLeft_bounds (α := ℝ) p (BinaryGrid.scale p) a
            (ne_of_gt ha')
          have hinv : (BinaryGrid.value p a)⁻¹ = (BinaryGrid.scale p : ℝ) / (a : ℝ) := by
            simp [BinaryGrid.value]
          calc x⁻¹ ≤ (BinaryGrid.value p a)⁻¹ := inv_anti₀ ha0 hax
            _ = (BinaryGrid.scale p : ℝ) / (a : ℝ) := hinv
            _ ≤ BinaryGrid.value p (BinaryGrid.divBounds ((BinaryGrid.scale p) <<< p) a).hi := hdb.2
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact mem_realLine p x⁻¹
  | ⟨.negInf, .finite b⟩ =>
      dsimp only
      by_cases hb : Int.blt' b 0 = true
      · simp only [hb, ↓reduceIte, Z.shiftLeft_eq]
        have hb' : b < 0 := by simpa [Int.blt'_eq_true] using hb
        have hxb : x ≤ BinaryGrid.value p b := by
          have := hx.2; simp at this; exact this
        have hb0 : BinaryGrid.value p b < 0 := by
          simpa [BinaryGrid.value_zero] using (BinaryGrid.value_lt_value_iff p b 0).2 hb'
        have hx0 : x < 0 := lt_of_le_of_lt hxb hb0
        refine ⟨?_, ?_⟩
        · simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
          have hdb := BinaryGrid.divBounds_shiftLeft_bounds (α := ℝ) p (BinaryGrid.scale p) b
            (ne_of_lt hb')
          have hinv : (BinaryGrid.value p b)⁻¹ = (BinaryGrid.scale p : ℝ) / (b : ℝ) := by
            simp [BinaryGrid.value]
          calc BinaryGrid.value p (BinaryGrid.divBounds ((BinaryGrid.scale p) <<< p) b).lo
              ≤ (BinaryGrid.scale p : ℝ) / (b : ℝ) := hdb.1
            _ = (BinaryGrid.value p b)⁻¹ := hinv.symm
            _ ≤ x⁻¹ := by
                have := inv_anti₀ (neg_pos.mpr hb0) (neg_le_neg hxb)
                simpa using neg_le_neg this
        · simp only [EBound.toEReal_finite, BinaryGrid.value_zero]
          exact_mod_cast inv_nonpos.mpr hx0.le
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact mem_realLine p x⁻¹
  | ⟨.negInf, .posInf⟩ | ⟨.negInf, .negInf⟩ | ⟨.posInf, _⟩ | ⟨.finite _, .negInf⟩ =>
      exact mem_realLine p x⁻¹

theorem mem_div {p : Nat} {x y : ℝ} {I J : SInterval}
    (hx : mem p x I) (hy : mem p y J) : mem p (x / y) (div p I J) := by
  unfold div
  by_cases hemp : (I.isEmpty || J.isEmpty) = true
  · rcases Bool.or_eq_true_iff.1 hemp with hI | hJ
    · exact False.elim (not_mem_of_isEmpty hI hx)
    · exact False.elim (not_mem_of_isEmpty hJ hy)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i a b c d
    split
    · rename_i res hdiv
      rw [mem_ofGrid_iff]
      exact BinaryGrid.containsReal_div? p hdiv
        ((mem_ofGrid_iff p x ⟨a, b⟩).1 hx)
        ((mem_ofGrid_iff p y ⟨c, d⟩).1 hy)
    · exact mem_realLine p (x / y)
  · rw [div_eq_mul_inv]
    exact mem_mul hx (mem_recip hy)

theorem mem_pow {p : Nat} {x : ℝ} {I : SInterval} (hx : mem p x I) (n : Nat) :
    mem p (x ^ n) (pow p I n) := by
  match n with
  | 0 =>
      unfold pow
      by_cases hemp : I.isEmpty = true
      · exact False.elim (not_mem_of_isEmpty hemp hx)
      · simpa [hemp] using mem_ofInt p 1
  | 1 => simpa [pow] using hx
  | n + 2 =>
      unfold pow
      by_cases hemp : I.isEmpty = true
      · exact False.elim (not_mem_of_isEmpty hemp hx)
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i a b
        rw [mem_ofGrid_iff]
        by_cases hk : n + 2 = 2
        · simp only [hk, ↓reduceIte]
          exact BinaryGrid.containsReal_square p ((mem_ofGrid_iff p x ⟨a, b⟩).1 hx)
        · simp only [hk, ↓reduceIte]
          exact BinaryGrid.containsReal_pow p ((mem_ofGrid_iff p x ⟨a, b⟩).1 hx) (n + 2)
      · set k := n + 2
        by_cases heven : k % 2 = 0
        · simp only [heven, ↓reduceIte]
          have hpow_nn : 0 ≤ x ^ k := (Nat.even_iff.mpr heven).pow_nonneg x
          by_cases hnn : I.lo.isNonneg = true
          · simp only [hnn, ↓reduceIte]
            have hx0 := nonneg_of_isNonneg hnn hx
            match hIlo : I.lo with
            | .finite a =>
                refine ⟨?_, by simp⟩
                simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
                have ha : 0 ≤ BinaryGrid.value p a := by
                  simp [hIlo, EBound.isNonneg, Int.ble'_eq_true] at hnn
                  simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p 0 a).2 hnn
                have hax : BinaryGrid.value p a ≤ x := by
                  have := hx.1; simp [hIlo] at this; exact this
                have hp := BinaryGrid.containsReal_pow p
                  (I := ⟨a, a⟩) (x := BinaryGrid.value p a)
                  (by simp [BinaryGrid.containsReal_iff]) k
                rw [BinaryGrid.containsReal_iff] at hp
                exact hp.1.trans (pow_le_pow_left₀ ha hax k)
            | .negInf | .posInf =>
                refine ⟨?_, by simp [nonnegRay]⟩
                simp only [nonnegRay, EBound.toEReal_finite, BinaryGrid.value_zero]
                exact_mod_cast hpow_nn
          · simp only [hnn, Bool.false_eq_true, ↓reduceIte]
            by_cases hnp : I.hi.isNonpos = true
            · simp only [hnp, ↓reduceIte]
              have hx0 := nonpos_of_isNonpos hnp hx
              match hIhi : I.hi with
              | .finite b =>
                  refine ⟨?_, by simp⟩
                  simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
                  have hb : BinaryGrid.value p b ≤ 0 := by
                    simp [hIhi, EBound.isNonpos, Int.ble'_eq_true] at hnp
                    simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff p b 0).2 hnp
                  have hxb : x ≤ BinaryGrid.value p b := by
                    have := hx.2; simp [hIhi] at this; exact this
                  have hp := BinaryGrid.containsReal_pow p
                    (I := ⟨b, b⟩) (x := BinaryGrid.value p b)
                    (by simp [BinaryGrid.containsReal_iff]) k
                  rw [BinaryGrid.containsReal_iff] at hp
                  have hmono : (BinaryGrid.value p b) ^ k ≤ x ^ k := by
                    have hev := Nat.even_iff.mpr heven
                    rw [← hev.neg_pow (BinaryGrid.value p b), ← hev.neg_pow x]
                    exact pow_le_pow_left₀ (neg_nonneg.mpr hb) (neg_le_neg hxb) k
                  exact hp.1.trans hmono
              | .negInf | .posInf =>
                  refine ⟨?_, by simp [nonnegRay]⟩
                  simp only [nonnegRay, EBound.toEReal_finite, BinaryGrid.value_zero]
                  exact_mod_cast hpow_nn
            · simp only [hnp, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, by simp [nonnegRay]⟩
              simp only [nonnegRay, EBound.toEReal_finite, BinaryGrid.value_zero]
              exact_mod_cast hpow_nn
        · simp only [heven, ↓reduceIte]
          have hodd : Odd k := Nat.odd_iff.mpr (by omega)
          match I with
          | ⟨.finite a, .posInf⟩ =>
            refine ⟨?_, by simp⟩
            simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
            have hax : BinaryGrid.value p a ≤ x := by
              have := hx.1; simp at this; exact this
            have hp := BinaryGrid.containsReal_pow p
              (I := ⟨a, a⟩) (x := BinaryGrid.value p a)
              (by simp [BinaryGrid.containsReal_iff]) k
            rw [BinaryGrid.containsReal_iff] at hp
            exact hp.1.trans (hodd.pow_le_pow.mpr hax)
          | ⟨.negInf, .finite b⟩ =>
            refine ⟨by simp, ?_⟩
            simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
            have hxb : x ≤ BinaryGrid.value p b := by
              have := hx.2; simp at this; exact this
            have hp := BinaryGrid.containsReal_pow p
              (I := ⟨b, b⟩) (x := BinaryGrid.value p b)
              (by simp [BinaryGrid.containsReal_iff]) k
            rw [BinaryGrid.containsReal_iff] at hp
            exact (hodd.pow_le_pow.mpr hxb).trans hp.2
          | ⟨.finite _, .finite _⟩ | ⟨.negInf, .posInf⟩ | ⟨.negInf, .negInf⟩ |
            ⟨.posInf, _⟩ | ⟨.finite _, .negInf⟩ => exact mem_realLine p (x ^ k)

theorem mem_mulPow2 {p : Nat} {x : ℝ} {I : SInterval} (k : Int) (hx : mem p x I) :
    mem p (x * (2 : ℝ) ^ k) (mulPow2 k I) := by
  unfold mulPow2
  by_cases hemp : I.isEmpty = true
  · exact False.elim (not_mem_of_isEmpty hemp hx)
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  cases k with
  | ofNat m =>
      dsimp only
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
      have hzpow : (2 : ℝ) ^ (Int.ofNat m) = (2 : ℝ) ^ m := by
        rw [Int.ofNat_eq_natCast, zpow_natCast]
      rw [hzpow]
      refine ⟨?_, ?_⟩
      · match hIlo : I.lo with
        | .negInf => simp
        | .posInf => have := hx.1; simp [hIlo] at this
        | .finite a =>
            simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff, Z.shiftLeft_eq]
            have hax : BinaryGrid.value p a ≤ x := by
              have := hx.1; simp [hIlo] at this; exact this
            have hval : BinaryGrid.value p (a <<< m) = BinaryGrid.value p a * (2 : ℝ) ^ m := by
              simp [BinaryGrid.value, Int.shiftLeft_eq, mul_div_right_comm]
            rw [hval]
            exact mul_le_mul_of_nonneg_right hax hpos
      · match hIhi : I.hi with
        | .posInf => simp
        | .negInf => have := hx.2; simp [hIhi] at this
        | .finite b =>
            simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff, Z.shiftLeft_eq]
            have hxb : x ≤ BinaryGrid.value p b := by
              have := hx.2; simp [hIhi] at this; exact this
            have hval : BinaryGrid.value p (b <<< m) = BinaryGrid.value p b * (2 : ℝ) ^ m := by
              simp [BinaryGrid.value, Int.shiftLeft_eq, mul_div_right_comm]
            rw [hval]
            exact mul_le_mul_of_nonneg_right hxb hpos
  | negSucc m =>
      dsimp only
      set s := m + 1
      have hzpow : (2 : ℝ) ^ (Int.negSucc m) = ((2 : ℝ) ^ s)⁻¹ := by
        rw [zpow_negSucc]
      rw [hzpow, ← div_eq_mul_inv]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      have hscale : (BinaryGrid.scale (p + s) : ℝ) = BinaryGrid.scale p * (2 : ℝ) ^ s := by
        simp [BinaryGrid.scale_eq_pow, pow_add]
      refine ⟨?_, ?_⟩
      · match hIlo : I.lo with
        | .negInf => simp
        | .posInf => have := hx.1; simp [hIlo] at this
        | .finite a =>
            simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
            have hax : BinaryGrid.value p a ≤ x := by
              have := hx.1; simp [hIlo] at this; exact this
            have hc := BinaryGrid.containsReal_coarsen (shift := s) (precision := p)
              (I := FloatLib.Numerics.Interval.point a) (x := BinaryGrid.value (p + s) a)
              (by simp [BinaryGrid.containsReal_iff, FloatLib.Numerics.Interval.point])
            rw [BinaryGrid.containsReal_iff] at hc
            have hval : BinaryGrid.value (p + s) a = BinaryGrid.value p a / (2 : ℝ) ^ s := by
              simp only [BinaryGrid.value, hscale]
              field_simp
            rw [hval] at hc
            exact hc.1.trans (div_le_div_of_nonneg_right hax hpos.le)
      · match hIhi : I.hi with
        | .posInf => simp
        | .negInf => have := hx.2; simp [hIhi] at this
        | .finite b =>
            simp only [EBound.toEReal_finite, EReal.coe_le_coe_iff]
            have hxb : x ≤ BinaryGrid.value p b := by
              have := hx.2; simp [hIhi] at this; exact this
            have hc := BinaryGrid.containsReal_coarsen (shift := s) (precision := p)
              (I := FloatLib.Numerics.Interval.point b) (x := BinaryGrid.value (p + s) b)
              (by simp [BinaryGrid.containsReal_iff, FloatLib.Numerics.Interval.point])
            rw [BinaryGrid.containsReal_iff] at hc
            have hval : BinaryGrid.value (p + s) b = BinaryGrid.value p b / (2 : ℝ) ^ s := by
              simp only [BinaryGrid.value, hscale]
              field_simp
            rw [hval] at hc
            exact (div_le_div_of_nonneg_right hxb hpos.le).trans hc.2

/-- Coarsen an `SInterval` from precision `p + k` down to `p`, rounding outward. -/
def coarsen (k : Nat) (I : SInterval) : SInterval :=
  let lo := match I.lo with
    | .negInf => .negInf
    | .finite z => .finite (BinaryGrid.roundDown k z)
    | .posInf => .posInf
  let hi := match I.hi with
    | .negInf => .negInf
    | .finite z => .finite (BinaryGrid.roundUp k z)
    | .posInf => .posInf
  ⟨lo, hi⟩

theorem mem_coarsen {p k : Nat} {x : ℝ} {I : SInterval} (hx : SInterval.mem (p + k) x I) :
    SInterval.mem p x (coarsen k I) := by
  rcases hx with ⟨hlo, hhi⟩
  refine ⟨?_, ?_⟩
  · cases hIlo : I.lo with
    | negInf => simp [coarsen, hIlo]
    | posInf => simp [hIlo] at hlo
    | finite a =>
        simp only [coarsen, hIlo, EBound.toEReal_finite, EReal.coe_le_coe_iff]
        simp only [hIlo, EBound.toEReal_finite, EReal.coe_le_coe_iff] at hlo
        have hc := BinaryGrid.containsReal_coarsen (shift := k) (precision := p)
          (I := FloatLib.Numerics.Interval.point a) (x := BinaryGrid.value (p + k) a)
          (by simp [BinaryGrid.containsReal_iff, FloatLib.Numerics.Interval.point])
        rw [BinaryGrid.containsReal_iff] at hc
        exact hc.1.trans hlo
  · cases hIhi : I.hi with
    | posInf => simp [coarsen, hIhi]
    | negInf => simp [hIhi] at hhi
    | finite b =>
        simp only [coarsen, hIhi, EBound.toEReal_finite, EReal.coe_le_coe_iff]
        simp only [hIhi, EBound.toEReal_finite, EReal.coe_le_coe_iff] at hhi
        have hc := BinaryGrid.containsReal_coarsen (shift := k) (precision := p)
          (I := FloatLib.Numerics.Interval.point b) (x := BinaryGrid.value (p + k) b)
          (by simp [BinaryGrid.containsReal_iff, FloatLib.Numerics.Interval.point])
        rw [BinaryGrid.containsReal_iff] at hc
        exact hhi.trans hc.2

end SInterval
end Smooth
