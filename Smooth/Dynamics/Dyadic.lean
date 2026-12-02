module

public import Smooth.Dynamics.Flow
public import FloatLib.Numerics.Enclosure.Interval.BinaryGridProof

@[expose] public section

/-!
# Fixed-Point Dyadic Balls and Affine Forms (`Smooth.Dynamics.Dyadic`)

Binary-grid arithmetic helpers (`nval`, shift/div rounding lemmas), fixed-point dyadic balls
(`BallZ`), and fixed-point dyadic affine forms (`Aff`) with soundness proofs.
-/

namespace Smooth.Dynamics.Zonotope

open Set Smooth.Multi Smooth.Dynamics.Flow
open scoped Nat
open FloatLib.Numerics.Kernel
open FloatLib.Numerics.Interval.BinaryGrid

/-! ### Grid arithmetic helpers -/

/-- Real value of a nonnegative natural radius on grid `2⁻ᵖ`. -/
noncomputable abbrev nval (p : ℕ) (r : ℕ) : ℝ := value p (Int.ofNat r)

theorem value_nonneg_of_nat (p r : ℕ) : 0 ≤ nval p r := by
  unfold nval value
  have hs : (0 : ℝ) < scale p := by exact_mod_cast scale_pos p
  rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  positivity

theorem nval_zero (p : ℕ) : nval p 0 = 0 := by simp [nval]

@[simp] theorem nval_add (p a b : ℕ) : nval p (a + b) = nval p a + nval p b := by
  change value p ((a : ℤ) + (b : ℤ)) = _
  exact value_add p a b

@[simp] theorem nval_natAdd (p a b : ℕ) : nval p (Nat.add a b) = nval p a + nval p b :=
  nval_add p a b

theorem nval_le_iff (p a b : ℕ) : nval p a ≤ nval p b ↔ a ≤ b := by
  simp [nval, value_le_value_iff]

theorem value_natAbs (p : ℕ) (z : ℤ) : |value p z| = nval p (Z.natAbs z) := by
  rw [Z.natAbs_eq]
  unfold nval value
  have hs : (0 : ℝ) < scale p := by exact_mod_cast scale_pos p
  rw [abs_div, abs_of_pos hs]
  congr 1
  rw [Int.ofNat_eq_natCast, Int.cast_natCast, ← Int.cast_abs]
  exact congrArg Int.cast (Int.abs_eq_natAbs z)

theorem abs_sub_value_shiftRight_le_gen (p k : ℕ) (z : ℤ) :
    |value (p + k) z - value p (Z.shiftRight z k)| ≤ nval p 1 := by
  rw [Z.shiftRight_eq, Int.shiftRight_eq_div_pow]
  have hk : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  have hlo : (z / (2 : ℤ) ^ k) * (2 : ℤ) ^ k ≤ z := Int.ediv_mul_le z (ne_of_gt hk)
  have hhi : z < (z / (2 : ℤ) ^ k + 1) * (2 : ℤ) ^ k := by
    have hmod := Int.emod_lt_of_pos z hk
    have hdm := Int.mul_ediv_add_emod z ((2 : ℤ) ^ k)
    linarith
  have hloR : ((z / (2 : ℤ) ^ k : ℤ) : ℝ) * (2 : ℝ) ^ k ≤ (z : ℝ) := by exact_mod_cast hlo
  have hhiR : (z : ℝ) ≤ (((z / (2 : ℤ) ^ k : ℤ) : ℝ) + 1) * (2 : ℝ) ^ k := by
    exact_mod_cast hhi.le
  have hsp : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hsk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hv1 : value (p + k) z = (z : ℝ) / ((2 : ℝ) ^ p * (2 : ℝ) ^ k) := by
    simp [value, scale_eq_pow, pow_add]
  have hv2 : value p (z / ((2 ^ k : ℕ) : ℤ)) = ((z / (2 : ℤ) ^ k : ℤ) : ℝ) / (2 : ℝ) ^ p := by
    simp [value, scale_eq_pow]
  have hv3 : nval p 1 = 1 / (2 : ℝ) ^ p := by
    simp [nval, value, scale_eq_pow]
  rw [hv1, hv2, hv3, abs_le]
  constructor
  · have : ((z / (2 : ℤ) ^ k : ℤ) : ℝ) / (2 : ℝ) ^ p ≤
        (z : ℝ) / ((2 : ℝ) ^ p * (2 : ℝ) ^ k) := by
      rw [div_le_div_iff₀ hsp (mul_pos hsp hsk)]
      nlinarith
    linarith [div_pos one_pos hsp]
  · have : (z : ℝ) / ((2 : ℝ) ^ p * (2 : ℝ) ^ k) ≤
        (((z / (2 : ℤ) ^ k : ℤ) : ℝ) + 1) / (2 : ℝ) ^ p := by
      rw [div_le_div_iff₀ (mul_pos hsp hsk) hsp]
      nlinarith
    linarith [add_div ((z / (2 : ℤ) ^ k : ℤ) : ℝ) 1 ((2 : ℝ) ^ p)]

theorem abs_sub_value_shiftRight_le (p : ℕ) (z : ℤ) :
    |value (p + p) z - value p (Z.shiftRight z p)| ≤ nval p 1 :=
  abs_sub_value_shiftRight_le_gen p p z

theorem value_le_nval_ceilShift_gen (p k n : ℕ) :
    value (p + k) (Int.ofNat n) ≤ nval p (ceilShift n k) := by
  rw [ceilShift_eq]
  have hle : n ≤ 2 ^ k * ceilDiv n (2 ^ k) := le_mul_ceilDiv (by positivity)
  have hleR : (n : ℝ) ≤ (2 : ℝ) ^ k * (ceilDiv n (2 ^ k) : ℝ) := by exact_mod_cast hle
  have hsp : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hsk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  simp only [nval, value, scale_eq_pow, pow_add, Int.ofNat_eq_natCast, Int.cast_natCast,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [div_le_div_iff₀ (mul_pos hsp hsk) hsp]
  nlinarith

theorem value_le_nval_ceilShift (p n : ℕ) :
    value (p + p) (Int.ofNat n) ≤ nval p (ceilShift n p) :=
  value_le_nval_ceilShift_gen p p n

theorem abs_div_sub_floorDiv_le (p : ℕ) (z : ℤ) {k : ℕ} (hk : 0 < k) :
    |value p z / (k : ℝ) - value p (Z.floorDiv z k)| ≤ nval p 1 := by
  rw [Z.floorDiv_eq]
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hlo : (z / (k : ℤ)) * (k : ℤ) ≤ z := Int.ediv_mul_le z (ne_of_gt hkZ)
  have hhi : z < (z / (k : ℤ) + 1) * (k : ℤ) := by
    have hmod := Int.emod_lt_of_pos z hkZ
    have hdm := Int.mul_ediv_add_emod z (k : ℤ)
    linarith
  have hloR : ((z / (k : ℤ) : ℤ) : ℝ) * (k : ℝ) ≤ (z : ℝ) := by exact_mod_cast hlo
  have hhiR : (z : ℝ) ≤ (((z / (k : ℤ) : ℤ) : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hhi.le
  have hs : (0 : ℝ) < scale p := by exact_mod_cast scale_pos p
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  simp only [nval, value, Int.ofNat_eq_natCast]
  rw [div_div, abs_le]
  constructor
  · have : ((z / (k : ℤ) : ℤ) : ℝ) / (scale p : ℝ) ≤ (z : ℝ) / ((scale p : ℝ) * (k : ℝ)) := by
      rw [div_le_div_iff₀ hs (mul_pos hs hkR)]
      nlinarith
    linarith [div_pos one_pos hs]
  · have : (z : ℝ) / ((scale p : ℝ) * (k : ℝ)) ≤
        (((z / (k : ℤ) : ℤ) : ℝ) + 1) / (scale p : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hs hkR) hs]
      nlinarith
    linarith [add_div ((z / (k : ℤ) : ℤ) : ℝ) 1 (scale p : ℝ)]

theorem nval_div_le_ceilDiv (p n : ℕ) {k : ℕ} (hk : 0 < k) :
    nval p n / (k : ℝ) ≤ nval p (ceilDiv n k) := by
  have hle : n ≤ k * ceilDiv n k := le_mul_ceilDiv hk
  have hleR : (n : ℝ) ≤ (k : ℝ) * (ceilDiv n k : ℝ) := by exact_mod_cast hle
  have hs : (0 : ℝ) < scale p := by exact_mod_cast scale_pos p
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  simp only [nval, value, Int.ofNat_eq_natCast, Int.cast_natCast]
  rw [div_div, div_le_div_iff₀ (mul_pos hs hkR) hs]
  nlinarith

/-! ### Fixed-point dyadic balls (`BallZ`) -/

/-- A dyadic ball with center `c / 2^p` and nonnegative radius `r / 2^p`. -/
structure BallZ where
  c : Int
  r : Nat
  deriving DecidableEq, Repr

namespace BallZ

/-- Membership of a real value in a dyadic ball at grid precision `p`. -/
def Mem (p : ℕ) (b : BallZ) (v : ℝ) : Prop :=
  |v - value p b.c| ≤ nval p b.r

/-- Exact zero ball. -/
def zero : BallZ := ⟨0, 0⟩

/-- Exact integer constant on grid `p`. -/
def ofInt (p : ℕ) (k : Int) : BallZ := ⟨Z.shiftLeft k p, 0⟩

/-- Sound enclosure of a rational `q` on grid `p` (width at most 1 ULP). -/
def ofRat (p : ℕ) (q : ℚ) : BallZ :=
  let I := enclose p q
  ⟨I.lo, Z.toNat (Z.sub I.hi I.lo)⟩

/-- Exact negation. -/
def neg (a : BallZ) : BallZ := ⟨Z.neg a.c, a.r⟩

/-- Exact addition. -/
def add (a b : BallZ) : BallZ := ⟨Z.add a.c b.c, Nat.add a.r b.r⟩

/-- Exact subtraction. -/
def sub (a b : BallZ) : BallZ := ⟨Z.sub a.c b.c, Nat.add a.r b.r⟩

/-- Upper bound on `|v|` for `v ∈ a`, as a nonnegative grid integer. -/
def absUB (a : BallZ) : Nat := Nat.add (Z.natAbs a.c) a.r

/-- Rounded multiplication on grid `p`. -/
def mul (p : ℕ) (a b : BallZ) : BallZ :=
  let mc := Z.shiftRight (Z.mul a.c b.c) p
  let errNum := Nat.add
    (Nat.add (Nat.mul (Z.natAbs a.c) b.r) (Nat.mul (Z.natAbs b.c) a.r))
    (Nat.mul a.r b.r)
  ⟨mc, Nat.add (ceilShift errNum p) 1⟩

/-- Division by a positive natural number `k` on grid `p`. -/
def divNat (a : BallZ) (k : Nat) : BallZ :=
  ⟨Z.floorDiv a.c k, Nat.add (ceilDiv a.r k) 1⟩

theorem mem_zero (p : ℕ) : zero.Mem p 0 := by
  simp [Mem, zero, nval]

theorem mem_ofInt (p : ℕ) (k : Int) : (ofInt p k).Mem p (k : ℝ) := by
  simp only [Mem, ofInt, Z.shiftLeft_eq, nval_zero, abs_nonpos_iff, sub_eq_zero]
  have h := value_shiftLeft 0 p k
  have h0 : value 0 k = (k : ℝ) := by simp [value, scale_eq_pow]
  simpa [h0] using h.symm

theorem mem_ofRat (p : ℕ) (q : ℚ) : (ofRat p q).Mem p (q : ℝ) := by
  have hb := divBounds_shiftLeft_bounds (α := ℝ) p q.num (Int.ofNat q.den)
    (Int.ofNat_ne_zero.mpr q.den_nz)
  have hq : ((q.num : ℝ) / ((Int.ofNat q.den : ℤ) : ℝ)) = (q : ℝ) := by
    rw [Rat.cast_def]
    simp
  rw [hq] at hb
  have henc : enclose p q = divBounds (q.num <<< p) q.den := enclose_def p q
  have hlo : value p (enclose p q).lo ≤ (q : ℝ) := by
    simpa [henc, value] using hb.1
  have hhi : (q : ℝ) ≤ value p (enclose p q).hi := by
    simpa [henc, value] using hb.2
  have hle : (enclose p q).lo ≤ (enclose p q).hi :=
    (value_le_value_iff p _ _).mp (hlo.trans hhi)
  simp only [Mem, ofRat, Z.toNat_eq, Z.sub_eq]
  have hsub : Int.ofNat ((enclose p q).hi - (enclose p q).lo).toNat =
      (enclose p q).hi - (enclose p q).lo := by
    rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (by omega)]
  rw [nval, hsub, value_sub, abs_le]
  constructor <;> linarith

theorem mem_neg {p : ℕ} {a : BallZ} {v : ℝ} (h : a.Mem p v) : a.neg.Mem p (-v) := by
  simp only [Mem, neg, Z.neg_eq, value_neg] at *
  have e : -v - -value p a.c = -(v - value p a.c) := by ring
  rw [e, abs_neg]
  exact h

theorem mem_add {p : ℕ} {a b : BallZ} {u v : ℝ} (hu : a.Mem p u) (hv : b.Mem p v) :
    (a.add b).Mem p (u + v) := by
  simp only [Mem, add, Z.add_eq, value_add, nval_natAdd] at *
  have e : u + v - (value p a.c + value p b.c) = (u - value p a.c) + (v - value p b.c) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hu hv)

theorem mem_sub {p : ℕ} {a b : BallZ} {u v : ℝ} (hu : a.Mem p u) (hv : b.Mem p v) :
    (a.sub b).Mem p (u - v) := by
  simp only [Mem, sub, Z.sub_eq, value_sub, nval_natAdd] at *
  have e : u - v - (value p a.c - value p b.c) = (u - value p a.c) - (v - value p b.c) := by ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add hu hv)

theorem abs_le_absUB {p : ℕ} {a : BallZ} {v : ℝ} (h : a.Mem p v) :
    |v| ≤ nval p a.absUB := by
  simp only [Mem, absUB, nval_natAdd, ← value_natAbs] at *
  have e : v = (v - value p a.c) + value p a.c := by ring
  calc |v| = |(v - value p a.c) + value p a.c| := by rw [← e]
    _ ≤ |v - value p a.c| + |value p a.c| := abs_add_le _ _
    _ ≤ |value p a.c| + nval p a.r := by linarith

theorem mem_mul {p : ℕ} {a b : BallZ} {u v : ℝ} (hu : a.Mem p u) (hv : b.Mem p v) :
    (a.mul p b).Mem p (u * v) := by
  simp only [Mem, mul, nval_natAdd]
  have hmc : |value p a.c * value p b.c - value p (Z.shiftRight (Z.mul a.c b.c) p)| ≤ nval p 1 := by
    rw [Z.mul_eq, ← value_mul p a.c b.c]
    exact abs_sub_value_shiftRight_le p (a.c * b.c)
  have hquad : |u * v - value p a.c * value p b.c| ≤
      nval p (ceilShift
        (Nat.add (Nat.add (Nat.mul (Z.natAbs a.c) b.r) (Nat.mul (Z.natAbs b.c) a.r))
          (Nat.mul a.r b.r)) p) := by
    have e : u * v - value p a.c * value p b.c =
        (u - value p a.c) * value p b.c + value p a.c * (v - value p b.c) +
          (u - value p a.c) * (v - value p b.c) := by ring
    rw [e]
    have h1 : |(u - value p a.c) * value p b.c + value p a.c * (v - value p b.c) +
        (u - value p a.c) * (v - value p b.c)| ≤
        nval p a.r * |value p b.c| + |value p a.c| * nval p b.r + nval p a.r * nval p b.r := by
      calc _ ≤ |(u - value p a.c) * value p b.c| + |value p a.c * (v - value p b.c)| +
              |(u - value p a.c) * (v - value p b.c)| := abs_add_three _ _ _
        _ = |u - value p a.c| * |value p b.c| + |value p a.c| * |v - value p b.c| +
              |u - value p a.c| * |v - value p b.c| := by simp only [abs_mul]
        _ ≤ nval p a.r * |value p b.c| + |value p a.c| * nval p b.r +
              nval p a.r * nval p b.r := by
            have ha0 : 0 ≤ nval p a.r := value_nonneg_of_nat p a.r
            have hb0 : 0 ≤ nval p b.r := value_nonneg_of_nat p b.r
            have hu' : |u - value p a.c| ≤ nval p a.r := hu
            have hv' : |v - value p b.c| ≤ nval p b.r := hv
            gcongr
    have h2 : nval p a.r * |value p b.c| + |value p a.c| * nval p b.r + nval p a.r * nval p b.r =
        value (p + p) (Int.ofNat (Nat.add
          (Nat.add (Nat.mul (Z.natAbs a.c) b.r) (Nat.mul (Z.natAbs b.c) a.r))
          (Nat.mul a.r b.r))) := by
      rw [value_natAbs, value_natAbs]
      simp only [nval, ← value_mul, ← value_add]
      congr 1
      simp only [Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_natCast]
      push_cast
      ring
    exact (h1.trans_eq h2).trans (value_le_nval_ceilShift p _)
  have e : u * v - value p (Z.shiftRight (Z.mul a.c b.c) p) =
      (u * v - value p a.c * value p b.c) +
        (value p a.c * value p b.c - value p (Z.shiftRight (Z.mul a.c b.c) p)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hquad hmc)

theorem mem_divNat {p : ℕ} {a : BallZ} {v : ℝ} (h : a.Mem p v) {k : ℕ} (hk : 0 < k) :
    (a.divNat k).Mem p (v / (k : ℝ)) := by
  simp only [Mem, divNat, nval_natAdd]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have e : v / (k : ℝ) - value p (Z.floorDiv a.c k) =
      (v - value p a.c) / (k : ℝ) + (value p a.c / (k : ℝ) - value p (Z.floorDiv a.c k)) := by
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_div_sub_floorDiv_le p a.c hk))
  rw [abs_div, abs_of_pos hkR]
  exact (div_le_div_of_nonneg_right h hkR.le).trans (nval_div_le_ceilDiv p a.r hk)

end BallZ

/-! ### Fixed-point dyadic affine forms (`Aff`) -/

/-- A dyadic affine form `c/2^p + ∑_j (g_j/2^p) * ε_j ± r/2^p` over shared noise symbols `ε_j ∈ [-1, 1]`. -/
structure Aff where
  c : Int
  g : List Int
  r : Nat
  deriving DecidableEq, Repr

namespace Aff

/-- Evaluate the linear generator combination starting at noise index `k`. -/
noncomputable def evalG (p : ℕ) (ε : ℕ → ℝ) : ℕ → List Int → ℝ
  | _, [] => 0
  | k, x :: xs => value p x * ε k + evalG p ε (k + 1) xs

/-- Sum of absolute values of generator coefficients. -/
def sumAbs : List Int → Nat
  | [] => 0
  | x :: xs => Nat.add (Z.natAbs x) (sumAbs xs)

/-- Total radius of an affine form around its center. -/
def rad (a : Aff) : Nat := Nat.add (sumAbs a.g) a.r

/-- Membership of `v` in an affine form at precision `p` and noise assignment `ε`. -/
def Mem (p : ℕ) (ε : ℕ → ℝ) (a : Aff) (v : ℝ) : Prop :=
  |v - (value p a.c + evalG p ε 0 a.g)| ≤ nval p a.r

/-- Exact zero affine form. -/
def zero : Aff := ⟨0, [], 0⟩

/-- Lift a `BallZ` to a constant (generator-free) affine form. -/
def ofBallZ (b : BallZ) : Aff := ⟨b.c, [], b.r⟩

/-- Project an affine form to its bounding `BallZ`. -/
def toBallZ (a : Aff) : BallZ := ⟨a.c, a.rad⟩

/-- Pointwise list negation. -/
def mapNeg : List Int → List Int
  | [] => []
  | x :: xs => Z.neg x :: mapNeg xs

/-- Pointwise list addition, padding the shorter list with zero. -/
def zipAdd : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => Z.add a b :: zipAdd as bs

/-- Pointwise list subtraction, padding the shorter list with zero. -/
def zipSub : List Int → List Int → List Int
  | [], bs => mapNeg bs
  | as, [] => as
  | a :: as, b :: bs => Z.sub a b :: zipSub as bs

/-- Scale a generator list by `s / 2^p`, returning the scaled list and its length in one pass. -/
def scaleGLen (p : ℕ) (s : Int) : List Int → List Int × Nat
  | [] => ([], 0)
  | x :: xs =>
      let (rest, n) := scaleGLen p s xs
      (Z.shiftRight (Z.mul s x) p :: rest, Nat.add n 1)

/-- Linear part of `Aff.mul`, returning the new generator list and its length in one pass. -/
def zipMulLinLen (p : ℕ) (ac bc : Int) : List Int → List Int → List Int × Nat
  | [], bs => scaleGLen p ac bs
  | as, [] => scaleGLen p bc as
  | a :: as, b :: bs =>
      let (rest, n) := zipMulLinLen p ac bc as bs
      (Z.shiftRight (Z.add (Z.mul ac b) (Z.mul bc a)) p :: rest, Nat.add n 1)

/-- Shift every generator right by `k` bits, returning the list and its length in one pass. -/
def mapShiftLen (k : ℕ) : List Int → List Int × Nat
  | [] => ([], 0)
  | x :: xs =>
      let (rest, n) := mapShiftLen k xs
      (Z.shiftRight x k :: rest, Nat.add n 1)

/-- Floor-divide every generator by `d`, returning the list and its length in one pass. -/
def mapFloorDivLen (d : ℕ) : List Int → List Int × Nat
  | [] => ([], 0)
  | x :: xs =>
      let (rest, n) := mapFloorDivLen d xs
      (Z.floorDiv x d :: rest, Nat.add n 1)

/-- Exact negation. -/
def neg (a : Aff) : Aff := ⟨Z.neg a.c, mapNeg a.g, a.r⟩

/-- Exact addition. -/
def add (a b : Aff) : Aff := ⟨Z.add a.c b.c, zipAdd a.g b.g, Nat.add a.r b.r⟩

/-- Exact subtraction. -/
def sub (a b : Aff) : Aff := ⟨Z.sub a.c b.c, zipSub a.g b.g, Nat.add a.r b.r⟩

/-- Affine multiplication on grid `p`. -/
def mul (p : ℕ) (a b : Aff) : Aff :=
  let mc := Z.shiftRight (Z.mul a.c b.c) p
  let (mg, lg) := zipMulLinLen p a.c b.c a.g b.g
  let errNum := Nat.add
    (Nat.add (Nat.mul (Z.natAbs a.c) b.r) (Nat.mul (Z.natAbs b.c) a.r))
    (Nat.mul a.rad b.rad)
  ⟨mc, mg, Nat.add (ceilShift errNum p) (Nat.add 1 lg)⟩

/-- Scalar multiplication of an affine form by a constant `BallZ` on grid `p`. -/
def mulBall (p : ℕ) (b : BallZ) (a : Aff) : Aff :=
  let mc := Z.shiftRight (Z.mul b.c a.c) p
  let (mg, lg) := scaleGLen p b.c a.g
  let errNum := Nat.add (Nat.mul (Z.natAbs b.c) a.r)
    (Nat.mul b.r (Nat.add (Z.natAbs a.c) a.rad))
  ⟨mc, mg, Nat.add (ceilShift errNum p) (Nat.add 1 lg)⟩

/-- Exact dyadic scaling by `2⁻ᵏ` (`k`-bit right shift) on grid `p`. -/
def shiftRight (k : ℕ) (a : Aff) : Aff :=
  let (mg, lg) := mapShiftLen k a.g
  ⟨Z.shiftRight a.c k, mg, Nat.add (ceilShift a.r k) (Nat.add 1 lg)⟩

/-- Division by a positive natural number `k`. -/
def divNat (a : Aff) (k : Nat) : Aff :=
  let (mg, lg) := mapFloorDivLen k a.g
  ⟨Z.floorDiv a.c k, mg, Nat.add (ceilDiv a.r k) (Nat.add 1 lg)⟩

/-! ### Soundness of `Aff` -/

theorem abs_evalG_le (p : ℕ) {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1) (k : ℕ) (g : List Int) :
    |evalG p ε k g| ≤ nval p (sumAbs g) := by
  induction g generalizing k with
  | nil => simp [evalG, sumAbs, nval]
  | cons x xs ih =>
      simp only [evalG, sumAbs, nval_natAdd, ← value_natAbs]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih (k + 1)))
      rw [abs_mul]
      calc |value p x| * |ε k| ≤ |value p x| * 1 :=
            mul_le_mul_of_nonneg_left (hε k) (abs_nonneg _)
        _ = |value p x| := mul_one _

theorem mem_toBallZ {p : ℕ} {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1) {a : Aff} {v : ℝ}
    (h : a.Mem p ε v) : a.toBallZ.Mem p v := by
  simp only [BallZ.Mem, toBallZ, rad, nval_natAdd]
  have e : v - value p a.c = (v - (value p a.c + evalG p ε 0 a.g)) + evalG p ε 0 a.g := by ring
  rw [e]
  calc _ ≤ |v - (value p a.c + evalG p ε 0 a.g)| + |evalG p ε 0 a.g| := abs_add_le _ _
    _ ≤ nval p a.r + nval p (sumAbs a.g) := add_le_add h (abs_evalG_le p hε 0 a.g)
    _ = nval p (sumAbs a.g) + nval p a.r := add_comm _ _

theorem mem_zero (p : ℕ) (ε : ℕ → ℝ) : zero.Mem p ε 0 := by
  simp [Mem, zero, evalG, nval]

theorem mem_ofBallZ {p : ℕ} (ε : ℕ → ℝ) {b : BallZ} {v : ℝ} (h : b.Mem p v) :
    (ofBallZ b).Mem p ε v := by
  simpa [Mem, ofBallZ, evalG, BallZ.Mem] using h

theorem evalG_mapNeg (p : ℕ) (ε : ℕ → ℝ) (k : ℕ) (g : List Int) :
    evalG p ε k (mapNeg g) = -evalG p ε k g := by
  induction g generalizing k with
  | nil => simp [mapNeg, evalG]
  | cons x xs ih =>
      simp only [mapNeg, evalG, Z.neg_eq, value_neg, ih]
      ring

theorem evalG_zipAdd (p : ℕ) (ε : ℕ → ℝ) (k : ℕ) (a b : List Int) :
    evalG p ε k (zipAdd a b) = evalG p ε k a + evalG p ε k b := by
  induction a generalizing b k with
  | nil => simp [zipAdd, evalG]
  | cons x xs ih =>
      cases b with
      | nil => simp [zipAdd, evalG]
      | cons y ys =>
          simp only [zipAdd, evalG, Z.add_eq, value_add, ih]
          ring

theorem evalG_zipSub (p : ℕ) (ε : ℕ → ℝ) (k : ℕ) (a b : List Int) :
    evalG p ε k (zipSub a b) = evalG p ε k a - evalG p ε k b := by
  induction a generalizing b k with
  | nil => simp [zipSub, evalG, evalG_mapNeg]
  | cons x xs ih =>
      cases b with
      | nil => simp [zipSub, evalG]
      | cons y ys =>
          simp only [zipSub, evalG, Z.sub_eq, value_sub, ih]
          ring

theorem mem_neg {p : ℕ} {ε : ℕ → ℝ} {a : Aff} {v : ℝ} (h : a.Mem p ε v) :
    a.neg.Mem p ε (-v) := by
  simp only [Mem, neg, Z.neg_eq, value_neg, evalG_mapNeg] at *
  have e : -v - (-value p a.c + -evalG p ε 0 a.g) = -(v - (value p a.c + evalG p ε 0 a.g)) := by
    ring
  rw [e, abs_neg]
  exact h

theorem mem_add {p : ℕ} {ε : ℕ → ℝ} {a b : Aff} {u v : ℝ}
    (hu : a.Mem p ε u) (hv : b.Mem p ε v) : (a.add b).Mem p ε (u + v) := by
  simp only [Mem, add, Z.add_eq, value_add, evalG_zipAdd, nval_natAdd] at *
  have e : u + v - (value p a.c + value p b.c + (evalG p ε 0 a.g + evalG p ε 0 b.g)) =
      (u - (value p a.c + evalG p ε 0 a.g)) + (v - (value p b.c + evalG p ε 0 b.g)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hu hv)

theorem mem_sub {p : ℕ} {ε : ℕ → ℝ} {a b : Aff} {u v : ℝ}
    (hu : a.Mem p ε u) (hv : b.Mem p ε v) : (a.sub b).Mem p ε (u - v) := by
  simp only [Mem, sub, Z.sub_eq, value_sub, evalG_zipSub, nval_natAdd] at *
  have e : u - v - (value p a.c - value p b.c + (evalG p ε 0 a.g - evalG p ε 0 b.g)) =
      (u - (value p a.c + evalG p ε 0 a.g)) - (v - (value p b.c + evalG p ε 0 b.g)) := by ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add hu hv)

private theorem abs_mapGLen_err (p : ℕ) {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1)
    (α : ℝ) (op : Int → Int) (mapFn : List Int → List Int × ℕ)
    (hnil : mapFn [] = ([], 0))
    (hcons : ∀ x xs, mapFn (x :: xs) = (op x :: (mapFn xs).1, (mapFn xs).2 + 1))
    (hstep : ∀ x, |α * value p x - value p (op x)| ≤ nval p 1)
    (k : ℕ) (g : List Int) :
    |α * evalG p ε k g - evalG p ε k (mapFn g).1| ≤ nval p (mapFn g).2 := by
  induction g generalizing k with
  | nil => simp [hnil, evalG, nval]
  | cons x xs ih =>
      rw [hcons]
      simp only [evalG]
      have e : α * (value p x * ε k + evalG p ε (k + 1) xs) -
          (value p (op x) * ε k + evalG p ε (k + 1) (mapFn xs).1) =
          (α * value p x - value p (op x)) * ε k +
          (α * evalG p ε (k + 1) xs - evalG p ε (k + 1) (mapFn xs).1) := by ring
      rw [e, nval_add, add_comm (nval p (mapFn xs).2) (nval p 1)]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih (k + 1)))
      rw [abs_mul]
      calc _ ≤ nval p 1 * 1 :=
            mul_le_mul (hstep x) (hε k) (abs_nonneg _) (value_nonneg_of_nat p 1)
        _ = nval p 1 := mul_one _

private theorem abs_scaleGLen_err (p : ℕ) {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1) (s : Int)
    (k : ℕ) (g : List Int) :
    |value p s * evalG p ε k g - evalG p ε k (scaleGLen p s g).1| ≤ nval p (scaleGLen p s g).2 :=
  abs_mapGLen_err p hε (value p s) (fun x => Z.shiftRight (Z.mul s x) p) (scaleGLen p s)
    rfl (fun _ _ => rfl)
    (fun x => by rw [← value_mul, Z.mul_eq]; exact abs_sub_value_shiftRight_le p (s * x)) k g

private theorem abs_zipMulLinLen_err (p : ℕ) {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1) (ac bc : Int)
    (k : ℕ) (a b : List Int) :
    |value p ac * evalG p ε k b + value p bc * evalG p ε k a -
        evalG p ε k (zipMulLinLen p ac bc a b).1| ≤ nval p (zipMulLinLen p ac bc a b).2 := by
  induction a generalizing b k with
  | nil =>
      simpa [zipMulLinLen, evalG] using abs_scaleGLen_err p hε ac k b
  | cons x xs ih =>
      cases b with
      | nil =>
          simpa [zipMulLinLen, evalG] using abs_scaleGLen_err p hε bc k (x :: xs)
      | cons y ys =>
          simp only [zipMulLinLen, evalG]
          have hterm : value p ac * value p y + value p bc * value p x =
              value (p + p) (ac * y + bc * x) := by
            rw [value_add, value_mul, value_mul]
          have hround : |value (p + p) (ac * y + bc * x) -
              value p (Z.shiftRight (Z.add (Z.mul ac y) (Z.mul bc x)) p)| ≤ nval p 1 := by
            rw [Z.add_eq, Z.mul_eq, Z.mul_eq]
            exact abs_sub_value_shiftRight_le p (ac * y + bc * x)
          have e : value p ac * (value p y * ε k + evalG p ε (k + 1) ys) +
              value p bc * (value p x * ε k + evalG p ε (k + 1) xs) -
              (value p (Z.shiftRight (Z.add (Z.mul ac y) (Z.mul bc x)) p) * ε k +
                evalG p ε (k + 1) (zipMulLinLen p ac bc xs ys).1) =
              (value (p + p) (ac * y + bc * x) -
                value p (Z.shiftRight (Z.add (Z.mul ac y) (Z.mul bc x)) p)) * ε k +
              (value p ac * evalG p ε (k + 1) ys + value p bc * evalG p ε (k + 1) xs -
                evalG p ε (k + 1) (zipMulLinLen p ac bc xs ys).1) := by
            rw [← hterm]
            ring
          rw [e, nval_natAdd, add_comm (nval p (zipMulLinLen p ac bc xs ys).2) (nval p 1)]
          refine (abs_add_le _ _).trans (add_le_add ?_ (ih (k + 1) ys))
          rw [abs_mul]
          calc _ ≤ nval p 1 * 1 :=
                mul_le_mul hround (hε k) (abs_nonneg _) (value_nonneg_of_nat p 1)
            _ = nval p 1 := mul_one _

theorem mem_mul {p : ℕ} {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1) {a b : Aff} {u v : ℝ}
    (hu : a.Mem p ε u) (hv : b.Mem p ε v) : (a.mul p b).Mem p ε (u * v) := by
  simp only [Mem, mul, nval_natAdd]
  set da : ℝ := u - (value p a.c + evalG p ε 0 a.g)
  set db : ℝ := v - (value p b.c + evalG p ε 0 b.g)
  set Da : ℝ := u - value p a.c
  set Db : ℝ := v - value p b.c
  have hDa : |Da| ≤ nval p a.rad := mem_toBallZ hε hu
  have hDb : |Db| ≤ nval p b.rad := mem_toBallZ hε hv
  have hmc : |value p a.c * value p b.c - value p (Z.shiftRight (Z.mul a.c b.c) p)| ≤ nval p 1 := by
    rw [Z.mul_eq, ← value_mul p a.c b.c]
    exact abs_sub_value_shiftRight_le p (a.c * b.c)
  have hlin := abs_zipMulLinLen_err p hε a.c b.c 0 a.g b.g
  have hquad : |value p a.c * db + value p b.c * da + Da * Db| ≤
      nval p (ceilShift
        (Nat.add (Nat.add (Nat.mul (Z.natAbs a.c) b.r) (Nat.mul (Z.natAbs b.c) a.r))
          (Nat.mul a.rad b.rad)) p) := by
    have h1 : |value p a.c * db + value p b.c * da + Da * Db| ≤
        |value p a.c| * nval p b.r + |value p b.c| * nval p a.r + nval p a.rad * nval p b.rad := by
      calc _ ≤ |value p a.c * db| + |value p b.c * da| + |Da * Db| := abs_add_three _ _ _
        _ = |value p a.c| * |db| + |value p b.c| * |da| + |Da| * |Db| := by simp only [abs_mul]
        _ ≤ |value p a.c| * nval p b.r + |value p b.c| * nval p a.r +
              nval p a.rad * nval p b.rad := by
            have h0a : 0 ≤ nval p a.rad := value_nonneg_of_nat p a.rad
            have h0b : 0 ≤ nval p b.rad := value_nonneg_of_nat p b.rad
            have hda : |da| ≤ nval p a.r := hu
            have hdb : |db| ≤ nval p b.r := hv
            gcongr
    have h2 : |value p a.c| * nval p b.r + |value p b.c| * nval p a.r +
        nval p a.rad * nval p b.rad =
        value (p + p) (Int.ofNat (Nat.add
          (Nat.add (Nat.mul (Z.natAbs a.c) b.r) (Nat.mul (Z.natAbs b.c) a.r))
          (Nat.mul a.rad b.rad))) := by
      rw [value_natAbs, value_natAbs]
      simp only [nval, ← value_mul, ← value_add]
      congr 1
    exact (h1.trans_eq h2).trans (value_le_nval_ceilShift p _)
  have e : u * v - (value p (Z.shiftRight (Z.mul a.c b.c) p) +
        evalG p ε 0 (zipMulLinLen p a.c b.c a.g b.g).1) =
      (value p a.c * db + value p b.c * da + Da * Db) +
        (value p a.c * value p b.c - value p (Z.shiftRight (Z.mul a.c b.c) p)) +
        (value p a.c * evalG p ε 0 b.g + value p b.c * evalG p ε 0 a.g -
          evalG p ε 0 (zipMulLinLen p a.c b.c a.g b.g).1) := by
    simp only [da, db, Da, Db]
    ring
  rw [e]
  calc _ ≤ |value p a.c * db + value p b.c * da + Da * Db| +
          |value p a.c * value p b.c - value p (Z.shiftRight (Z.mul a.c b.c) p)| +
          |value p a.c * evalG p ε 0 b.g + value p b.c * evalG p ε 0 a.g -
            evalG p ε 0 (zipMulLinLen p a.c b.c a.g b.g).1| := abs_add_three _ _ _
    _ ≤ _ := by linarith

theorem mem_mulBall {p : ℕ} {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1) {b : BallZ} {a : Aff} {u v : ℝ}
    (hb : b.Mem p u) (ha : a.Mem p ε v) : (a.mulBall p b).Mem p ε (u * v) := by
  simp only [Mem, mulBall, nval_natAdd]
  set da : ℝ := v - (value p a.c + evalG p ε 0 a.g)
  set db : ℝ := u - value p b.c
  have hv_ub : |v| ≤ nval p (Nat.add (Z.natAbs a.c) a.rad) :=
    BallZ.abs_le_absUB (mem_toBallZ hε ha)
  have hmc : |value p b.c * value p a.c - value p (Z.shiftRight (Z.mul b.c a.c) p)| ≤ nval p 1 := by
    rw [Z.mul_eq, ← value_mul p b.c a.c]
    exact abs_sub_value_shiftRight_le p (b.c * a.c)
  have hlin := abs_scaleGLen_err p hε b.c 0 a.g
  have herr : |value p b.c * da + db * v| ≤
      nval p (ceilShift
        (Nat.add (Nat.mul (Z.natAbs b.c) a.r) (Nat.mul b.r (Nat.add (Z.natAbs a.c) a.rad))) p) := by
    have h1 : |value p b.c * da + db * v| ≤
        |value p b.c| * nval p a.r + nval p b.r * nval p (Nat.add (Z.natAbs a.c) a.rad) := by
      calc _ ≤ |value p b.c * da| + |db * v| := abs_add_le _ _
        _ = |value p b.c| * |da| + |db| * |v| := by simp only [abs_mul]
        _ ≤ |value p b.c| * nval p a.r + nval p b.r * nval p (Nat.add (Z.natAbs a.c) a.rad) := by
            have h0 : 0 ≤ nval p b.r := value_nonneg_of_nat p b.r
            have hda : |da| ≤ nval p a.r := ha
            have hdb : |db| ≤ nval p b.r := hb
            gcongr
    have h2 : |value p b.c| * nval p a.r + nval p b.r * nval p (Nat.add (Z.natAbs a.c) a.rad) =
        value (p + p) (Int.ofNat (Nat.add (Nat.mul (Z.natAbs b.c) a.r)
          (Nat.mul b.r (Nat.add (Z.natAbs a.c) a.rad)))) := by
      rw [value_natAbs]
      simp only [nval, ← value_mul, ← value_add]
      congr 1
    exact (h1.trans_eq h2).trans (value_le_nval_ceilShift p _)
  have e : u * v - (value p (Z.shiftRight (Z.mul b.c a.c) p) +
        evalG p ε 0 (scaleGLen p b.c a.g).1) =
      (value p b.c * da + db * v) +
        (value p b.c * value p a.c - value p (Z.shiftRight (Z.mul b.c a.c) p)) +
        (value p b.c * evalG p ε 0 a.g - evalG p ε 0 (scaleGLen p b.c a.g).1) := by
    simp only [da, db]
    ring
  rw [e]
  calc _ ≤ |value p b.c * da + db * v| +
          |value p b.c * value p a.c - value p (Z.shiftRight (Z.mul b.c a.c) p)| +
          |value p b.c * evalG p ε 0 a.g - evalG p ε 0 (scaleGLen p b.c a.g).1| := abs_add_three _ _ _
    _ ≤ _ := by linarith

private theorem abs_div_pow2_sub_shiftRight_le (p k : ℕ) (z : ℤ) :
    |value p z / ((2 ^ k : ℕ) : ℝ) - value p (Z.shiftRight z k)| ≤ nval p 1 := by
  have h1 : value p z / ((2 ^ k : ℕ) : ℝ) = value (p + k) z := by
    unfold value
    rw [scale_eq_pow, scale_eq_pow, pow_add]
    push_cast
    ring
  rw [h1]
  exact abs_sub_value_shiftRight_le_gen p k z

private theorem abs_mapShiftLen_err (p k : ℕ) {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1)
    (idx : ℕ) (g : List Int) :
    |evalG p ε idx g / ((2 ^ k : ℕ) : ℝ) - evalG p ε idx (mapShiftLen k g).1| ≤
      nval p (mapShiftLen k g).2 := by
  have h := abs_mapGLen_err p hε (((2 ^ k : ℕ) : ℝ)⁻¹) (fun x => Z.shiftRight x k) (mapShiftLen k)
    rfl (fun _ _ => rfl)
    (fun x => by rw [inv_mul_eq_div]; exact abs_div_pow2_sub_shiftRight_le p k x) idx g
  rwa [inv_mul_eq_div] at h

theorem mem_shiftRight {p k : ℕ} {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1) {a : Aff} {v : ℝ}
    (h : a.Mem p ε v) : (a.shiftRight k).Mem p ε (v / ((2 ^ k : ℕ) : ℝ)) := by
  simp only [Mem, shiftRight, nval_natAdd]
  have hkpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have e : v / ((2 ^ k : ℕ) : ℝ) -
      (value p (Z.shiftRight a.c k) + evalG p ε 0 (mapShiftLen k a.g).1) =
      (v - (value p a.c + evalG p ε 0 a.g)) / ((2 ^ k : ℕ) : ℝ) +
        (value p a.c / ((2 ^ k : ℕ) : ℝ) - value p (Z.shiftRight a.c k)) +
        (evalG p ε 0 a.g / ((2 ^ k : ℕ) : ℝ) - evalG p ε 0 (mapShiftLen k a.g).1) := by
    field_simp
    ring
  rw [e]
  have h1 : |(v - (value p a.c + evalG p ε 0 a.g)) / ((2 ^ k : ℕ) : ℝ)| ≤ nval p (ceilShift a.r k) := by
    rw [abs_div, abs_of_pos hkpos]
    have hle := div_le_div_of_nonneg_right h hkpos.le
    have hval : nval p a.r / ((2 ^ k : ℕ) : ℝ) = value (p + k) (Int.ofNat a.r) := by
      unfold nval value
      rw [scale_eq_pow, scale_eq_pow, pow_add]
      push_cast
      ring
    exact hle.trans (hval ▸ value_le_nval_ceilShift_gen p k a.r)
  have h2 := abs_div_pow2_sub_shiftRight_le p k a.c
  have h3 := abs_mapShiftLen_err p k hε 0 a.g
  calc _ ≤ |(v - (value p a.c + evalG p ε 0 a.g)) / ((2 ^ k : ℕ) : ℝ)| +
          |value p a.c / ((2 ^ k : ℕ) : ℝ) - value p (Z.shiftRight a.c k)| +
          |evalG p ε 0 a.g / ((2 ^ k : ℕ) : ℝ) - evalG p ε 0 (mapShiftLen k a.g).1| :=
        abs_add_three _ _ _
    _ ≤ _ := by linarith

private theorem abs_mapFloorDivLen_err (p : ℕ) {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1)
    {d : ℕ} (hd : 0 < d) (k : ℕ) (g : List Int) :
    |evalG p ε k g / (d : ℝ) - evalG p ε k (mapFloorDivLen d g).1| ≤
      nval p (mapFloorDivLen d g).2 := by
  have h := abs_mapGLen_err p hε ((d : ℝ)⁻¹) (fun x => Z.floorDiv x d) (mapFloorDivLen d)
    rfl (fun _ _ => rfl)
    (fun x => by rw [inv_mul_eq_div]; exact abs_div_sub_floorDiv_le p x hd) k g
  rwa [inv_mul_eq_div] at h

theorem mem_divNat {p : ℕ} {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1) {a : Aff} {v : ℝ}
    (h : a.Mem p ε v) {k : ℕ} (hk : 0 < k) : (a.divNat k).Mem p ε (v / (k : ℝ)) := by
  simp only [Mem, divNat, nval_natAdd]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have e : v / (k : ℝ) - (value p (Z.floorDiv a.c k) + evalG p ε 0 (mapFloorDivLen k a.g).1) =
      (v - (value p a.c + evalG p ε 0 a.g)) / (k : ℝ) +
        (value p a.c / (k : ℝ) - value p (Z.floorDiv a.c k)) +
        (evalG p ε 0 a.g / (k : ℝ) - evalG p ε 0 (mapFloorDivLen k a.g).1) := by
    field_simp
    ring
  rw [e]
  have h1 : |(v - (value p a.c + evalG p ε 0 a.g)) / (k : ℝ)| ≤ nval p (ceilDiv a.r k) := by
    rw [abs_div, abs_of_pos hkR]
    exact (div_le_div_of_nonneg_right h hkR.le).trans (nval_div_le_ceilDiv p a.r hk)
  have h2 := abs_div_sub_floorDiv_le p a.c hk
  have h3 := abs_mapFloorDivLen_err p hε hk 0 a.g
  calc _ ≤ |(v - (value p a.c + evalG p ε 0 a.g)) / (k : ℝ)| +
          |value p a.c / (k : ℝ) - value p (Z.floorDiv a.c k)| +
          |evalG p ε 0 a.g / (k : ℝ) - evalG p ε 0 (mapFloorDivLen k a.g).1| :=
        abs_add_three _ _ _
    _ ≤ _ := by linarith

end Aff


end Smooth.Dynamics.Zonotope
