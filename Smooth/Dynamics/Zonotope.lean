module

public import Smooth.Dynamics.Flow
public import FloatLib.Numerics.Enclosure.Interval.BinaryGridProof

@[expose] public section

/-!
# Dyadic Fixed-Point Zonotope ODE Integrator (`Smooth.Dynamics.Zonotope`)

A kernel-checked validated integrator for autonomous polynomial systems `y' = f y` that combines:

1. **Fixed-point dyadic integer arithmetic (`BallZ`, `Aff`)** on grid `2⁻ᵖ` using
   `FloatLib.Numerics.Kernel.Z` and bare `Nat` operations — zero `ℚ` arithmetic inside stepping.
2. **Automatic-differentiation Taylor jets** directly on the vector field `f` (no symbolic Lie
   derivative expansion), evaluated in affine arithmetic at `t = 0` and in `BallZ` on the a priori
   enclosure for the remainder.
3. **Zonotope states** `{c + G ε + d : |ε j| ≤ 1, |d i| ≤ r i}` with **zero-inversion** generator
   reduction via parallel-generator merging and Girard box dropping.

Composes seamlessly with `Smooth.Dynamics.Flow.Reach` (and therefore `Lohner`, `Attract`, `Lift`).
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

private theorem abs_scaleGLen_err (p : ℕ) {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1) (s : Int)
    (k : ℕ) (g : List Int) :
    |value p s * evalG p ε k g - evalG p ε k (scaleGLen p s g).1| ≤ nval p (scaleGLen p s g).2 := by
  induction g generalizing k with
  | nil => simp [scaleGLen, evalG, nval]
  | cons x xs ih =>
      simp only [scaleGLen, evalG]
      have e : value p s * (value p x * ε k + evalG p ε (k + 1) xs) -
          (value p (Z.shiftRight (Z.mul s x) p) * ε k + evalG p ε (k + 1) (scaleGLen p s xs).1) =
          (value (p + p) (s * x) - value p (Z.shiftRight (s * x) p)) * ε k +
          (value p s * evalG p ε (k + 1) xs - evalG p ε (k + 1) (scaleGLen p s xs).1) := by
        rw [value_mul, Z.mul_eq]
        ring
      rw [e, nval_natAdd, add_comm (nval p (scaleGLen p s xs).2) (nval p 1)]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih (k + 1)))
      rw [abs_mul]
      calc _ ≤ nval p 1 * 1 :=
            mul_le_mul (abs_sub_value_shiftRight_le p (s * x)) (hε k) (abs_nonneg _)
              (value_nonneg_of_nat p 1)
        _ = nval p 1 := mul_one _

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
  induction g generalizing idx with
  | nil => simp [mapShiftLen, evalG, nval]
  | cons x xs ih =>
      simp only [mapShiftLen, evalG]
      have e : (value p x * ε idx + evalG p ε (idx + 1) xs) / ((2 ^ k : ℕ) : ℝ) -
          (value p (Z.shiftRight x k) * ε idx + evalG p ε (idx + 1) (mapShiftLen k xs).1) =
          (value p x / ((2 ^ k : ℕ) : ℝ) - value p (Z.shiftRight x k)) * ε idx +
          (evalG p ε (idx + 1) xs / ((2 ^ k : ℕ) : ℝ) -
            evalG p ε (idx + 1) (mapShiftLen k xs).1) := by
        ring
      rw [e, nval_natAdd, add_comm (nval p (mapShiftLen k xs).2) (nval p 1)]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih (idx + 1)))
      rw [abs_mul]
      calc _ ≤ nval p 1 * 1 :=
            mul_le_mul (abs_div_pow2_sub_shiftRight_le p k x) (hε idx) (abs_nonneg _)
              (value_nonneg_of_nat p 1)
        _ = nval p 1 := mul_one _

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
  induction g generalizing k with
  | nil => simp [mapFloorDivLen, evalG, nval]
  | cons x xs ih =>
      simp only [mapFloorDivLen, evalG]
      have e : (value p x * ε k + evalG p ε (k + 1) xs) / (d : ℝ) -
          (value p (Z.floorDiv x d) * ε k + evalG p ε (k + 1) (mapFloorDivLen d xs).1) =
          (value p x / (d : ℝ) - value p (Z.floorDiv x d)) * ε k +
          (evalG p ε (k + 1) xs / (d : ℝ) - evalG p ε (k + 1) (mapFloorDivLen d xs).1) := by
        ring
      rw [e, nval_natAdd, add_comm (nval p (mapFloorDivLen d xs).2) (nval p 1)]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih (k + 1)))
      rw [abs_mul]
      calc _ ≤ nval p 1 * 1 :=
            mul_le_mul (abs_div_sub_floorDiv_le p x hd) (hε k) (abs_nonneg _)
              (value_nonneg_of_nat p 1)
        _ = nval p 1 := mul_one _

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

/-! ### Compiled dyadic expressions (`ZExpr`) and AD Taylor jets -/

/-- A polynomial expression with pre-enclosed dyadic `BallZ` constants (zero `ℚ` during stepping). -/
inductive ZExpr (n : ℕ) where
  | const (b : BallZ)
  | var (i : Fin n)
  | add (a b : ZExpr n)
  | sub (a b : ZExpr n)
  | mul (a b : ZExpr n)

/-- Compile an `MExpr` to a `ZExpr` on grid `p` once before stepping. -/
def compileExpr {n : ℕ} (p : ℕ) : MExpr n → ZExpr n
  | .const q => .const (BallZ.ofRat p q)
  | .var i => .var i
  | .add a b => .add (compileExpr p a) (compileExpr p b)
  | .sub a b => .sub (compileExpr p a) (compileExpr p b)
  | .mul a b => .mul (compileExpr p a) (compileExpr p b)

/-- Evaluate a `ZExpr` on a box `X : List BallZ`. -/
def evalBall {n : ℕ} (p : ℕ) (X : List BallZ) : ZExpr n → BallZ
  | .const b => b
  | .var i => X.getD i BallZ.zero
  | .add a b => (evalBall p X a).add (evalBall p X b)
  | .sub a b => (evalBall p X a).sub (evalBall p X b)
  | .mul a b => (evalBall p X a).mul p (evalBall p X b)

theorem evalBall_sound {n : ℕ} (p : ℕ) (e : MExpr n) {X : List BallZ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, (X.getD i BallZ.zero).Mem p (x i)) :
    (evalBall p X (compileExpr p e)).Mem p (e.denote x) := by
  induction e with
  | const q => exact BallZ.mem_ofRat p q
  | var i => exact hx i
  | add a b iha ihb => exact BallZ.mem_add iha ihb
  | sub a b iha ihb => exact BallZ.mem_sub iha ihb
  | mul a b iha ihb => exact BallZ.mem_mul iha ihb

/-! ### Normalized Lie-Taylor coefficients and Leibniz rule -/

/-- Normalized `k`-th Lie-Taylor coefficient `(lieN f k e).denote x / k!`. -/
noncomputable def lieCoeff {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (e : MExpr n)
    (x : Fin n → ℝ) : ℝ :=
  (lieN f k e).denote x / (k ! : ℝ)

theorem lieCoeff_zero {n : ℕ} (f : Fin n → MExpr n) (e : MExpr n) (x : Fin n → ℝ) :
    lieCoeff f 0 e x = e.denote x := by
  simp [lieCoeff, lieN]

/-- Helper: `lie f e` denotes the directional derivative along `field f`. -/
private theorem denote_lie_const {n : ℕ} (f : Fin n → MExpr n) (q : ℚ) (x : Fin n → ℝ) :
    (lie f (.const q)).denote x = 0 := by
  let v : Fin n → ℝ := field f x
  let z : ℝ → Fin n → ℝ := fun s i => x i + s * v i
  have hz : ∀ i, HasDerivAt (fun s => z s i) ((f i).denote (z 0)) 0 := by
    intro i
    have h0 : z 0 = x := by funext j; simp [z]
    rw [h0]
    simpa [z, v, field] using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
  have h1 := hasDerivAt_lie f (.const q) hz
  have h2 : HasDerivAt (fun s => (MExpr.const (n := n) q).denote (z s)) 0 0 := by
    simpa [MExpr.denote] using hasDerivAt_const (0 : ℝ) (q : ℝ)
  have h0 : z 0 = x := by funext j; simp [z]
  rw [h0] at h1
  exact h1.unique h2

private theorem denote_lie_var {n : ℕ} (f : Fin n → MExpr n) (i : Fin n) (x : Fin n → ℝ) :
    (lie f (.var i)).denote x = (f i).denote x := by
  let v : Fin n → ℝ := field f x
  let z : ℝ → Fin n → ℝ := fun s j => x j + s * v j
  have h0 : z 0 = x := by funext j; simp [z]
  have hz : ∀ j, HasDerivAt (fun s => z s j) ((f j).denote (z 0)) 0 := by
    intro j
    rw [h0]
    simpa [z, v, field] using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (x j)
  have h1 := hasDerivAt_lie f (.var i) hz
  have h2 := hz i
  rw [h0] at h1 h2
  exact h1.unique h2

private theorem denote_lie_congr {n : ℕ} (f : Fin n → MExpr n) {a b : MExpr n}
    (h : ∀ y, a.denote y = b.denote y) (x : Fin n → ℝ) :
    (lie f a).denote x = (lie f b).denote x := by
  rw [denote_lie_eq, denote_lie_eq]
  exact lieT_congr _ (fun y => by simp [MExpr.termsVal_toTerms, h y]) x

private theorem denote_lieN_congr {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) {a b : MExpr n}
    (h : ∀ y, a.denote y = b.denote y) (x : Fin n → ℝ) :
    (lieN f k a).denote x = (lieN f k b).denote x := by
  induction k generalizing a b with
  | zero => exact h x
  | succ k ih => exact ih (fun y => denote_lie_congr f h y)

private theorem denote_lie_add {n : ℕ} (f : Fin n → MExpr n) (a b : MExpr n) (x : Fin n → ℝ) :
    (lie f (.add a b)).denote x = (lie f a).denote x + (lie f b).denote x := by
  let v : Fin n → ℝ := field f x
  let z : ℝ → Fin n → ℝ := fun s j => x j + s * v j
  have h0 : z 0 = x := by funext j; simp [z]
  have hz : ∀ j, HasDerivAt (fun s => z s j) ((f j).denote (z 0)) 0 := by
    intro j
    rw [h0]
    simpa [z, v, field] using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (x j)
  have h1 := hasDerivAt_lie f (.add a b) hz
  have h2 := (hasDerivAt_lie f a hz).add (hasDerivAt_lie f b hz)
  rw [h0] at h1 h2
  exact h1.unique h2

private theorem denote_lie_sub {n : ℕ} (f : Fin n → MExpr n) (a b : MExpr n) (x : Fin n → ℝ) :
    (lie f (.sub a b)).denote x = (lie f a).denote x - (lie f b).denote x := by
  let v : Fin n → ℝ := field f x
  let z : ℝ → Fin n → ℝ := fun s j => x j + s * v j
  have h0 : z 0 = x := by funext j; simp [z]
  have hz : ∀ j, HasDerivAt (fun s => z s j) ((f j).denote (z 0)) 0 := by
    intro j
    rw [h0]
    simpa [z, v, field] using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (x j)
  have h1 := hasDerivAt_lie f (.sub a b) hz
  have h2 := (hasDerivAt_lie f a hz).sub (hasDerivAt_lie f b hz)
  rw [h0] at h1 h2
  exact h1.unique h2

private theorem denote_lie_mul {n : ℕ} (f : Fin n → MExpr n) (a b : MExpr n) (x : Fin n → ℝ) :
    (lie f (.mul a b)).denote x =
      (lie f a).denote x * b.denote x + a.denote x * (lie f b).denote x := by
  let v : Fin n → ℝ := field f x
  let z : ℝ → Fin n → ℝ := fun s j => x j + s * v j
  have h0 : z 0 = x := by funext j; simp [z]
  have hz : ∀ j, HasDerivAt (fun s => z s j) ((f j).denote (z 0)) 0 := by
    intro j
    rw [h0]
    simpa [z, v, field] using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (x j)
  have h1 := hasDerivAt_lie f (.mul a b) hz
  have h2 := (hasDerivAt_lie f a hz).mul (hasDerivAt_lie f b hz)
  rw [h0] at h1 h2
  exact h1.unique h2

theorem lieCoeff_const {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (q : ℚ) (x : Fin n → ℝ) :
    lieCoeff f k (.const q) x = if k = 0 then (q : ℝ) else 0 := by
  cases k with
  | zero => simp [lieCoeff, lieN, MExpr.denote]
  | succ k =>
      simp only [lieCoeff, lieN, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hz : ∀ m y, (lieN f m (.const 0)).denote y = 0 := by
        intro m
        induction m with
        | zero => intro y; simp [lieN, MExpr.denote]
        | succ m ih =>
            intro y
            have hc := denote_lieN_congr f m (a := lie f (.const 0)) (b := .const 0)
              (fun z => by simp [denote_lie_const, MExpr.denote]) y
            rw [lieN, hc, ih y]
      have h0 : (lieN f k (lie f (.const q))).denote x = (lieN f k (.const 0)).denote x :=
        denote_lieN_congr f k (fun y => by simp [denote_lie_const, MExpr.denote]) x
      rw [h0, hz, zero_div]

theorem lieCoeff_var_succ {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    lieCoeff f (k + 1) (.var i) x = lieCoeff f k (f i) x / ((k + 1 : ℕ) : ℝ) := by
  unfold lieCoeff
  have hc : (lieN f (k + 1) (.var i)).denote x = (lieN f k (f i)).denote x := by
    rw [lieN]
    exact denote_lieN_congr f k (denote_lie_var f i) x
  rw [hc, Nat.factorial_succ, Nat.cast_mul, div_div, mul_comm]

theorem lieCoeff_add {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (a b : MExpr n) (x : Fin n → ℝ) :
    lieCoeff f k (.add a b) x = lieCoeff f k a x + lieCoeff f k b x := by
  unfold lieCoeff
  rw [← add_div]
  congr 1
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
      rw [lieN, denote_lieN_congr f k (b := .add (lie f a) (lie f b))
        (fun y => denote_lie_add f a b y) x, ih]
      rfl

theorem lieCoeff_sub {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (a b : MExpr n) (x : Fin n → ℝ) :
    lieCoeff f k (.sub a b) x = lieCoeff f k a x - lieCoeff f k b x := by
  unfold lieCoeff
  rw [← sub_div]
  congr 1
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
      rw [lieN, denote_lieN_congr f k (b := .sub (lie f a) (lie f b))
        (fun y => denote_lie_sub f a b y) x, ih]
      rfl

private theorem denote_lieN_mul {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (a b : MExpr n)
    (x : Fin n → ℝ) :
    (lieN f k (.mul a b)).denote x =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (lieN f j a).denote x * (lieN f (k - j) b).denote x := by
  induction k generalizing a b with
  | zero => simp [lieN, MExpr.denote]
  | succ k ih =>
      have hstep : (lieN f (k + 1) (.mul a b)).denote x =
          (lieN f k (.add (.mul (lie f a) b) (.mul a (lie f b)))).denote x := by
        rw [lieN]
        exact denote_lieN_congr f k (fun y => by simp [denote_lie_mul, MExpr.denote]) x
      have hadd : (lieN f k (.add (.mul (lie f a) b) (.mul a (lie f b)))).denote x =
          (lieN f k (.mul (lie f a) b)).denote x + (lieN f k (.mul a (lie f b))).denote x := by
        have h := lieCoeff_add f k (.mul (lie f a) b) (.mul a (lie f b)) x
        unfold lieCoeff at h
        have hne : (k ! : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
        field_simp [hne] at h
        linarith
      rw [hstep, hadd, ih (lie f a) b, ih a (lie f b)]
      -- Pascal's identity on the RHS
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, lieN]
      have hsplit : ∑ j ∈ Finset.range (k + 1),
            (((k + 1).choose (j + 1) : ℕ) : ℝ) * (lieN f j (lie f a)).denote x *
              (lieN f (k - j) b).denote x =
          (∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℕ) : ℝ) * (lieN f j (lie f a)).denote x *
              (lieN f (k - j) b).denote x) +
          ∑ j ∈ Finset.range (k + 1),
            ((k.choose (j + 1) : ℕ) : ℝ) * (lieN f j (lie f a)).denote x *
              (lieN f (k - j) b).denote x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      have hsub : ∀ j ∈ Finset.range (k + 1), k + 1 - (j + 1) = k - j := fun _ _ => by omega
      have hcongr : ∑ j ∈ Finset.range (k + 1),
            (((k + 1).choose (j + 1) : ℕ) : ℝ) * (lieN f j (lie f a)).denote x *
              (lieN f (k + 1 - (j + 1)) b).denote x =
          ∑ j ∈ Finset.range (k + 1),
            (((k + 1).choose (j + 1) : ℕ) : ℝ) * (lieN f j (lie f a)).denote x *
              (lieN f (k - j) b).denote x := by
        refine Finset.sum_congr rfl fun j hj => by rw [hsub j hj]
      rw [hcongr, hsplit]
      have hsecond : ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℕ) : ℝ) * (lieN f j a).denote x *
              (lieN f (k - j) (lie f b)).denote x =
          (∑ j ∈ Finset.range (k + 1),
            ((k.choose (j + 1) : ℕ) : ℝ) * (lieN f j (lie f a)).denote x *
              (lieN f (k - j) b).denote x) +
          a.denote x * (lieN f k (lie f b)).denote x := by
        rw [Finset.sum_range_succ' (fun j => ((k.choose j : ℕ) : ℝ) * (lieN f j a).denote x *
              (lieN f (k - j) (lie f b)).denote x)]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, lieN]
        rw [Finset.sum_range_succ (fun j => ((k.choose (j + 1) : ℕ) : ℝ) *
              (lieN f j (lie f a)).denote x * (lieN f (k - j) b).denote x)]
        simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero, zero_mul, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have h1 : k - (j + 1) + 1 = k - j := by omega
        have h2 : (lieN f (k - (j + 1)) (lie f b)).denote x = (lieN f (k - j) b).denote x := by
          rw [← h1]; rfl
        rw [h2]
      linarith

theorem lieCoeff_mul {n : ℕ} (f : Fin n → MExpr n) (k : ℕ) (a b : MExpr n) (x : Fin n → ℝ) :
    lieCoeff f k (.mul a b) x =
      ∑ j ∈ Finset.range (k + 1), lieCoeff f j a x * lieCoeff f (k - j) b x := by
  unfold lieCoeff
  rw [denote_lieN_mul, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (k.choose j : ℝ) * (j ! : ℝ) * ((k - j)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hfj : (j ! : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hfkj : ((k - j)! : ℝ) ≠ 0 := by exact_mod_cast (k - j).factorial_ne_zero
  have hfk : (k ! : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [← div_eq_mul_inv]
  field_simp [hfj, hfkj, hfk]
  linear_combination ((lieN f j a).denote x * (lieN f (k - j) b).denote x) * hchoose

/-! ### Generic Reverse-Order AD Jet Evaluation (instantiated for `BallZ` and `Aff`) -/

section JetEval

variable {α : Type}

/-- Tail-recursive dot product `acc + ∑_{j} xs[j] * ys[j]` (stops at the shorter list). -/
def zipCauchy (add mul : α → α → α) : List α → List α → α → α
  | [], _, acc => acc
  | _, [], acc => acc
  | x :: xs, y :: ys, acc => zipCauchy add mul xs ys (add acc (mul x y))

/-- Evaluate orders `k, k-1, ..., 0` of a `ZExpr` into a reverse-ordered list of length `k + 1`. -/
def evalJetRevList {n : ℕ} (zero : α) (ofBall : BallZ → α)
    (add sub mul : α → α → α) (mulBall : BallZ → α → α)
    (Xrev : List (List α)) (k : ℕ) : ZExpr n → List α
  | .const b => List.replicate k zero ++ [ofBall b]
  | .var i => Xrev.getD i.val []
  | .add a b => List.zipWith add (evalJetRevList zero ofBall add sub mul mulBall Xrev k a)
      (evalJetRevList zero ofBall add sub mul mulBall Xrev k b)
  | .sub a b => List.zipWith sub (evalJetRevList zero ofBall add sub mul mulBall Xrev k a)
      (evalJetRevList zero ofBall add sub mul mulBall Xrev k b)
  | .mul (.const b) e =>
      (evalJetRevList zero ofBall add sub mul mulBall Xrev k e).map (mulBall b)
  | .mul e (.const b) =>
      (evalJetRevList zero ofBall add sub mul mulBall Xrev k e).map (mulBall b)
  | .mul a b =>
      let jaRev := evalJetRevList zero ofBall add sub mul mulBall Xrev k a
      let jbFwd := (evalJetRevList zero ofBall add sub mul mulBall Xrev k b).reverse
      let rec go : List α → List α → List α
        | [], _ => []
        | xs@(_ :: tail), ys => zipCauchy add mul xs ys zero :: go tail ys
      go jaRev jbFwd

/-- Evaluate just order `k` of a `ZExpr` from reverse-ordered state jet `Xrev` (head = order `k`). -/
def evalJetRevAt {n : ℕ} (zero : α) (ofBall : BallZ → α)
    (add sub mul : α → α → α) (mulBall : BallZ → α → α)
    (Xrev : List (List α)) (k : ℕ) : ZExpr n → α
  | .const b => match k with | 0 => ofBall b | _ + 1 => zero
  | .var i => (Xrev.getD i.val []).headD zero
  | .add a b => add (evalJetRevAt zero ofBall add sub mul mulBall Xrev k a)
      (evalJetRevAt zero ofBall add sub mul mulBall Xrev k b)
  | .sub a b => sub (evalJetRevAt zero ofBall add sub mul mulBall Xrev k a)
      (evalJetRevAt zero ofBall add sub mul mulBall Xrev k b)
  | .mul (.const b) e => mulBall b (evalJetRevAt zero ofBall add sub mul mulBall Xrev k e)
  | .mul e (.const b) => mulBall b (evalJetRevAt zero ofBall add sub mul mulBall Xrev k e)
  | .mul a b =>
      let jaRev := evalJetRevList zero ofBall add sub mul mulBall Xrev k a
      let jbFwd := (evalJetRevList zero ofBall add sub mul mulBall Xrev k b).reverse
      zipCauchy add mul jaRev jbFwd zero

/-- Build orders `order, ..., 0` of the ODE Taylor jet for `fList`, returning `List (List α)` of
length `n`, where row `i` is reverse-ordered `[x_i[order], ..., x_i[0]]`. -/
def buildJetRev {n : ℕ} (zero : α) (ofBall : BallZ → α)
    (add sub mul : α → α → α) (mulBall : BallZ → α → α) (divNat : α → ℕ → α)
    (fList : List (ZExpr n)) (init : List α) (order : ℕ) : List (List α) :=
  let rec go (k : ℕ) (rem : ℕ) (Xrev : List (List α)) : List (List α) :=
    match rem with
    | 0 => Xrev
    | r + 1 =>
        let next := fList.map fun fi =>
          divNat (evalJetRevAt zero ofBall add sub mul mulBall Xrev k fi) (k + 1)
        go (k + 1) r (List.zipWith List.cons next Xrev)
  go 0 order (init.map fun v => [v])

/-! ### Generic soundness of `zipCauchy`, `evalJetRevList`, `evalJetRevAt`, `buildJetRev` -/

theorem zipCauchy_sound {P : α → ℝ → Prop} {add mul : α → α → α}
    (hadd : ∀ {a b u v}, P a u → P b v → P (add a b) (u + v))
    (hmul : ∀ {a b u v}, P a u → P b v → P (mul a b) (u * v))
    {xs ys : List α} {fa fb : ℕ → ℝ} {acc : α} {v : ℝ}
    (hlen : xs.length ≤ ys.length) (hacc : P acc v)
    (hxs : ∀ (j : ℕ) (hj : j < xs.length), P xs[j] (fa j))
    (hys : ∀ (j : ℕ) (hj : j < xs.length), P ys[j] (fb j)) :
    P (zipCauchy add mul xs ys acc) (v + ∑ j ∈ Finset.range xs.length, fa j * fb j) := by
  induction xs generalizing ys acc v fa fb with
  | nil => simpa [zipCauchy] using hacc
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [zipCauchy, List.length_cons] at hlen ⊢
          have h0 : P (mul x y) (fa 0 * fb 0) :=
            hmul (hxs 0 (Nat.zero_lt_succ _)) (hys 0 (Nat.zero_lt_succ _))
          have hstep := ih (fa := fun j => fa (j + 1)) (fb := fun j => fb (j + 1))
            (Nat.le_of_succ_le_succ hlen) (hadd hacc h0)
            (fun j hj => hxs (j + 1) (Nat.succ_lt_succ hj))
            (fun j hj => hys (j + 1) (Nat.succ_lt_succ hj))
          have heq : v + fa 0 * fb 0 + ∑ j ∈ Finset.range xs.length, fa (j + 1) * fb (j + 1) =
              v + ∑ j ∈ Finset.range (xs.length + 1), fa j * fb j := by
            rw [Finset.sum_range_succ' (fun j => fa j * fb j) xs.length]
            ring
          rwa [heq] at hstep

private theorem sum_range_cauchy_rev (m : ℕ) (fa fb : ℕ → ℝ) :
    (∑ j ∈ Finset.range (m + 1), fa (m - j) * fb j) =
      ∑ j ∈ Finset.range (m + 1), fa j * fb (m - j) := by
  have h := Finset.sum_range_reflect (fun j => fa j * fb (m - j)) (m + 1)
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have e1 : m + 1 - 1 - j = m - j := by omega
  have e2 : m - (m - j) = j := by omega
  rw [e1, e2]

private theorem evalJetRevList_go_len {add mul : α → α → α} {zero : α} (xs ys : List α) :
    (evalJetRevList.go zero add mul xs ys).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [evalJetRevList.go, ih]

private theorem evalJetRevList_go_get {add mul : α → α → α} {zero : α}
    (xs ys : List α) {t : ℕ} (ht : t < xs.length) :
    (evalJetRevList.go zero add mul xs ys).getD t zero =
      zipCauchy add mul (xs.drop t) ys zero := by
  induction xs generalizing t with
  | nil => simp at ht
  | cons x xs ih =>
      cases t with
      | zero => simp [evalJetRevList.go]
      | succ t =>
          simp only [evalJetRevList.go, List.getD_cons_succ, List.drop_succ_cons]
          exact ih (Nat.lt_of_succ_lt_succ ht)

theorem evalJetRevList_length {n : ℕ} (zero : α) (ofBall : BallZ → α)
    (add sub mul : α → α → α) (mulBall : BallZ → α → α)
    {Xrev : List (List α)} {k : ℕ} (hX : ∀ i : Fin n, (Xrev.getD i.val []).length = k + 1)
    (e : ZExpr n) :
    (evalJetRevList zero ofBall add sub mul mulBall Xrev k e).length = k + 1 := by
  induction e with
  | const b => simp [evalJetRevList]
  | var i => exact hX i
  | add a b iha ihb => simp [evalJetRevList, iha, ihb]
  | sub a b iha ihb => simp [evalJetRevList, iha, ihb]
  | mul a b iha ihb =>
      cases a with
      | const _ => simpa [evalJetRevList] using ihb
      | _ =>
          cases b with
          | const _ => simpa [evalJetRevList] using iha
          | _ =>
              simp only [evalJetRevList, evalJetRevList_go_len]
              exact iha

private theorem getD_zipWith_eq {f : α → α → α} {a b : List α} {m : ℕ} {z : α}
    (ha : m < a.length) (hb : m < b.length) :
    (List.zipWith f a b).getD m z = f (a.getD m z) (b.getD m z) := by
  simp [List.getD_eq_getElem?_getD, ha, hb]

theorem evalJetRevList_sound {n : ℕ} {p : ℕ} {P : α → ℝ → Prop}
    {zero : α} {ofBall : BallZ → α} {add sub mul : α → α → α} {mulBall : BallZ → α → α}
    (hzero : P zero 0)
    (hofBall : ∀ {b v}, b.Mem p v → P (ofBall b) v)
    (hadd : ∀ {a b u v}, P a u → P b v → P (add a b) (u + v))
    (hsub : ∀ {a b u v}, P a u → P b v → P (sub a b) (u - v))
    (hmul : ∀ {a b u v}, P a u → P b v → P (mul a b) (u * v))
    (hmulBall : ∀ {b a u v}, b.Mem p u → P a v → P (mulBall b a) (u * v))
    (f : Fin n → MExpr n) {Xrev : List (List α)} {k : ℕ} {x : Fin n → ℝ}
    (hXlen : ∀ i : Fin n, (Xrev.getD i.val []).length = k + 1)
    (hX : ∀ (i : Fin n) (j : ℕ), j ≤ k →
      P ((Xrev.getD i.val []).getD j zero) (lieCoeff f (k - j) (.var i) x))
    (e : MExpr n) :
    ∀ j ≤ k, P ((evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p e)).getD j zero)
      (lieCoeff f (k - j) e x) := by
  induction e with
  | const q =>
      intro j hj
      simp only [compileExpr, evalJetRevList]
      by_cases hjk : j < k
      · have hne : k - j ≠ 0 := by omega
        have hget : (List.replicate k zero ++ [ofBall (BallZ.ofRat p q)]).getD j zero = zero := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hjk])]
          simp [hjk]
        rw [hget, lieCoeff_const]
        simpa [hne] using hzero
      · have hjeq : j = k := by omega
        subst j
        have hget : (List.replicate k zero ++ [ofBall (BallZ.ofRat p q)]).getD k zero =
            ofBall (BallZ.ofRat p q) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
          simp
        rw [hget, Nat.sub_self, lieCoeff_const]
        simpa using hofBall (BallZ.mem_ofRat p q)
  | var i =>
      intro j hj
      exact hX i j hj
  | add a b iha ihb =>
      intro j hj
      simp only [compileExpr, evalJetRevList, lieCoeff_add]
      have hla := evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p a)
      have hlb := evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p b)
      rw [getD_zipWith_eq (by omega) (by omega)]
      exact hadd (iha j hj) (ihb j hj)
  | sub a b iha ihb =>
      intro j hj
      simp only [compileExpr, evalJetRevList, lieCoeff_sub]
      have hla := evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p a)
      have hlb := evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p b)
      rw [getD_zipWith_eq (by omega) (by omega)]
      exact hsub (iha j hj) (ihb j hj)
  | mul a b iha ihb =>
      intro j hj
      rw [lieCoeff_mul]
      set m := k - j
      have hmulConstL : ∀ q,
          (∑ i ∈ Finset.range (m + 1), lieCoeff f i (.const q) x * lieCoeff f (m - i) b x) =
            (q : ℝ) * lieCoeff f m b x := by
        intro q
        rw [Finset.sum_eq_single 0]
        · simp [lieCoeff_const]
        · intro i _ hi; simp [lieCoeff_const, hi]
        · simp
      have hmulConstR : ∀ (e : MExpr n) (q : ℚ),
          (∑ i ∈ Finset.range (m + 1), lieCoeff f i e x * lieCoeff f (m - i) (.const q) x) =
            (q : ℝ) * lieCoeff f m e x := by
        intro e q
        rw [Finset.sum_eq_single m]
        · simp [lieCoeff_const, mul_comm]
        · intro i hi hne
          have him : m - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
          simp [lieCoeff_const, him]
        · simp
      have hcaseConstR : ∀ (a' : MExpr n) (q : ℚ),
          (∀ j ≤ k, P ((evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a')).getD j zero)
            (lieCoeff f (k - j) a' x)) →
          P (((evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a')).map
            (mulBall (BallZ.ofRat p q))).getD j zero)
            ((q : ℝ) * lieCoeff f m a' x) := by
        intro a' q iha'
        have hla := evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p a')
        have hlt : j < (evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a')).length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
        have haj := iha' j hj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at haj
        exact hmulBall (BallZ.mem_ofRat p q) haj
      have hcaseGen : ∀ (a' b' : MExpr n),
          (∀ j ≤ k, P ((evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a')).getD j zero)
            (lieCoeff f (k - j) a' x)) →
          (∀ j ≤ k, P ((evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p b')).getD j zero)
            (lieCoeff f (k - j) b' x)) →
          P ((evalJetRevList.go zero add mul
              (evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a'))
              (evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p b')).reverse).getD j zero)
            (∑ i ∈ Finset.range (m + 1), lieCoeff f i a' x * lieCoeff f (m - i) b' x) := by
        intro a' b' iha' ihb'
        set ja := evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a')
        set jb := evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p b')
        have hla : ja.length = k + 1 :=
          evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p a')
        have hlb : jb.length = k + 1 :=
          evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p b')
        rw [evalJetRevList_go_get ja jb.reverse (by omega)]
        have hdropLen : (ja.drop j).length = m + 1 := by simp [hla, m]; omega
        have hrevLen : jb.reverse.length = k + 1 := by simp [hlb]
        have hz := zipCauchy_sound hadd hmul (xs := ja.drop j) (ys := jb.reverse)
          (fa := fun t => lieCoeff f (m - t) a' x) (fb := fun t => lieCoeff f t b' x)
          (by omega) hzero
          (fun t ht => by
            have ht' : t < m + 1 := by omega
            have hidx : j + t < ja.length := by omega
            have hmem := iha' (j + t) (by omega)
            have hget : (ja.drop j)[t] = ja.getD (j + t) zero := by
              simp [List.getD_eq_getElem?_getD, hidx]
            rw [hget]
            have heq : k - (j + t) = m - t := by omega
            rwa [heq] at hmem)
          (fun t ht => by
            have ht' : t < m + 1 := by omega
            have hlt : t < jb.length := by omega
            have hidx : k - t < jb.length := by omega
            have hmem := ihb' (k - t) (by omega)
            have hget : jb.reverse[t]'(by omega) = jb.getD (k - t) zero := by
              rw [List.getElem_reverse]
              have e : jb.length - 1 - t = k - t := by omega
              simp [List.getD_eq_getElem?_getD, e, hidx]
            rw [hget]
            have heq : k - (k - t) = t := by omega
            rwa [heq] at hmem)
        rw [hdropLen, zero_add,
          sum_range_cauchy_rev m (fun t => lieCoeff f t a' x) (fun t => lieCoeff f t b' x)] at hz
        exact hz
      cases a with
      | const q =>
          simp only [compileExpr, evalJetRevList]
          have hlb := evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p b)
          have hlt : j < (evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p b)).length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
          rw [hmulConstL q]
          have hbj := ihb j hj
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hbj
          exact hmulBall (BallZ.mem_ofRat p q) hbj
      | var _ | add _ _ | sub _ _ | mul _ _ =>
          cases b with
          | const q => rw [hmulConstR _ q]; exact hcaseConstR _ q iha
          | var _ | add _ _ | sub _ _ | mul _ _ => exact hcaseGen _ _ iha ihb

theorem evalJetRevAt_sound {n : ℕ} {p : ℕ} {P : α → ℝ → Prop}
    {zero : α} {ofBall : BallZ → α} {add sub mul : α → α → α} {mulBall : BallZ → α → α}
    (hzero : P zero 0)
    (hofBall : ∀ {b v}, b.Mem p v → P (ofBall b) v)
    (hadd : ∀ {a b u v}, P a u → P b v → P (add a b) (u + v))
    (hsub : ∀ {a b u v}, P a u → P b v → P (sub a b) (u - v))
    (hmul : ∀ {a b u v}, P a u → P b v → P (mul a b) (u * v))
    (hmulBall : ∀ {b a u v}, b.Mem p u → P a v → P (mulBall b a) (u * v))
    (f : Fin n → MExpr n) {Xrev : List (List α)} {k : ℕ} {x : Fin n → ℝ}
    (hXlen : ∀ i : Fin n, (Xrev.getD i.val []).length = k + 1)
    (hX : ∀ (i : Fin n) (j : ℕ), j ≤ k →
      P ((Xrev.getD i.val []).getD j zero) (lieCoeff f (k - j) (.var i) x))
    (e : MExpr n) :
    P (evalJetRevAt zero ofBall add sub mul mulBall Xrev k (compileExpr p e)) (lieCoeff f k e x) := by
  induction e with
  | const q =>
      cases k with
      | zero =>
          simp only [compileExpr, evalJetRevAt, lieCoeff_const, ↓reduceIte]
          exact hofBall (BallZ.mem_ofRat p q)
      | succ k =>
          simpa [compileExpr, evalJetRevAt, lieCoeff_const] using hzero
  | var i =>
      have h0 := hX i 0 (Nat.zero_le k)
      have hhd : (Xrev.getD i.val []).headD zero = (Xrev.getD i.val []).getD 0 zero := by
        cases Xrev.getD i.val [] <;> rfl
      rw [compileExpr, evalJetRevAt, hhd]
      simpa using h0
  | add a b iha ihb =>
      rw [lieCoeff_add]
      exact hadd iha ihb
  | sub a b iha ihb =>
      rw [lieCoeff_sub]
      exact hsub iha ihb
  | mul a b iha ihb =>
      rw [lieCoeff_mul]
      have hmulConstL : ∀ q,
          (∑ i ∈ Finset.range (k + 1), lieCoeff f i (.const q) x * lieCoeff f (k - i) b x) =
            (q : ℝ) * lieCoeff f k b x := by
        intro q
        rw [Finset.sum_eq_single 0]
        · simp [lieCoeff_const]
        · intro i _ hi; simp [lieCoeff_const, hi]
        · simp
      have hmulConstR : ∀ (e : MExpr n) (q : ℚ),
          (∑ i ∈ Finset.range (k + 1), lieCoeff f i e x * lieCoeff f (k - i) (.const q) x) =
            (q : ℝ) * lieCoeff f k e x := by
        intro e q
        rw [Finset.sum_eq_single k]
        · simp [lieCoeff_const, mul_comm]
        · intro i hi hne
          have hik : k - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
          simp [lieCoeff_const, hik]
        · simp
      have hcaseGen : ∀ (a' b' : MExpr n),
          P (zipCauchy add mul
              (evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a'))
              (evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p b')).reverse
              zero)
            (∑ i ∈ Finset.range (k + 1), lieCoeff f i a' x * lieCoeff f (k - i) b' x) := by
        intro a' b'
        set ja := evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p a')
        set jb := evalJetRevList zero ofBall add sub mul mulBall Xrev k (compileExpr p b')
        have hla : ja.length = k + 1 :=
          evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p a')
        have hlb : jb.length = k + 1 :=
          evalJetRevList_length zero ofBall add sub mul mulBall hXlen (compileExpr p b')
        have haS := evalJetRevList_sound hzero hofBall hadd hsub hmul hmulBall f hXlen hX a'
        have hbS := evalJetRevList_sound hzero hofBall hadd hsub hmul hmulBall f hXlen hX b'
        have hz := zipCauchy_sound hadd hmul (xs := ja) (ys := jb.reverse)
          (fa := fun t => lieCoeff f (k - t) a' x) (fb := fun t => lieCoeff f t b' x)
          (by simp [hla, hlb]) hzero
          (fun t ht => by
            have hmem := haS t (by omega)
            have hget : ja[t] = ja.getD t zero := by simp [List.getD_eq_getElem?_getD, ht]
            rwa [hget])
          (fun t ht => by
            have hlt : t < jb.length := by omega
            have hidx : k - t < jb.length := by omega
            have hmem := hbS (k - t) (by omega)
            have hget : jb.reverse[t]'(by simp [hlb]; omega) = jb.getD (k - t) zero := by
              rw [List.getElem_reverse]
              have e : jb.length - 1 - t = k - t := by omega
              simp [List.getD_eq_getElem?_getD, e, hidx]
            rw [hget]
            have heq : k - (k - t) = t := by omega
            rwa [heq] at hmem)
        rw [hla, zero_add,
          sum_range_cauchy_rev k (fun t => lieCoeff f t a' x) (fun t => lieCoeff f t b' x)] at hz
        exact hz
      cases a with
      | const q =>
          simp only [compileExpr, evalJetRevAt]
          rw [hmulConstL q]
          exact hmulBall (BallZ.mem_ofRat p q) ihb
      | var _ | add _ _ | sub _ _ | mul _ _ =>
          cases b with
          | const q =>
              simp only [compileExpr, evalJetRevAt]
              rw [hmulConstR _ q]
              exact hmulBall (BallZ.mem_ofRat p q) iha
          | var _ | add _ _ | sub _ _ | mul _ _ =>
              exact hcaseGen _ _

theorem buildJetRev_sound {n : ℕ} {p : ℕ} {P : α → ℝ → Prop}
    {zero : α} {ofBall : BallZ → α} {add sub mul : α → α → α}
    {mulBall : BallZ → α → α} {divNat : α → ℕ → α}
    (hzero : P zero 0)
    (hofBall : ∀ {b v}, b.Mem p v → P (ofBall b) v)
    (hadd : ∀ {a b u v}, P a u → P b v → P (add a b) (u + v))
    (hsub : ∀ {a b u v}, P a u → P b v → P (sub a b) (u - v))
    (hmul : ∀ {a b u v}, P a u → P b v → P (mul a b) (u * v))
    (hmulBall : ∀ {b a u v}, b.Mem p u → P a v → P (mulBall b a) (u * v))
    (hdiv : ∀ {a v k}, 0 < k → P a v → P (divNat a k) (v / (k : ℝ)))
    (f : Fin n → MExpr n) {init : List α} {x : Fin n → ℝ} (hinitLen : init.length = n)
    (hinit : ∀ i : Fin n, P (init.getD i.val zero) (x i)) (order : ℕ) :
    let J := buildJetRev zero ofBall add sub mul mulBall divNat
      (List.ofFn fun i => compileExpr p (f i)) init order
    J.length = n ∧
      (∀ i : Fin n, (J.getD i.val []).length = order + 1) ∧
      (∀ (i : Fin n) (j : ℕ), j ≤ order →
        P ((J.getD i.val []).getD j zero) (lieCoeff f (order - j) (.var i) x)) := by
  unfold buildJetRev
  set fList := List.ofFn fun i : Fin n => compileExpr p (f i)
  have hfLen : fList.length = n := by simp [fList]
  have hfGet : ∀ i : Fin n, fList[i.val]'(by omega) = compileExpr p (f i) := by
    intro i; simp [fList]
  suffices ∀ (rem k : ℕ) (Xrev : List (List α)),
      Xrev.length = n →
      (∀ i : Fin n, (Xrev.getD i.val []).length = k + 1) →
      (∀ (i : Fin n) (j : ℕ), j ≤ k →
        P ((Xrev.getD i.val []).getD j zero) (lieCoeff f (k - j) (.var i) x)) →
      let J := buildJetRev.go zero ofBall add sub mul mulBall divNat fList k rem Xrev
      J.length = n ∧
        (∀ i : Fin n, (J.getD i.val []).length = k + rem + 1) ∧
        (∀ (i : Fin n) (j : ℕ), j ≤ k + rem →
          P ((J.getD i.val []).getD j zero) (lieCoeff f (k + rem - j) (.var i) x)) by
    have h0 := this order 0 (init.map fun v => [v])
      (by simp [hinitLen])
      (fun i => by
        have hi : (i : ℕ) < init.length := hinitLen ▸ i.2
        simp [List.getD_eq_getElem?_getD, hi])
      (fun i j hj => by
        have hj0 : j = 0 := by omega
        subst hj0
        have hi : (i : ℕ) < init.length := hinitLen ▸ i.2
        have hi' := hinit i
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hi'
        simpa [List.getD_eq_getElem?_getD, hi, lieCoeff_zero, MExpr.denote] using hi')
    simpa using h0
  intro rem
  induction rem with
  | zero =>
      intro k Xrev hlen hrow hX
      simpa [buildJetRev.go] using ⟨hlen, hrow, hX⟩
  | succ r ih =>
      intro k Xrev hlen hrow hX
      simp only [buildJetRev.go]
      let next := fList.map fun fi =>
        divNat (evalJetRevAt zero ofBall add sub mul mulBall Xrev k fi) (k + 1)
      let X' := List.zipWith List.cons next Xrev
      have hnextLen : next.length = n := by simp [next, hfLen]
      have hX'len : X'.length = n := by simp [X', hlen, hnextLen]
      have hX'get : ∀ i : Fin n,
          X'.getD i.val [] =
            divNat (evalJetRevAt zero ofBall add sub mul mulBall Xrev k (compileExpr p (f i))) (k + 1) ::
              Xrev.getD i.val [] := by
        intro i
        have hiX : (i : ℕ) < Xrev.length := by rw [hlen]; exact i.2
        have hiN : (i : ℕ) < next.length := by rw [hnextLen]; exact i.2
        have hiF : (i : ℕ) < fList.length := by rw [hfLen]; exact i.2
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        rw [show X'[i.val]? = some (next[i.val] :: Xrev[i.val]) by
          simp only [X', List.getElem?_zipWith, List.getElem?_eq_getElem hiX,
            List.getElem?_eq_getElem hiN]]
        rw [List.getElem?_eq_getElem hiX]
        simp only [Option.getD_some, next, List.getElem_map, hfGet i]
      have hX'row : ∀ i : Fin n, (X'.getD i.val []).length = k + 1 + 1 := by
        intro i
        rw [hX'get i, List.length_cons, hrow i]
      have hX'sound : ∀ (i : Fin n) (j : ℕ), j ≤ k + 1 →
          P ((X'.getD i.val []).getD j zero) (lieCoeff f (k + 1 - j) (.var i) x) := by
        intro i j hj
        rw [hX'get i]
        cases j with
        | zero =>
            simp only [List.getD_cons_zero, Nat.sub_zero, lieCoeff_var_succ]
            exact hdiv (Nat.succ_pos k) (evalJetRevAt_sound hzero hofBall hadd hsub hmul hmulBall
              f hrow hX (f i))
        | succ j =>
            simp only [List.getD_cons_succ, Nat.succ_sub_succ]
            exact hX i j (Nat.le_of_succ_le_succ hj)
      have hres := ih (k + 1) X' hX'len hX'row hX'sound
      have heq : k + 1 + r = k + (r + 1) := by omega
      simpa [heq] using hres

end JetEval

/-! ### Zonotope states and zero-inversion generator reduction -/

/-- A zonotope state in `ℝⁿ`: one dyadic affine form per coordinate, sharing noise symbols `ε`. -/
abbrev ZSt := List Aff

/-- Membership of `x : Fin n → ℝ` in a zonotope state at grid precision `p`. -/
def InZ {n : ℕ} (p : ℕ) (S : ZSt) (x : Fin n → ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ j, |ε j| ≤ 1) ∧ ∀ i : Fin n, (S.getD i Aff.zero).Mem p ε (x i)

/-- Point zonotope at rational start `x₀`. -/
def pointZ {n : ℕ} (p : ℕ) (x₀ : Fin n → ℚ) : ZSt :=
  List.ofFn fun i => Aff.ofBallZ (BallZ.ofRat p (x₀ i))

theorem mem_pointZ {n : ℕ} (p : ℕ) (x₀ : Fin n → ℚ) :
    InZ p (pointZ p x₀) (fun i => (x₀ i : ℝ)) := by
  refine ⟨fun _ => 0, fun _ => by simp, fun i => ?_⟩
  have hget : (pointZ p x₀).getD i Aff.zero = Aff.ofBallZ (BallZ.ofRat p (x₀ i)) := by
    simp [pointZ, List.getD_eq_getElem?_getD]
  rw [hget]
  exact Aff.mem_ofBallZ _ (BallZ.mem_ofRat p (x₀ i))

/-- Box zonotope `{x : |x i - c i| ≤ r i}` with one dedicated generator per axis. -/
def boxZ {n : ℕ} (p : ℕ) (c r : Fin n → ℚ) : ZSt :=
  List.ofFn fun i : Fin n =>
    let bc := BallZ.ofRat p (c i)
    let br := BallZ.ofRat p (r i)
    let g := List.ofFn fun j : Fin n => if i = j then Int.ofNat br.absUB else 0
    ⟨bc.c, g, bc.r⟩

theorem mem_boxZ {n : ℕ} (p : ℕ) {c r : Fin n → ℚ} {x : Fin n → ℝ}
    (hx : ∀ i, |x i - (c i : ℝ)| ≤ (r i : ℝ)) : InZ p (boxZ p c r) x := by
  let ε : ℕ → ℝ := fun k =>
    if hk : k < n then
      let i : Fin n := ⟨k, hk⟩
      let R : ℝ := nval p (BallZ.ofRat p (r i)).absUB
      if R = 0 then 0 else (x i - (c i : ℝ)) / R
    else 0
  have hε : ∀ j, |ε j| ≤ 1 := by
    intro j
    simp only [ε]
    split_ifs with hj hR
    · simp
    · have hi : |x ⟨j, hj⟩ - (c ⟨j, hj⟩ : ℝ)| ≤ nval p (BallZ.ofRat p (r ⟨j, hj⟩)).absUB :=
        (hx ⟨j, hj⟩).trans ((le_abs_self _).trans (BallZ.abs_le_absUB (BallZ.mem_ofRat p (r ⟨j, hj⟩))))
      have hpos : 0 < nval p (BallZ.ofRat p (r ⟨j, hj⟩)).absUB :=
        lt_of_le_of_ne (value_nonneg_of_nat _ _) (Ne.symm hR)
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact hi
    · simp
  refine ⟨ε, hε, fun i => ?_⟩
  have hget : (boxZ p c r).getD i Aff.zero =
      ⟨(BallZ.ofRat p (c i)).c,
        List.ofFn fun j : Fin n => if i = j then Int.ofNat (BallZ.ofRat p (r i)).absUB else 0,
        (BallZ.ofRat p (c i)).r⟩ := by
    simp [boxZ, List.getD_eq_getElem?_getD]
  rw [hget]
  -- Evaluate the singleton generator list
  have hevalG : ∀ (m : ℕ) (l : List Int),
      (∀ t, t < l.length → l[t]! = if i.val = m + t then Int.ofNat (BallZ.ofRat p (r i)).absUB else 0) →
      Aff.evalG p ε m l =
        if m ≤ i.val ∧ i.val < m + l.length then
          nval p (BallZ.ofRat p (r i)).absUB * ε i.val
        else 0 := by
    intro m l
    induction l generalizing m with
    | nil =>
        intro _
        simp [Aff.evalG]
    | cons a as ih =>
        intro hl
        simp only [Aff.evalG, List.length_cons]
        have ha : a = if i.val = m then Int.ofNat (BallZ.ofRat p (r i)).absUB else 0 := by
          simpa using hl 0 (Nat.zero_lt_succ _)
        have has := ih (m + 1) fun t ht => by
          have := hl (t + 1) (Nat.succ_lt_succ ht)
          simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
        rw [ha, has]
        by_cases hmi : i.val = m
        · subst hmi
          simp [nval]
        · split_ifs with h1 h2 <;> simp_all <;> omega
  have hg : Aff.evalG p ε 0
      (List.ofFn fun j : Fin n => if i = j then Int.ofNat (BallZ.ofRat p (r i)).absUB else 0) =
      nval p (BallZ.ofRat p (r i)).absUB * ε i.val := by
    have h := hevalG 0
      (List.ofFn fun j : Fin n => if i = j then Int.ofNat (BallZ.ofRat p (r i)).absUB else 0)
      fun t ht => by
        simp only [List.length_ofFn] at ht
        simp [ht, Fin.ext_iff]
    simpa [List.length_ofFn, i.2] using h
  have hprod : nval p (BallZ.ofRat p (r i)).absUB * ε i.val = x i - (c i : ℝ) := by
    simp only [ε, i.2, ↓reduceDIte]
    split_ifs with hR
    · have hle : |x i - (c i : ℝ)| ≤ 0 := by
        have h1 := (hx i).trans ((le_abs_self _).trans
          (BallZ.abs_le_absUB (BallZ.mem_ofRat p (r i))))
        linarith
      have h0 : x i - (c i : ℝ) = 0 := abs_nonpos_iff.mp hle
      simp [hR, h0]
    · field_simp [hR]
  simp only [Aff.Mem, hg, hprod]
  have e : x i - (value p (BallZ.ofRat p (c i)).c + (x i - (c i : ℝ))) =
      (c i : ℝ) - value p (BallZ.ofRat p (c i)).c := by ring
  rw [e]
  exact BallZ.mem_ofRat p (c i)

/-- Maximum generator length across rows of `S`. -/
def maxGenLen (S : ZSt) : ℕ := S.foldl (fun acc a => maxNat acc a.g.length) 0

/-- Pad a list with zeros to length `m`. -/
def padZeros (m : ℕ) (g : List Int) : List Int :=
  if g.length < m then g ++ List.replicate (m - g.length) 0 else g

private theorem evalG_append_zeros (p : ℕ) (ε : ℕ → ℝ) (k m : ℕ) (g : List Int) :
    Aff.evalG p ε k (g ++ List.replicate m 0) = Aff.evalG p ε k g := by
  induction g generalizing k with
  | nil =>
      simp only [List.nil_append]
      induction m generalizing k with
      | zero => rfl
      | succ m ih =>
          simp only [List.replicate_succ, Aff.evalG, value_zero, zero_mul, zero_add]
          exact ih (k + 1)
  | cons x xs ih =>
      simp only [List.cons_append, Aff.evalG, ih]

private theorem evalG_padZeros (p : ℕ) (ε : ℕ → ℝ) (m : ℕ) (g : List Int) :
    Aff.evalG p ε 0 (padZeros m g) = Aff.evalG p ε 0 g := by
  unfold padZeros
  split_ifs
  · exact evalG_append_zeros p ε 0 _ g
  · rfl

private theorem evalG_append_single (p : ℕ) (ε : ℕ → ℝ) (k : ℕ) (g : List Int) (v : Int) :
    Aff.evalG p ε k (g ++ [v]) = Aff.evalG p ε k g + value p v * ε (k + g.length) := by
  induction g generalizing k with
  | nil => simp [Aff.evalG]
  | cons x xs ih =>
      simp only [List.cons_append, Aff.evalG, List.length_cons, ih, Nat.add_assoc,
        Nat.add_comm 1 xs.length]
      ring

/-- Promote nonzero independent radii `r_i` into fresh axis-aligned generator columns so they are
transported linearly without wrapping in subsequent steps. -/
def promoteRadii (S : ZSt) : ZSt :=
  let m := maxGenLen S
  let rec go (idx : ℕ) : List Aff → List Aff
    | [] => []
    | a :: rest =>
        if Nat.beq a.r 0 then
          a :: go idx rest
        else
          let g' := padZeros (m + idx) a.g ++ [Int.ofNat a.r]
          ⟨a.c, g', 0⟩ :: go (idx + 1) rest
  go 0 S

private theorem maxGenLen_ge (S : ZSt) : ∀ a ∈ S, a.g.length ≤ maxGenLen S := by
  unfold maxGenLen
  suffices ∀ (acc : ℕ) (l : List Aff),
      acc ≤ l.foldl (fun a b => maxNat a b.g.length) acc ∧
      ∀ x ∈ l, x.g.length ≤ l.foldl (fun a b => maxNat a b.g.length) acc by
    exact (this 0 S).2
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      have h1 := ih (maxNat acc x.g.length)
      have hm : maxNat acc x.g.length = max acc x.g.length := maxNat_eq _ _
      constructor
      · have hle : acc ≤ maxNat acc x.g.length := by rw [hm]; exact le_max_left _ _
        exact hle.trans h1.1
      · intro y hy
        rcases List.mem_cons.mp hy with hyx | hys
        · subst hyx
          have hle : y.g.length ≤ maxNat acc y.g.length := by rw [hm]; exact le_max_right _ _
          exact hle.trans h1.1
        · exact h1.2 y hys

theorem inZ_promoteRadii {n : ℕ} {p : ℕ} {S : ZSt} {x : Fin n → ℝ} (hS : InZ p S x) :
    InZ p (promoteRadii S) x := by
  obtain ⟨ε, hε, hx⟩ := hS
  -- Build a new noise assignment matching `ε` on `< m` and encoding each nonzero residual at `m + idx`.
  let m := maxGenLen S
  -- Map each row index `i` with `S[i].r ≠ 0` to its fresh noise slot `m + countBefore i`.
  let countBefore : ℕ → ℕ := fun i =>
    ((S.take i).filter (fun a => !Nat.beq a.r 0)).length
  -- Inverse lookup: for a fresh slot `slot`, find the row `i < n` with `S[i].r ≠ 0` and `countBefore i = slot`.
  let ε' : ℕ → ℝ := fun j =>
    if j < m then ε j
    else
      match (List.finRange n).find? fun i : Fin n =>
          !Nat.beq (S.getD i Aff.zero).r 0 && Nat.beq (m + countBefore i.val) j with
      | none => 0
      | some i =>
          let a := S.getD i Aff.zero
          (x i - (value p a.c + Aff.evalG p ε 0 a.g)) / nval p a.r
  have hε' : ∀ j, |ε' j| ≤ 1 := by
    intro j
    simp only [ε']
    split_ifs with hlt
    · exact hε j
    · cases hf : (List.finRange n).find? _ with
      | none => simp
      | some i =>
          have hpred := List.find?_some hf
          simp only [Bool.and_eq_true] at hpred
          have hne : (S.getD i Aff.zero).r ≠ 0 := by
            intro h0
            have h1 := hpred.1
            rw [h0] at h1
            exact Bool.false_ne_true h1
          have hrpos : 0 < nval p (S.getD i Aff.zero).r := by
            have hpos : (0 : ℕ) < (S.getD i Aff.zero).r := Nat.pos_of_ne_zero hne
            unfold nval value
            have hs : (0 : ℝ) < scale p := by exact_mod_cast scale_pos p
            rw [Int.ofNat_eq_natCast, Int.cast_natCast]
            positivity
          rw [abs_div, abs_of_pos hrpos, div_le_one hrpos]
          exact hx i
  have hε'_lt : ∀ j < m, ε' j = ε j := fun j hj => by simp [ε', hj]
  have heval_eq : ∀ (k : ℕ) (g : List Int), k + g.length ≤ m →
      Aff.evalG p ε' k g = Aff.evalG p ε k g := by
    intro k g
    induction g generalizing k with
    | nil => intro _; rfl
    | cons a as ih =>
        intro hlen
        simp only [List.length_cons] at hlen
        simp only [Aff.evalG, hε'_lt k (by omega), ih (k + 1) (by omega)]
  -- Track `promoteRadii.go` on tails of `S`.
  have hgo : ∀ (k : ℕ) (rest : List Aff),
      (∀ t, t < rest.length →
        (promoteRadii.go m k rest).getD t Aff.zero =
          let a := rest.getD t Aff.zero
          if Nat.beq a.r 0 then a
          else ⟨a.c, padZeros (m + k + ((rest.take t).filter (fun b => !Nat.beq b.r 0)).length) a.g ++
            [Int.ofNat a.r], 0⟩) ∧
      (promoteRadii.go m k rest).length = rest.length := by
    intro k rest
    induction rest generalizing k with
    | nil => simp [promoteRadii.go]
    | cons a as ih =>
        constructor
        · intro t ht
          cases t with
          | zero =>
              simp only [promoteRadii.go, List.getD_cons_zero, List.take_zero, List.filter_nil,
                List.length_nil, Nat.add_zero]
              split_ifs <;> simp
          | succ t =>
              simp only [promoteRadii.go, List.length_cons] at ht ⊢
              by_cases h0 : Nat.beq a.r 0 = true
              · simp only [h0, ↓reduceIte, List.getD_cons_succ, List.take_succ_cons,
                  List.filter_cons, Bool.not_true]
                exact (ih k).1 t (Nat.lt_of_succ_lt_succ ht)
              · have h0f : Nat.beq a.r 0 = false := Bool.eq_false_iff.mpr h0
                simp only [h0f, Bool.false_eq_true, ↓reduceIte, List.getD_cons_succ,
                  List.take_succ_cons, List.filter_cons, Bool.not_false, List.length_cons]
                have hrec := (ih (k + 1)).1 t (Nat.lt_of_succ_lt_succ ht)
                have hadd : m + (k + 1) + ((as.take t).filter fun b => !Nat.beq b.r 0).length =
                    m + k + (((as.take t).filter fun b => !Nat.beq b.r 0).length + 1) := by omega
                simpa only [hadd] using hrec
        · simp only [promoteRadii.go, List.length_cons]
          split_ifs <;> simp [(ih _).2]
  have hcount_strict : ∀ {i₁ i₂ : Fin n}, i₁.val < i₂.val →
      (!Nat.beq (S.getD i₁ Aff.zero).r 0) = true → countBefore i₁.val < countBefore i₂.val := by
    intro i₁ i₂ hlt hnz
    have hi₁ : i₁.val < S.length := by
      by_contra hge
      have hge' : S.length ≤ i₁.val := Nat.not_lt.mp hge
      have hnone : S.getD i₁ Aff.zero = Aff.zero := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge']
      rw [hnone] at hnz
      simp [Aff.zero] at hnz
    have htake : S.take i₂.val = S.take i₁.val ++ (S[i₁.val] :: (S.drop (i₁.val + 1)).take (i₂.val - i₁.val - 1)) := by
      have h1 : S.take i₂.val = S.take (i₁.val + 1) ++ (S.drop (i₁.val + 1)).take (i₂.val - (i₁.val + 1)) := by
        have hsp := (List.take_append_drop (i₁.val + 1) (S.take i₂.val)).symm
        rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hlt), List.drop_take] at hsp
        exact hsp
      rw [h1, List.take_succ_eq_append_getElem hi₁, List.append_assoc, List.singleton_append]
      rfl
    have haeq : S[i₁.val] = S.getD i₁ Aff.zero := by
      simp [List.getD_eq_getElem?_getD, hi₁]
    simp only [countBefore, htake, List.filter_append, List.filter_cons, haeq, hnz, ↓reduceIte,
      List.length_append, List.length_cons]
    omega
  refine ⟨ε', hε', fun i => ?_⟩
  by_cases hiS : i.val < S.length
  · have hrow := (hgo 0 S).1 i.val hiS
    simp only [promoteRadii, Nat.add_zero] at hrow ⊢
    rw [hrow]
    have halen : (S.getD i Aff.zero).g.length ≤ m := by
      apply maxGenLen_ge
      have : S.getD i Aff.zero = S[i.val] := by simp [List.getD_eq_getElem?_getD, hiS]
      rw [this]
      exact List.getElem_mem hiS
    by_cases h0 : Nat.beq (S.getD i Aff.zero).r 0 = true
    · simp only [h0, ↓reduceIte, Aff.Mem]
      rw [heval_eq 0 _ (by omega)]
      exact hx i
    · have h0f : Nat.beq (S.getD i Aff.zero).r 0 = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      have hnz : (!Nat.beq (S.getD i Aff.zero).r 0) = true := by rw [h0f]; rfl
      have hslot_ge : ¬ (m + countBefore i.val < m) := by omega
      have hfind : (List.finRange n).find? (fun j : Fin n =>
          !Nat.beq (S.getD j Aff.zero).r 0 && Nat.beq (m + countBefore j.val) (m + countBefore i.val)) =
          some i := by
        have hpred_i : (!Nat.beq (S.getD i Aff.zero).r 0 &&
            Nat.beq (m + countBefore i.val) (m + countBefore i.val)) = true := by
          rw [hnz, Nat.beq_eq.mpr rfl]; rfl
        cases hf : (List.finRange n).find? _ with
        | none =>
            have hnone := List.find?_eq_none.mp hf i (List.mem_finRange i)
            rw [hpred_i] at hnone
            exact absurd rfl hnone
        | some j =>
            have hj := List.find?_some hf
            simp only [Bool.and_eq_true, Nat.beq_eq] at hj
            have hjeq : j = i := by
              rcases lt_trichotomy j.val i.val with hlt | heq | hgt
              · have := hcount_strict hlt hj.1; omega
              · exact Fin.ext heq
              · have := hcount_strict hgt hnz; omega
            rw [hjeq]
      have hslotVal : ε' (m + countBefore i.val) =
          (x i - (value p (S.getD i Aff.zero).c + Aff.evalG p ε 0 (S.getD i Aff.zero).g)) /
            nval p (S.getD i Aff.zero).r := by
        simp only [ε', hslot_ge, ↓reduceIte, hfind]
      have hpadLen : (padZeros (m + countBefore i.val) (S.getD i Aff.zero).g).length =
          m + countBefore i.val := by
        unfold padZeros
        split_ifs with hlt
        · simp only [List.length_append, List.length_replicate]; omega
        · omega
      have hrne : nval p (S.getD i Aff.zero).r ≠ 0 := by
        have hne : (S.getD i Aff.zero).r ≠ 0 := by
          intro hr0; rw [hr0] at h0f; exact Bool.false_ne_true h0f.symm
        have hpos : 0 < (S.getD i Aff.zero).r := Nat.pos_of_ne_zero hne
        have : (0 : ℝ) < nval p (S.getD i Aff.zero).r := by
          unfold nval value
          have hs : (0 : ℝ) < scale p := by exact_mod_cast scale_pos p
          rw [Int.ofNat_eq_natCast, Int.cast_natCast]
          positivity
        exact ne_of_gt this
      simp only [Aff.Mem, evalG_append_single, evalG_padZeros, Nat.zero_add]
      rw [heval_eq 0 _ (by omega)]
      have hpadLen' : (padZeros (m + ((S.take i.val).filter fun b => !b.r.beq 0).length)
          (S.getD i Aff.zero).g).length = m + countBefore i.val := hpadLen
      rw [hpadLen', hslotVal]
      change |x i - (value p (S.getD i Aff.zero).c +
        (Aff.evalG p ε 0 (S.getD i Aff.zero).g +
          nval p (S.getD i Aff.zero).r *
            ((x i - (value p (S.getD i Aff.zero).c + Aff.evalG p ε 0 (S.getD i Aff.zero).g)) /
              nval p (S.getD i Aff.zero).r)))| ≤ nval p 0
      rw [mul_div_cancel₀ _ hrne, nval_zero]
      have : x i - (value p (S.getD i Aff.zero).c +
          (Aff.evalG p ε 0 (S.getD i Aff.zero).g +
            (x i - (value p (S.getD i Aff.zero).c + Aff.evalG p ε 0 (S.getD i Aff.zero).g)))) = 0 := by
        ring
      rw [this, abs_zero]
  · have hlen := (hgo 0 S).2
    have hge : S.length ≤ i.val := Nat.not_lt.mp hiS
    have h1 : (promoteRadii S).getD i Aff.zero = Aff.zero := by
      simp only [promoteRadii, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (hlen.symm ▸ hge)]
      rfl
    have h2 : S.getD i Aff.zero = Aff.zero := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rw [h1]
    have hxi := hx i
    rw [h2] at hxi
    simpa [Aff.Mem, Aff.zero, Aff.evalG] using hxi

/-! ### Dropping and Parallel-Merging Generators (Zero Matrix Inversion!) -/

/-- Remove element at index `idx` from a list (no-op if out of bounds). -/
def removeAt {α : Type} : ℕ → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: removeAt k xs

/-- Replace element at index `idx` in a list (no-op if out of bounds). -/
def setAt {α : Type} : ℕ → α → List α → List α
  | _, _, [] => []
  | 0, v, _ :: xs => v :: xs
  | k + 1, v, x :: xs => x :: setAt k v xs

/-- Drop generator column `idx` into every row's independent radius `r`. -/
def dropGen (idx : ℕ) (S : ZSt) : ZSt :=
  S.map fun a => ⟨a.c, removeAt idx a.g, Nat.add a.r (Z.natAbs (a.g.getD idx 0))⟩

/-- Shift noise indices after removing slot `idx`. -/
private def dropEps (idx : ℕ) (ε : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < idx then ε j else ε (j + 1)

private theorem evalG_removeAt (p : ℕ) (ε : ℕ → ℝ) (idx k : ℕ) (g : List Int) :
    Aff.evalG p (dropEps (k + idx) ε) k (removeAt idx g) =
      Aff.evalG p ε k g - value p (g.getD idx 0) * ε (k + idx) := by
  induction idx generalizing k g with
  | zero =>
      cases g with
      | nil => simp [removeAt, Aff.evalG]
      | cons x xs =>
          simp only [removeAt, List.getD_cons_zero, Aff.evalG, Nat.add_zero]
          have hshift : ∀ (m : ℕ) (l : List Int),
              Aff.evalG p (dropEps k ε) (k + m) l = Aff.evalG p ε (k + m + 1) l := by
            intro m l
            induction l generalizing m with
            | nil => rfl
            | cons y ys ih =>
                have hnot : ¬ (k + m < k) := by omega
                simp only [Aff.evalG, dropEps, hnot, ↓reduceIte]
                have := ih (m + 1)
                have e1 : k + (m + 1) = k + m + 1 := by omega
                rw [e1] at this
                rw [this]
          have h0 := hshift 0 xs
          simp only [Nat.add_zero] at h0
          rw [h0]
          ring
  | succ idx ih =>
      cases g with
      | nil => simp [removeAt, Aff.evalG]
      | cons x xs =>
          simp only [removeAt, List.getD_cons_succ, Aff.evalG]
          have hlt : k < k + (idx + 1) := by omega
          have hdrop : dropEps (k + (idx + 1)) ε k = ε k := by simp [dropEps, hlt]
          have heq : k + (idx + 1) = k + 1 + idx := by omega
          rw [hdrop, heq, ih (k + 1) xs]
          ring

theorem inZ_dropGen {n : ℕ} {p : ℕ} (idx : ℕ) {S : ZSt} {x : Fin n → ℝ} (hS : InZ p S x) :
    InZ p (dropGen idx S) x := by
  obtain ⟨ε, hε, hx⟩ := hS
  refine ⟨dropEps idx ε, fun j => by unfold dropEps; split_ifs <;> exact hε _, fun i => ?_⟩
  by_cases hi : i.val < S.length
  · have hget : (dropGen idx S).getD i Aff.zero =
        ⟨(S.getD i Aff.zero).c, removeAt idx (S.getD i Aff.zero).g,
          Nat.add (S.getD i Aff.zero).r (Z.natAbs ((S.getD i Aff.zero).g.getD idx 0))⟩ := by
      simp [dropGen, List.getD_eq_getElem?_getD, hi]
    rw [hget]
    simp only [Aff.Mem, nval_natAdd, ← value_natAbs]
    have hrem := evalG_removeAt p ε idx 0 (S.getD i Aff.zero).g
    simp only [Nat.zero_add] at hrem
    rw [hrem]
    have e : x i - (value p (S.getD i Aff.zero).c +
        (Aff.evalG p ε 0 (S.getD i Aff.zero).g - value p ((S.getD i Aff.zero).g.getD idx 0) * ε idx)) =
        (x i - (value p (S.getD i Aff.zero).c + Aff.evalG p ε 0 (S.getD i Aff.zero).g)) +
          value p ((S.getD i Aff.zero).g.getD idx 0) * ε idx := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (hx i) ?_)
    rw [abs_mul]
    calc _ ≤ |value p ((S.getD i Aff.zero).g.getD idx 0)| * 1 :=
          mul_le_mul_of_nonneg_left (hε idx) (abs_nonneg _)
      _ = _ := mul_one _
  · have hge : S.length ≤ i.val := Nat.not_lt.mp hi
    have h1 : (dropGen idx S).getD i Aff.zero = Aff.zero := by
      simp [dropGen, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    have h2 : S.getD i Aff.zero = Aff.zero := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rw [h1]
    have hxi := hx i
    rw [h2] at hxi
    simpa [Aff.Mem, Aff.zero, Aff.evalG] using hxi

/-- Parallel-merge generator `b` into generator `a` (`a < b`) using untrusted dyadic scalar `α`
representing `α / 2^p`:
  `g_a ε_a + g_b ε_b = ((1 + |α|) g_a) ε'_a + (g_b - α g_a) ε_b`
where `ε'_a = (ε_a + α ε_b) / (1 + |α|) ∈ [-1, 1]`. Zero matrix inversion! -/
def mergeGen (p : ℕ) (a b : ℕ) (α : Int) (S : ZSt) : ZSt :=
  if a < b then
    let absA : Int := Int.ofNat (Z.natAbs α)
    S.map fun row =>
      let ga := row.g.getD a 0
      let gb := row.g.getD b 0
      let sga := Z.shiftRight (Z.mul absA ga) p
      let aga := Z.shiftRight (Z.mul α ga) p
      let newA := Z.add ga sga
      let res := Z.sub gb aga
      let g' := removeAt b (setAt a newA (padZeros (b + 1) row.g))
      ⟨row.c, g', Nat.add row.r (Nat.add (Z.natAbs res) 2)⟩
  else S

private theorem evalG_setAt (p : ℕ) (ε : ℕ → ℝ) (idx k : ℕ) (v : Int) (g : List Int)
    (hidx : idx < g.length) :
    Aff.evalG p ε k (setAt idx v g) =
      Aff.evalG p ε k g + (value p v - value p (g.getD idx 0)) * ε (k + idx) := by
  induction idx generalizing k g with
  | zero =>
      cases g with
      | nil => simp at hidx
      | cons x xs =>
          simp only [setAt, Aff.evalG, List.getD_cons_zero, Nat.add_zero]
          ring
  | succ idx ih =>
      cases g with
      | nil => simp at hidx
      | cons x xs =>
          simp only [List.length_cons] at hidx
          simp only [setAt, Aff.evalG, List.getD_cons_succ]
          have h := ih (k + 1) xs (Nat.lt_of_succ_lt_succ hidx)
          have heq : k + 1 + idx = k + (idx + 1) := by omega
          rw [heq] at h
          rw [h]
          ring

private theorem getD_setAt_ne {α : Type} {a b : ℕ} (hne : a ≠ b) (v d : α) (g : List α) :
    (setAt a v g).getD b d = g.getD b d := by
  induction a generalizing b g with
  | zero =>
      cases g with
      | nil => simp [setAt]
      | cons x xs =>
          cases b with
          | zero => exact absurd rfl hne
          | succ b => simp [setAt]
  | succ a ih =>
      cases g with
      | nil => simp [setAt]
      | cons x xs =>
          cases b with
          | zero => simp [setAt]
          | succ b =>
              simp only [setAt, List.getD_cons_succ]
              exact ih (by omega) xs

private theorem getD_padZeros {m idx : ℕ} (g : List Int) :
    (padZeros m g).getD idx 0 = g.getD idx 0 := by
  unfold padZeros
  split_ifs with hlt
  · by_cases hi : idx < g.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    · have hge : g.length ≤ idx := Nat.not_lt.mp hi
      have h1 : g.getD idx 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rw [h1]
      by_cases hi2 : idx < m
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
          show idx - g.length < m - g.length by omega]
      · simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_replicate]; omega)]
        rfl
  · rfl

private theorem length_padZeros_ge (m : ℕ) (g : List Int) : m ≤ (padZeros m g).length := by
  unfold padZeros
  split_ifs
  · simp only [List.length_append, List.length_replicate]; omega
  · omega

theorem inZ_mergeGen {n : ℕ} {p : ℕ} (a b : ℕ) (α : Int) {S : ZSt} {x : Fin n → ℝ}
    (hS : InZ p S x) : InZ p (mergeGen p a b α S) x := by
  unfold mergeGen
  split_ifs with hab
  · obtain ⟨ε, hε, hx⟩ := hS
    let αR : ℝ := value p α
    have hdenom_pos : 0 < 1 + |αR| := by positivity
    let ε_upd : ℕ → ℝ := fun j =>
      if j = a then (ε a + αR * ε b) / (1 + |αR|) else ε j
    have hε_upd : ∀ j, |ε_upd j| ≤ 1 := by
      intro j
      simp only [ε_upd]
      split_ifs with hja
      · rw [abs_div, abs_of_pos hdenom_pos, div_le_one hdenom_pos]
        calc |ε a + αR * ε b| ≤ |ε a| + |αR * ε b| := abs_add_le _ _
          _ = |ε a| + |αR| * |ε b| := by rw [abs_mul]
          _ ≤ 1 + |αR| * 1 := add_le_add (hε a) (mul_le_mul_of_nonneg_left (hε b) (abs_nonneg _))
          _ = 1 + |αR| := by ring
      · exact hε j
    refine ⟨dropEps b ε_upd, fun j => by unfold dropEps; split_ifs <;> exact hε_upd _, fun i => ?_⟩
    by_cases hi : i.val < S.length
    · let row := S.getD i Aff.zero
      have hget : (S.map fun row =>
          let ga := row.g.getD a 0
          let gb := row.g.getD b 0
          let sga := Z.shiftRight (Z.mul (Int.ofNat (Z.natAbs α)) ga) p
          let aga := Z.shiftRight (Z.mul α ga) p
          let newA := Z.add ga sga
          let res := Z.sub gb aga
          let g' := removeAt b (setAt a newA (padZeros (b + 1) row.g))
          ⟨row.c, g', Nat.add row.r (Nat.add (Z.natAbs res) 2)⟩).getD i Aff.zero =
          let ga := row.g.getD a 0
          let gb := row.g.getD b 0
          let sga := Z.shiftRight (Z.mul (Int.ofNat (Z.natAbs α)) ga) p
          let aga := Z.shiftRight (Z.mul α ga) p
          let newA := Z.add ga sga
          let res := Z.sub gb aga
          let g' := removeAt b (setAt a newA (padZeros (b + 1) row.g))
          ⟨row.c, g', Nat.add row.r (Nat.add (Z.natAbs res) 2)⟩ := by
        simp [row, List.getD_eq_getElem?_getD, hi]
      rw [hget]
      dsimp only
      set ga := row.g.getD a 0
      set gb := row.g.getD b 0
      set absA : Int := Int.ofNat (Z.natAbs α)
      set sga := Z.shiftRight (Z.mul absA ga) p
      set aga := Z.shiftRight (Z.mul α ga) p
      set newA := Z.add ga sga
      set res := Z.sub gb aga
      have hpadLen : b + 1 ≤ (padZeros (b + 1) row.g).length := length_padZeros_ge _ _
      have hrem := evalG_removeAt p ε_upd b 0 (setAt a newA (padZeros (b + 1) row.g))
      simp only [Nat.zero_add] at hrem
      have hset := evalG_setAt p ε_upd a 0 newA (padZeros (b + 1) row.g) (by omega)
      simp only [Nat.zero_add] at hset
      have hgetB : (setAt a newA (padZeros (b + 1) row.g)).getD b 0 = gb := by
        rw [getD_setAt_ne (by omega), getD_padZeros]
      have hgetA : (padZeros (b + 1) row.g).getD a 0 = ga := getD_padZeros _
      -- Compare `evalG p ε_upd 0 (padZeros (b + 1) row.g)` to `evalG p ε 0 row.g`:
      have hupd_diff : Aff.evalG p ε_upd 0 (padZeros (b + 1) row.g) =
          Aff.evalG p ε 0 row.g + value p ga * (ε_upd a - ε a) := by
        have haux : ∀ (k : ℕ) (l : List Int),
            Aff.evalG p ε_upd k l - Aff.evalG p ε k l =
              if k ≤ a ∧ a < k + l.length then
                value p (l.getD (a - k) 0) * (ε_upd a - ε a)
              else 0 := by
          intro k l
          induction l generalizing k with
          | nil => simp [Aff.evalG]
          | cons y ys ih =>
              simp only [Aff.evalG, List.length_cons]
              have hrec := ih (k + 1)
              by_cases hka : k = a
              · subst hka
                have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + ys.length) := by omega
                simp only [hnot, ↓reduceIte] at hrec
                simp only [le_refl, true_and, show k < k + (ys.length + 1) by omega, ↓reduceIte,
                  Nat.sub_self, List.getD_cons_zero]
                linarith
              · have hne : ε_upd k = ε k := by simp [ε_upd, hka]
                rw [hne]
                have heq : value p y * ε k + Aff.evalG p ε_upd (k + 1) ys -
                    (value p y * ε k + Aff.evalG p ε (k + 1) ys) =
                    Aff.evalG p ε_upd (k + 1) ys - Aff.evalG p ε (k + 1) ys := by ring
                rw [heq, hrec]
                by_cases hrange : k ≤ a ∧ a < k + (ys.length + 1)
                · have hrange' : k + 1 ≤ a ∧ a < k + 1 + ys.length := by omega
                  simp only [hrange, hrange']
                  have hsub : a - k = (a - (k + 1)) + 1 := by omega
                  rw [hsub, List.getD_cons_succ]
                · have hrange' : ¬ (k + 1 ≤ a ∧ a < k + 1 + ys.length) := by omega
                  simp only [hrange, hrange', ↓reduceIte]
        have h0 := haux 0 (padZeros (b + 1) row.g)
        have ha_in : 0 ≤ a ∧ a < 0 + (padZeros (b + 1) row.g).length := by omega
        simp only [ha_in, and_self, ↓reduceIte, Nat.sub_zero, hgetA] at h0
        rw [evalG_padZeros p ε] at h0
        linarith
      have hεb : ε_upd b = ε b := by simp [ε_upd, show b ≠ a by omega]
      have hεa : ε_upd a = (ε a + αR * ε b) / (1 + |αR|) := by simp [ε_upd]
      have hnewA_val : value p newA = value p ga + value p sga := by
        simp [newA, Z.add_eq]
      have hres_val : value p res = value p gb - value p aga := by
        simp [res, Z.sub_eq]
      have hsga_err : |(|αR|) * value p ga - value p sga| ≤ nval p 1 := by
        have h1 : |αR| * value p ga = value (p + p) (absA * ga) := by
          rw [value_mul]
          congr 1
          exact value_natAbs p α
        rw [h1]
        simpa [sga, Z.mul_eq] using abs_sub_value_shiftRight_le p (absA * ga)
      have haga_err : |αR * value p ga - value p aga| ≤ nval p 1 := by
        have h1 : αR * value p ga = value (p + p) (α * ga) := by
          rw [value_mul]
        rw [h1]
        simpa [aga, Z.mul_eq] using abs_sub_value_shiftRight_le p (α * ga)
      have hcombine : (1 + |αR|) * value p ga * ε_upd a =
          value p ga * ε a + αR * value p ga * ε b := by
        rw [hεa]
        field_simp [ne_of_gt hdenom_pos]
      have hGeq : Aff.evalG p (dropEps b ε_upd) 0 (removeAt b (setAt a newA (padZeros (b + 1) row.g))) =
          Aff.evalG p ε 0 row.g - (value p ga * ε a + value p gb * ε b) +
            value p newA * ε_upd a := by
        rw [hrem, hset, hgetA, hgetB, hupd_diff, hεb]
        ring
      simp only [Aff.Mem, nval_natAdd, ← value_natAbs]
      have h2 : nval p 2 = nval p 1 + nval p 1 := by
        simpa using nval_add p 1 1
      rw [hGeq, h2]
      have ediff : x i - (value p row.c +
          (Aff.evalG p ε 0 row.g - (value p ga * ε a + value p gb * ε b) +
            value p newA * ε_upd a)) =
          (x i - (value p row.c + Aff.evalG p ε 0 row.g)) +
            ((|αR| * value p ga - value p sga) * ε_upd a +
              (value p res + (value p aga - αR * value p ga)) * ε b) := by
        have : value p newA * ε_upd a - (value p ga * ε a + value p gb * ε b) =
            (value p sga - |αR| * value p ga) * ε_upd a -
              (value p res + (value p aga - αR * value p ga)) * ε b := by
          rw [hnewA_val, hres_val]
          linarith [hcombine]
        linarith
      rw [ediff]
      have hpart1 : |(|αR| * value p ga - value p sga) * ε_upd a| ≤ nval p 1 := by
        rw [abs_mul]
        calc _ ≤ nval p 1 * 1 :=
              mul_le_mul hsga_err (hε_upd a) (abs_nonneg _) (value_nonneg_of_nat p 1)
          _ = nval p 1 := mul_one _
      have hpart2 : |(value p res + (value p aga - αR * value p ga)) * ε b| ≤
          |value p res| + nval p 1 := by
        rw [abs_mul]
        have hinner : |value p res + (value p aga - αR * value p ga)| ≤ |value p res| + nval p 1 := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_sub_comm]
          exact haga_err
        have hnn : 0 ≤ |value p res| + nval p 1 :=
          add_nonneg (abs_nonneg _) (value_nonneg_of_nat p 1)
        calc _ ≤ (|value p res| + nval p 1) * 1 := mul_le_mul hinner (hε b) (abs_nonneg _) hnn
          _ = _ := mul_one _
      have hrow_mem : |x i - (value p row.c + Aff.evalG p ε 0 row.g)| ≤ nval p row.r := hx i
      calc _ ≤ |x i - (value p row.c + Aff.evalG p ε 0 row.g)| +
              |(|αR| * value p ga - value p sga) * ε_upd a +
                (value p res + (value p aga - αR * value p ga)) * ε b| := abs_add_le _ _
        _ ≤ nval p row.r + (|(|αR| * value p ga - value p sga) * ε_upd a| +
              |(value p res + (value p aga - αR * value p ga)) * ε b|) :=
            add_le_add hrow_mem (abs_add_le _ _)
        _ ≤ nval p row.r + (|value p res| + (nval p 1 + nval p 1)) := by linarith
    · have hge : S.length ≤ i.val := Nat.not_lt.mp hi
      have h1 : ∀ (g : Aff → Aff), (S.map g).getD i Aff.zero = Aff.zero := fun g => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rw [h1]
      have h2 : S.getD i Aff.zero = Aff.zero := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      have hxi := hx i
      rw [h2] at hxi
      simpa [Aff.Mem, Aff.zero, Aff.evalG] using hxi
  · exact hS

/-! ### Heuristic generator reduction (untrusted choice, 100% sound via `mergeGen`/`dropGen`) -/

/-- `ℓ₁` norm of generator column `j`. -/
def colNorm (j : ℕ) (S : ZSt) : ℕ :=
  S.foldl (fun acc row => Nat.add acc (Z.natAbs (row.g.getD j 0))) 0

/-- Dot product of generator columns `a` and `b` (unshifted integer product). -/
def colDot (a b : ℕ) (S : ZSt) : Int :=
  S.foldl (fun acc row => Z.add acc (Z.mul (row.g.getD a 0) (row.g.getD b 0))) 0

/-- Estimate residual `ℓ₁` cost of merging column `b` into column `a` with scalar `α`. -/
def mergeCost (p a b : ℕ) (α : Int) (S : ZSt) : ℕ :=
  S.foldl (fun acc row =>
    let ga := row.g.getD a 0
    let gb := row.g.getD b 0
    let res := Z.sub gb (Z.shiftRight (Z.mul α ga) p)
    Nat.add acc (Z.natAbs res)) 0

/-- Structural scan over all pairs `(a, b)` with `a < b < m` to pick the lowest-cost parallel merge. -/
def scanMergePair (p m : ℕ) (S : ZSt) : Option (ℕ × ℕ × Int × ℕ) :=
  let rec scanB (a : ℕ) (daa : Int) (b rem : ℕ) (best : Option (ℕ × ℕ × Int × ℕ)) :
      Option (ℕ × ℕ × Int × ℕ) :=
    match rem with
    | 0 => best
    | r + 1 =>
        let dab := colDot a b S
        let α := Z.fdiv (Z.shiftLeft dab p) daa
        let cost := mergeCost p a b α S
        let best' :=
          match best with
          | none => some (a, b, α, cost)
          | some (_, _, _, bc) => if Nat.ble cost bc then some (a, b, α, cost) else best
        scanB a daa (b + 1) r best'
  let rec scanA (a rem : ℕ) (best : Option (ℕ × ℕ × Int × ℕ)) : Option (ℕ × ℕ × Int × ℕ) :=
    match rem with
    | 0 => best
    | r + 1 =>
        let daa := colDot a a S
        let best' := if Int.blt' 0 daa then scanB a daa (a + 1) r best else best
        scanA (a + 1) r best'
  scanA 0 m none

/-- Find the generator column `< m` with smallest `ℓ₁` norm. -/
def findMinDropCol (m : ℕ) (S : ZSt) : ℕ × ℕ :=
  let rec go (j bestIdx bestCost : ℕ) : ℕ × ℕ :=
    match j with
    | 0 => (bestIdx, bestCost)
    | j' + 1 =>
        let c := colNorm j' S
        if Nat.ble c bestCost then go j' j' c else go j' bestIdx bestCost
  if m = 0 then (0, 0) else go (m - 1) (m - 1) (colNorm (m - 1) S)

/-- Apply a chosen merge-or-drop decision. -/
def applyReduce (p : ℕ) (d : ℕ × ℕ) (cand : Option (ℕ × ℕ × Int × ℕ)) (S : ZSt) : ZSt :=
  match cand with
  | some (a, b, α, cost) =>
      if Nat.ble (Nat.add cost 2) d.2 then mergeGen p a b α S else dropGen d.1 S
  | none => dropGen d.1 S

theorem inZ_applyReduce {n : ℕ} {p : ℕ} (d : ℕ × ℕ) (cand : Option (ℕ × ℕ × Int × ℕ))
    {S : ZSt} {x : Fin n → ℝ} (hS : InZ p S x) :
    InZ p (applyReduce p d cand S) x := by
  cases cand with
  | none => exact inZ_dropGen d.1 hS
  | some q =>
      rcases q with ⟨a, b, α, cost⟩
      unfold applyReduce
      dsimp only
      split_ifs
      · exact inZ_mergeGen a b α hS
      · exact inZ_dropGen d.1 hS

/-- Choose the best pair `(a, b)` with `a < b < m` and dyadic scalar `α` minimizing residual norm,
or drop the smallest column if dropping is cheaper. -/
def bestReduceStep (p m : ℕ) (S : ZSt) : ZSt :=
  applyReduce p (findMinDropCol m S) (scanMergePair p m S) S

theorem inZ_bestReduceStep {n : ℕ} {p : ℕ} (m : ℕ) {S : ZSt} {x : Fin n → ℝ} (hS : InZ p S x) :
    InZ p (bestReduceStep p m S) x :=
  inZ_applyReduce _ _ hS

/-- Reduce a zonotope to at most `maxGens` generators. -/
def reduceZ (p maxGens : ℕ) (S : ZSt) : ZSt :=
  let m := maxGenLen S
  let rec go (steps curM : ℕ) (cur : ZSt) : ZSt :=
    match steps with
    | 0 => cur
    | k + 1 => go k (curM - 1) (bestReduceStep p curM cur)
  if m ≤ maxGens then S else go (m - maxGens) m S

theorem inZ_reduceZ {n : ℕ} {p maxGens : ℕ} {S : ZSt} {x : Fin n → ℝ} (hS : InZ p S x) :
    InZ p (reduceZ p maxGens S) x := by
  unfold reduceZ
  dsimp only
  split_ifs
  · exact hS
  · suffices ∀ (steps curM : ℕ) (cur : ZSt), InZ p cur x →
        InZ p (reduceZ.go p steps curM cur) x from this _ _ S hS
    intro steps
    induction steps with
    | zero => intro _ _ h; exact h
    | succ k ih =>
        intro curM cur h
        exact ih _ _ (inZ_bestReduceStep curM h)

/-! ### Compiled dyadic ODE scheme and single validated zonotope step -/

/-- Detect exact dyadic reciprocal step size `h = 1 / 2^k` so Horner scaling uses pure bit shifts. -/
def dyadicShift? (h : ℚ) : Option ℕ :=
  if h.num == 1 then
    let k := Nat.log2 h.den
    if Nat.beq (Nat.shiftLeft 1 k) h.den then some k else none
  else none

theorem dyadicShift_sound {h : ℚ} {k : ℕ} (hs : dyadicShift? h = some k) :
    (h : ℝ) = (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
  unfold dyadicShift? at hs
  split_ifs at hs with hnum
  · dsimp only at hs
    split_ifs at hs with hden
    · simp only [Option.some.injEq] at hs
      subst hs
      have hnum' : h.num = 1 := beq_iff_eq.mp hnum
      have hden' : h.den = 2 ^ Nat.log2 h.den := by
        have h1 : 1 <<< Nat.log2 h.den = h.den := Nat.beq_eq.mp hden
        rw [Nat.shiftLeft_eq, one_mul] at h1
        exact h1.symm
      rw [Rat.cast_def, hnum', hden']
      simp

/-- Pre-compiled dyadic ODE scheme: all rational constants of `f`, `h`, `lo`, `hi` are enclosed
once into eager lists on grid `2⁻ᵖ`. `h ^ order` is kept as an exact rational numerator/denominator
so tiny powers like `(1/256)^6 = 2⁻⁴⁸` never underflow the `2⁻ᵖ` grid. -/
structure ZScheme (n : ℕ) where
  prec : ℕ
  order : ℕ
  fuel : ℕ
  maxGens : ℕ
  hBall : BallZ
  hShift : Option ℕ
  hPowNum : ℕ
  hPowDen : ℕ
  fList : List (ZExpr n)
  loL : List Int
  hiL : List Int

/-- Compile a rational ODE scheme onto grid `2⁻ᵖ`. -/
def ZScheme.ofField {n : ℕ} (f : Fin n → MExpr n) (h : ℚ) (order prec fuel maxGens : ℕ)
    (lo hi : Fin n → ℚ) : ZScheme n where
  prec := prec
  order := order
  fuel := fuel
  maxGens := maxGens
  hBall := BallZ.ofRat prec h
  hShift := dyadicShift? h
  hPowNum := (h ^ order).num.natAbs
  hPowDen := (h ^ order).den
  fList := List.ofFn fun i => compileExpr prec (f i)
  loL := List.ofFn fun i => (enclose prec (lo i)).hi
  hiL := List.ofFn fun i => (enclose prec (hi i)).lo

/-- Upper bound `max_i |f_i(x)|` on a dyadic box `X`, as a nonnegative grid integer. -/
def maxAbsZList {n : ℕ} (p : ℕ) (fList : List (ZExpr n)) (X : List BallZ) : ℕ :=
  fList.foldl (fun acc fi => maxNat acc (evalBall p X fi).absUB) 0

theorem le_maxAbsZList {n : ℕ} (p : ℕ) (f : Fin n → MExpr n) (X : List BallZ) (i : Fin n) :
    (evalBall p X (compileExpr p (f i))).absUB ≤
      maxAbsZList p (List.ofFn fun j => compileExpr p (f j)) X := by
  unfold maxAbsZList
  suffices ∀ (acc : ℕ) (l : List (ZExpr n)),
      acc ≤ l.foldl (fun a fi => maxNat a (evalBall p X fi).absUB) acc ∧
      ∀ e ∈ l, (evalBall p X e).absUB ≤ l.foldl (fun a fi => maxNat a (evalBall p X fi).absUB) acc by
    apply (this 0 _).2
    rw [List.mem_ofFn]
    exact ⟨i, rfl⟩
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons e es ih =>
      simp only [List.foldl_cons]
      have h1 := ih (maxNat acc (evalBall p X e).absUB)
      have hm : maxNat acc (evalBall p X e).absUB = max acc (evalBall p X e).absUB := maxNat_eq _ _
      constructor
      · have hle : acc ≤ maxNat acc (evalBall p X e).absUB := by rw [hm]; exact le_max_left _ _
        exact hle.trans h1.1
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hys
        · have hle : (evalBall p X y).absUB ≤ maxNat acc (evalBall p X y).absUB := by
            rw [hm]; exact le_max_right _ _
          exact hle.trans h1.1
        · exact h1.2 y hys

/-- Widen every ball in a box by `a : Nat` grid units. -/
def widenBox (X : List BallZ) (a : ℕ) : List BallZ :=
  X.map fun b => ⟨b.c, Nat.add b.r a⟩

/-- Doubling search for an a priori widening `a : Nat` satisfying `h * M ≤ a` on grid `2⁻ᵖ`. -/
def findAZ {n : ℕ} (p : ℕ) (fList : List (ZExpr n)) (hUB : ℕ) (X : List BallZ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a =>
      let M := maxAbsZList p fList (widenBox X a)
      if Nat.ble (ceilShift (Nat.mul hUB M) p) a then a
      else findAZ p fList hUB X k (Nat.add (Nat.mul 2 a) 1)

/-- Check that every ball `(c, r)` in `X` lies inside `[loL, hiL]` on grid `2⁻ᵖ`. -/
def inBoundsZList : List Int → List Int → List BallZ → Bool
  | [], [], [] => true
  | l :: ls, u :: us, b :: bs =>
      Int.ble' l (Z.sub b.c (Int.ofNat b.r)) &&
      Int.ble' (Z.add b.c (Int.ofNat b.r)) u &&
      inBoundsZList ls us bs
  | _, _, _ => false

private theorem inBoundsZList_get {ls us : List Int} {bs : List BallZ}
    (h : inBoundsZList ls us bs = true) :
    ls.length = bs.length ∧ us.length = bs.length ∧
    ∀ (k : ℕ) (hl : k < ls.length) (hu : k < us.length) (hb : k < bs.length),
      ls[k] ≤ bs[k].c - Int.ofNat bs[k].r ∧ bs[k].c + Int.ofNat bs[k].r ≤ us[k] := by
  induction ls generalizing us bs with
  | nil =>
      cases us <;> cases bs <;> simp [inBoundsZList] at h ⊢
  | cons l ls ih =>
      cases us with
      | nil => simp [inBoundsZList] at h
      | cons u us =>
          cases bs with
          | nil => simp [inBoundsZList] at h
          | cons b bs =>
              simp only [inBoundsZList, Bool.and_eq_true, Z.ble'_iff, Z.sub_eq, Z.add_eq] at h
              obtain ⟨⟨hlo, hhi⟩, hrest⟩ := h
              obtain ⟨hl, hu, hget⟩ := ih hrest
              refine ⟨by simp [hl], by simp [hu], fun k hkl hku hkb => ?_⟩
              cases k with
              | zero => exact ⟨hlo, hhi⟩
              | succ k =>
                  exact hget k (Nat.lt_of_succ_lt_succ hkl) (Nat.lt_of_succ_lt_succ hku)
                    (Nat.lt_of_succ_lt_succ hkb)

theorem within_of_inBoundsZList {n : ℕ} {p : ℕ} {lo hi : Fin n → ℚ} {X : List BallZ}
    (h : inBoundsZList (List.ofFn fun i => (enclose p (lo i)).hi)
      (List.ofFn fun i => (enclose p (hi i)).lo) X = true)
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, (X.getD i.val BallZ.zero).Mem p (x i)) : Within lo hi x := by
  obtain ⟨hl, hu, hget⟩ := inBoundsZList_get h
  have hXlen : X.length = n := by
    have : (List.ofFn fun i : Fin n => (enclose p (lo i)).hi).length = n := by simp
    omega
  intro i
  have hi' := hget i.val (by simp) (by simp) (by omega)
  simp only [List.getElem_ofFn] at hi'
  have hXeq : X[i.val]'(by omega) = X.getD i.val BallZ.zero := by
    simp [List.getD_eq_getElem?_getD, show i.val < X.length by omega]
  rw [hXeq] at hi'
  have hlo_encl : (lo i : ℝ) ≤ value p (enclose p (lo i)).hi := by
    have hb := (divBounds_shiftLeft_bounds (α := ℝ) p (lo i).num (Int.ofNat (lo i).den)
      (Int.ofNat_ne_zero.mpr (lo i).den_nz)).2
    have henc : enclose p (lo i) = divBounds ((lo i).num <<< p) (lo i).den := enclose_def p (lo i)
    rw [Rat.cast_def]
    simpa [henc, value] using hb
  have hhi_encl : value p (enclose p (hi i)).lo ≤ (hi i : ℝ) := by
    have hb := (divBounds_shiftLeft_bounds (α := ℝ) p (hi i).num (Int.ofNat (hi i).den)
      (Int.ofNat_ne_zero.mpr (hi i).den_nz)).1
    have henc : enclose p (hi i) = divBounds ((hi i).num <<< p) (hi i).den := enclose_def p (hi i)
    rw [Rat.cast_def]
    simpa [henc, value] using hb
  have h1 : value p (enclose p (lo i)).hi ≤
      value p (X.getD i.val BallZ.zero).c - nval p (X.getD i.val BallZ.zero).r := by
    simpa [nval, value_sub] using (value_le_value_iff p _ _).mpr hi'.1
  have h2 : value p (X.getD i.val BallZ.zero).c + nval p (X.getD i.val BallZ.zero).r ≤
      value p (enclose p (hi i)).lo := by
    simpa [nval, value_add] using (value_le_value_iff p _ _).mpr hi'.2
  have hmem := abs_le.mp (hx i)
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Horner evaluation on a reverse-ordered coefficient list `[c_{d-1}, ..., c_0]`. Uses pure bit
shifts when `hShift = some k` (i.e. `h = 2⁻ᵏ`), otherwise scalar `Aff.mulBall`. -/
def hornerRev (p : ℕ) (hBall : BallZ) (hShift : Option ℕ) (rowRev : List Aff) : Aff :=
  match hShift with
  | some k => rowRev.foldl (fun acc c => c.add (acc.shiftRight k)) Aff.zero
  | none => rowRev.foldl (fun acc c => c.add (acc.mulBall p hBall)) Aff.zero

private theorem hornerRev_foldl_sound {p : ℕ} {ε : ℕ → ℝ} {scaleH : Aff → Aff} {hR : ℝ}
    (hscale : ∀ {a v}, a.Mem p ε v → (scaleH a).Mem p ε (hR * v))
    (rowRev : List Aff) (vals : ℕ → ℝ) (acc : Aff) (v0 : ℝ) (hacc : acc.Mem p ε v0)
    (hrow : ∀ j < rowRev.length, (rowRev.getD j Aff.zero).Mem p ε (vals (rowRev.length - 1 - j))) :
    (rowRev.foldl (fun a c => c.add (scaleH a)) acc).Mem p ε
      (hR ^ rowRev.length * v0 + ∑ k ∈ Finset.range rowRev.length, hR ^ k * vals k) := by
  induction rowRev generalizing acc v0 with
  | nil =>
      simpa using hacc
  | cons c cs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have hc : c.Mem p ε (vals cs.length) := by
        have h0 := hrow 0 (Nat.zero_lt_succ _)
        simpa [Nat.add_sub_cancel] using h0
      have hacc' : (c.add (scaleH acc)).Mem p ε (vals cs.length + hR * v0) :=
        Aff.mem_add hc (hscale hacc)
      have hcs : ∀ j < cs.length, (cs.getD j Aff.zero).Mem p ε (vals (cs.length - 1 - j)) := by
        intro j hj
        have h1 := hrow (j + 1) (Nat.succ_lt_succ hj)
        simp only [List.length_cons, List.getD_cons_succ] at h1
        have e : cs.length + 1 - 1 - (j + 1) = cs.length - 1 - j := by omega
        rwa [e] at h1
      have hres := ih (c.add (scaleH acc)) (vals cs.length + hR * v0) hacc' hcs
      have heq : hR ^ cs.length * (vals cs.length + hR * v0) +
          ∑ k ∈ Finset.range cs.length, hR ^ k * vals k =
          hR ^ (cs.length + 1) * v0 + ∑ k ∈ Finset.range (cs.length + 1), hR ^ k * vals k := by
        rw [Finset.sum_range_succ, pow_succ]
        ring
      rwa [heq] at hres

private theorem hornerRev_sound {p : ℕ} {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1)
    {h : ℚ} (rowRev : List Aff) (vals : ℕ → ℝ)
    (hrow : ∀ j < rowRev.length, (rowRev.getD j Aff.zero).Mem p ε (vals (rowRev.length - 1 - j))) :
    (hornerRev p (BallZ.ofRat p h) (dyadicShift? h) rowRev).Mem p ε
      (∑ k ∈ Finset.range rowRev.length, (h : ℝ) ^ k * vals k) := by
  unfold hornerRev
  cases hs : dyadicShift? h with
  | some k =>
      have hh := dyadicShift_sound hs
      have hscale : ∀ {a : Aff} {v : ℝ}, a.Mem p ε v → (a.shiftRight k).Mem p ε ((h : ℝ) * v) := by
        intro a v ha
        rw [hh, one_div_mul_eq_div]
        exact Aff.mem_shiftRight hε ha
      simpa using hornerRev_foldl_sound hscale rowRev vals Aff.zero 0 (Aff.mem_zero p ε) hrow
  | none =>
      have hscale : ∀ {a : Aff} {v : ℝ}, a.Mem p ε v →
          (a.mulBall p (BallZ.ofRat p h)).Mem p ε ((h : ℝ) * v) :=
        fun ha => Aff.mem_mulBall hε (BallZ.mem_ofRat p h) ha
      simpa using hornerRev_foldl_sound hscale rowRev vals Aff.zero 0 (Aff.mem_zero p ε) hrow

/-- Core validated step given a precomputed outer box `X0` and a priori widening `a`. -/
def zstepCoreWithBox {n : ℕ} (σ : ZScheme n) (X0 : List BallZ) (a : ℕ) (S : ZSt) : Option ZSt :=
  if σ.order = 0 then none
  else if S.length ≠ n then none
  else
    let p := σ.prec
    let hUB := σ.hBall.absUB
    let Y0 := widenBox X0 a
    let M := maxAbsZList p σ.fList Y0
    if Nat.ble (ceilShift (Nat.mul hUB M) p) a && inBoundsZList σ.loL σ.hiL Y0 then
      -- Reverse-order AD Taylor jet in Aff directly on S (no pre-promotion doubling!)
      let affJet := buildJetRev Aff.zero Aff.ofBallZ Aff.add Aff.sub (Aff.mul p)
        (fun b a => a.mulBall p b) Aff.divNat σ.fList S (σ.order - 1)
      -- Reverse-order AD Taylor jet in BallZ on a priori box Y0 up to order (head = order-th coeff)
      let remJet := buildJetRev BallZ.zero id BallZ.add BallZ.sub (BallZ.mul p)
        (BallZ.mul p) BallZ.divNat σ.fList Y0 σ.order
      let Snext : ZSt := List.zipWith (fun aRow rRow =>
          let polyAff := hornerRev p σ.hBall σ.hShift aRow
          let remCoeff := rRow.headD BallZ.zero
          let remRad := match σ.hShift with
            | some k => ceilShift remCoeff.absUB (Nat.mul k σ.order)
            | none => ceilDiv (Nat.mul σ.hPowNum remCoeff.absUB) σ.hPowDen
          ⟨polyAff.c, polyAff.g, Nat.add polyAff.r remRad⟩) affJet remJet
      some (promoteRadii Snext)
    else none

/-- Core validated step given an explicit a priori widening `a`, without generator reduction.
Shared by the unhinted `zstep`, the hinted kernel verifier `zstepHint`, and the untrusted planner
`zplanHints`. -/
def zstepCore {n : ℕ} (σ : ZScheme n) (a : ℕ) (S : ZSt) : Option ZSt :=
  zstepCoreWithBox σ (S.map Aff.toBallZ) a S

theorem zstepCore_sound {n : ℕ} {f : Fin n → MExpr n} {h : ℚ}
    {order prec fuel maxGens a : ℕ} {lo hi : Fin n → ℚ} {S S' : ZSt}
    (hh : 0 ≤ h)
    (hs : zstepCore (ZScheme.ofField f h order prec fuel maxGens lo hi) a S = some S')
    {x₀ : Fin n → ℝ} (hx₀ : InZ prec S x₀) :
    ∃ z : ℝ → Fin n → ℝ, z 0 = x₀ ∧ IsSolOn (field f) z 0 h ∧
      (∀ t ∈ Icc (0 : ℝ) h, Within lo hi (z t)) ∧ InZ prec S' (z h) := by
  set σ := ZScheme.ofField f h order prec fuel maxGens lo hi with hσ
  unfold zstepCore zstepCoreWithBox at hs
  dsimp only [σ, ZScheme.ofField] at hs
  by_cases hord : order = 0
  · simp [hord] at hs
  simp only [hord, ↓reduceIte] at hs
  by_cases hlen_ne : S.length ≠ n
  · simp [hlen_ne] at hs
  simp only [hlen_ne, ↓reduceIte] at hs
  have hlen : S.length = n := not_ne_iff.mp hlen_ne
  obtain ⟨hcheck, hS'_eq⟩ := ite_some hs
  simp only [Bool.and_eq_true, Nat.ble_eq] at hcheck
  obtain ⟨hMh_nat, hinB⟩ := hcheck
  have hS' : S' = _ := hS'_eq.symm
  -- 1. Extract bounding box of S and apply `Flow.exists_local`
  obtain ⟨ε, hε, hx_S⟩ := hx₀
  let X0 : List BallZ := S.map Aff.toBallZ
  have hX0len : X0.length = n := by simp [X0, hlen]
  have hX0mem : ∀ i : Fin n, (X0.getD i.val BallZ.zero).Mem prec (x₀ i) := by
    intro i
    have hi : (i : ℕ) < S.length := hlen.symm ▸ i.2
    have hget : X0.getD i.val BallZ.zero = (S.getD i.val Aff.zero).toBallZ := by
      simp [X0, List.getD_eq_getElem?_getD, hi]
    rw [hget]
    exact Aff.mem_toBallZ hε (hx_S i)
  let hUB := σ.hBall.absUB
  let Y0 := widenBox X0 a
  let M := maxAbsZList prec σ.fList Y0
  let cQ : Fin n → ℚ := fun i => toRat prec (X0.getD i.val BallZ.zero).c
  let rQ : Fin n → ℚ := fun i => toRat prec (Int.ofNat (X0.getD i.val BallZ.zero).r)
  let aQ : ℚ := toRat prec (Int.ofNat a)
  let MQ : ℚ := toRat prec (Int.ofNat M)
  have hBox0 : InBox cQ rQ x₀ := by
    intro i
    simpa [cQ, rQ, cast_toRat, BallZ.Mem, nval] using hX0mem i
  have hY0_of_InBox : ∀ x, InBox cQ (fun i => rQ i + aQ) x →
      ∀ i : Fin n, (Y0.getD i.val BallZ.zero).Mem prec (x i) := by
    intro x hx i
    have hi : (i : ℕ) < X0.length := hX0len.symm ▸ i.2
    have hget : Y0.getD i.val BallZ.zero =
        ⟨(X0.getD i.val BallZ.zero).c, Nat.add (X0.getD i.val BallZ.zero).r a⟩ := by
      simp [Y0, widenBox, List.getD_eq_getElem?_getD, hi]
    rw [hget]
    have hxi := hx i
    simpa [BallZ.Mem, cQ, rQ, aQ, cast_toRat, nval_natAdd, nval] using hxi
  have haQ : 0 ≤ aQ := by
    have : (0 : ℝ) ≤ (aQ : ℝ) := by simpa [aQ, cast_toRat, nval] using value_nonneg_of_nat prec a
    exact_mod_cast this
  have hMQ : 0 ≤ MQ := by
    have : (0 : ℝ) ≤ (MQ : ℝ) := by simpa [MQ, cast_toRat, nval] using value_nonneg_of_nat prec M
    exact_mod_cast this
  have hMhQ : h * MQ ≤ aQ := by
    have hR : (h : ℝ) * (MQ : ℝ) ≤ (aQ : ℝ) := by
      have hhle : |(h : ℝ)| ≤ nval prec hUB := BallZ.abs_le_absUB (BallZ.mem_ofRat prec h)
      have hhle' : (h : ℝ) ≤ nval prec hUB := (le_abs_self _).trans hhle
      have hM0 : (0 : ℝ) ≤ nval prec M := value_nonneg_of_nat prec M
      have hmul_val : nval prec hUB * nval prec M =
          value (prec + prec) (Int.ofNat (Nat.mul hUB M)) := by
        simp [nval, ← value_mul]
      calc (h : ℝ) * (MQ : ℝ) = (h : ℝ) * nval prec M := by simp [MQ, cast_toRat, nval]
        _ ≤ nval prec hUB * nval prec M := mul_le_mul_of_nonneg_right hhle' hM0
        _ = value (prec + prec) (Int.ofNat (Nat.mul hUB M)) := hmul_val
        _ ≤ nval prec (ceilShift (Nat.mul hUB M) prec) := value_le_nval_ceilShift prec _
        _ ≤ nval prec a := (nval_le_iff prec _ _).mpr hMh_nat
        _ = (aQ : ℝ) := by simp [aQ, cast_toRat, nval]
    exact_mod_cast hR
  have hbound : ∀ x, InBox cQ (fun i => rQ i + aQ) x → ∀ i, |(f i).denote x| ≤ (MQ : ℝ) := by
    intro x hx i
    have h1 := BallZ.abs_le_absUB (evalBall_sound prec (f i) (hY0_of_InBox x hx))
    have h2 : nval prec (evalBall prec Y0 (compileExpr prec (f i))).absUB ≤ nval prec M :=
      (nval_le_iff prec _ _).mpr (le_maxAbsZList prec f Y0 i)
    simpa [MQ, cast_toRat, nval] using h1.trans h2
  obtain ⟨z, hz0, hz, hzY⟩ := exists_local f haQ hMQ hh hMhQ hbound hBox0
  refine ⟨z, hz0, hz, fun t ht => within_of_inBoundsZList hinB (hY0_of_InBox (z t) (hzY t ht)), ?_⟩
  -- 2. Establish `InZ prec Snext (z h)`, then apply `inZ_promoteRadii`
  rw [hS']
  apply inZ_promoteRadii
  -- Reverse-order Aff Taylor jet at x₀
  have hAffJet := buildJetRev_sound (P := Aff.Mem prec ε)
    (zero := Aff.zero) (ofBall := Aff.ofBallZ) (add := Aff.add) (sub := Aff.sub)
    (mul := Aff.mul prec) (mulBall := fun b a => a.mulBall prec b) (divNat := Aff.divNat)
    (Aff.mem_zero prec ε) (fun hb => Aff.mem_ofBallZ ε hb)
    (fun ha hb => Aff.mem_add ha hb) (fun ha hb => Aff.mem_sub ha hb)
    (fun ha hb => Aff.mem_mul hε ha hb) (fun hb ha => Aff.mem_mulBall hε hb ha)
    (fun hk ha => Aff.mem_divNat hε ha hk)
    f hlen hx_S (order - 1)
  -- Reverse-order BallZ remainder jet on Y0
  have hY0len : Y0.length = n := by simp [Y0, widenBox, hX0len]
  have hRemLen : (buildJetRev BallZ.zero id BallZ.add BallZ.sub (BallZ.mul prec) (BallZ.mul prec)
      BallZ.divNat σ.fList Y0 order).length = n := by
    have hBJ := buildJetRev_sound (P := BallZ.Mem prec)
      (zero := BallZ.zero) (ofBall := id) (add := BallZ.add) (sub := BallZ.sub)
      (mul := BallZ.mul prec) (mulBall := BallZ.mul prec) (divNat := BallZ.divNat)
      (BallZ.mem_zero prec) (fun hb => hb)
      (fun ha hb => BallZ.mem_add ha hb) (fun ha hb => BallZ.mem_sub ha hb)
      (fun ha hb => BallZ.mem_mul ha hb) (fun hb ha => BallZ.mem_mul hb ha)
      (fun hk ha => BallZ.mem_divNat ha hk)
      f hY0len (hY0_of_InBox x₀ (by
        intro i
        have h0 := hBox0 i
        have haR : (0 : ℝ) ≤ (aQ : ℝ) := by exact_mod_cast haQ
        simpa [InBox] using h0.trans (by linarith))) order
    exact hBJ.1
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have hmem_h : (h : ℝ) ∈ Icc (0 : ℝ) h := ⟨hh', le_rfl⟩
  set affJet := buildJetRev Aff.zero Aff.ofBallZ Aff.add Aff.sub (Aff.mul prec)
    (fun b a => a.mulBall prec b) Aff.divNat (List.ofFn fun i => compileExpr prec (f i)) S (order - 1)
  set remJet := buildJetRev BallZ.zero id BallZ.add BallZ.sub (BallZ.mul prec)
    (BallZ.mul prec) BallZ.divNat (List.ofFn fun i => compileExpr prec (f i)) Y0 order
  have hAffLen : affJet.length = n := hAffJet.1
  refine ⟨ε, hε, fun i => ?_⟩
  have hiA : i.val < affJet.length := hAffLen.symm ▸ i.2
  have hiR : i.val < remJet.length := hRemLen.symm ▸ i.2
  have hzipGet : ∀ (fn : List Aff → List BallZ → Aff),
      (List.zipWith fn affJet remJet).getD i.val Aff.zero =
        fn (affJet.getD i.val []) (remJet.getD i.val []) := fun fn => by
    simp [List.getD_eq_getElem?_getD, hiA, hiR]
  rw [hzipGet]
  -- Bound the polynomial part via `hornerRev_sound`
  let rowRev := affJet.getD i.val []
  have hrowLen : rowRev.length = order := by
    have := hAffJet.2.1 i
    change rowRev.length = order - 1 + 1 at this
    omega
  have hpoly : (hornerRev prec σ.hBall σ.hShift rowRev).Mem prec ε
      (taylorVal f h order (.var i) x₀) := by
    have hhor := hornerRev_sound (h := h) hε rowRev (fun k => lieCoeff f k (.var i) x₀)
      (fun j hj => by
        have hmem := hAffJet.2.2 i j (by omega)
        have heq : rowRev.length - 1 - j = order - 1 - j := by omega
        rwa [heq])
    have htv : ∑ k ∈ Finset.range rowRev.length, (h : ℝ) ^ k * lieCoeff f k (.var i) x₀ =
        taylorVal f h order (.var i) x₀ := by
      rw [hrowLen, taylorVal]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [lieCoeff]
      ring
    rwa [htv] at hhor
  -- Bound the remainder part via `Flow.taylor_bound` + `buildJetRev_sound` on `BallZ`
  let remCoeff := (remJet.getD i.val []).headD BallZ.zero
  have hK : ∀ x, InBox cQ (fun j => rQ j + aQ) x →
      |(lieN f order (.var i)).denote x| ≤ (order ! : ℝ) * nval prec remCoeff.absUB := by
    intro x hx
    have hBJ := buildJetRev_sound (P := BallZ.Mem prec)
      (zero := BallZ.zero) (ofBall := id) (add := BallZ.add) (sub := BallZ.sub)
      (mul := BallZ.mul prec) (mulBall := BallZ.mul prec) (divNat := BallZ.divNat)
      (BallZ.mem_zero prec) (fun hb => hb)
      (fun ha hb => BallZ.mem_add ha hb) (fun ha hb => BallZ.mem_sub ha hb)
      (fun ha hb => BallZ.mem_mul ha hb) (fun hb ha => BallZ.mem_mul hb ha)
      (fun hk ha => BallZ.mem_divNat ha hk)
      f hY0len (hY0_of_InBox x hx) order
    have hmem := hBJ.2.2 i 0 (Nat.zero_le order)
    have hhd : remCoeff = (remJet.getD i.val []).getD 0 BallZ.zero := by
      change (remJet.getD i.val []).headD BallZ.zero = _
      cases remJet.getD i.val [] <;> rfl
    rw [← hhd, Nat.sub_zero] at hmem
    have habs := BallZ.abs_le_absUB hmem
    unfold lieCoeff at habs
    have hfac : (0 : ℝ) < (order ! : ℝ) := by exact_mod_cast order.factorial_pos
    rw [abs_div, abs_of_pos hfac, div_le_iff₀ hfac, mul_comm] at habs
    exact habs
  have htb := taylor_bound hz hzY order (.var i)
    ((order ! : ℝ) * nval prec remCoeff.absUB) hK h hmem_h
  rw [hz0] at htb
  have hfac_ne : (order ! : ℝ) ≠ 0 := by exact_mod_cast order.factorial_ne_zero
  have hrem_le : |z h i - taylorVal f h order (.var i) x₀| ≤
      nval prec (match σ.hShift with
        | some k => ceilShift remCoeff.absUB (Nat.mul k order)
        | none => ceilDiv (Nat.mul σ.hPowNum remCoeff.absUB) σ.hPowDen) := by
    have h1 : |z h i - taylorVal f h order (.var i) x₀| ≤
        (h : ℝ) ^ order * nval prec remCoeff.absUB := by
      have htb' := htb
      simp only [MExpr.denote] at htb'
      calc _ ≤ (order ! : ℝ) * nval prec remCoeff.absUB * (h : ℝ) ^ order / (order ! : ℝ) := htb'
        _ = (h : ℝ) ^ order * nval prec remCoeff.absUB := by field_simp [hfac_ne]
    cases hsft : σ.hShift with
    | some k =>
        have hh_eq := dyadicShift_sound (show dyadicShift? h = some k from hsft)
        have hpow_eq : (h : ℝ) ^ order * nval prec remCoeff.absUB =
            value (prec + Nat.mul k order) (Int.ofNat remCoeff.absUB) := by
          rw [hh_eq, one_div_pow]
          simp only [nval, value, scale_eq_pow, pow_add, pow_mul, Nat.mul_eq,
            Int.ofNat_eq_natCast, Int.cast_natCast]
          push_cast
          field_simp
        exact (h1.trans_eq hpow_eq).trans (value_le_nval_ceilShift_gen prec (Nat.mul k order) remCoeff.absUB)
    | none =>
        have hpow_eq : (h : ℝ) ^ order = (σ.hPowNum : ℝ) / (σ.hPowDen : ℝ) := by
          have hnn : (0 : ℚ) ≤ h ^ order := pow_nonneg hh order
          have hnum_nn : (0 : ℤ) ≤ (h ^ order).num := Rat.num_nonneg.mpr hnn
          have hnum_eq : ((σ.hPowNum : ℕ) : ℝ) = ((h ^ order).num : ℝ) := by
            have h1 : (((h ^ order).num.natAbs : ℕ) : ℤ) = (h ^ order).num :=
              Int.natAbs_of_nonneg hnum_nn
            change (((h ^ order).num.natAbs : ℕ) : ℝ) = ((h ^ order).num : ℝ)
            rw [← Int.cast_natCast, h1]
          have hcast : ((h ^ order : ℚ) : ℝ) = (h : ℝ) ^ order := by push_cast; rfl
          rw [← hcast, Rat.cast_def, hnum_eq]
          rfl
        have hden_pos : 0 < σ.hPowDen := Nat.pos_of_ne_zero (h ^ order).den_nz
        have hmul_val : (σ.hPowNum : ℝ) / (σ.hPowDen : ℝ) * nval prec remCoeff.absUB =
            nval prec (Nat.mul σ.hPowNum remCoeff.absUB) / (σ.hPowDen : ℝ) := by
          unfold nval value
          simp only [Nat.mul_eq, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]
          push_cast
          ring
        calc _ ≤ (h : ℝ) ^ order * nval prec remCoeff.absUB := h1
          _ = (σ.hPowNum : ℝ) / (σ.hPowDen : ℝ) * nval prec remCoeff.absUB := by rw [hpow_eq]
          _ = nval prec (Nat.mul σ.hPowNum remCoeff.absUB) / (σ.hPowDen : ℝ) := hmul_val
          _ ≤ nval prec (ceilDiv (Nat.mul σ.hPowNum remCoeff.absUB) σ.hPowDen) :=
              nval_div_le_ceilDiv prec _ hden_pos
  -- Combine polynomial Aff enclosure and remainder bound
  simp only [Aff.Mem, nval_natAdd]
  change |z (↑h) i - (value prec (hornerRev prec σ.hBall σ.hShift rowRev).c +
      Aff.evalG prec ε 0 (hornerRev prec σ.hBall σ.hShift rowRev).g)| ≤
      nval prec (hornerRev prec σ.hBall σ.hShift rowRev).r +
        nval prec (match σ.hShift with
          | some k => ceilShift remCoeff.absUB (Nat.mul k order)
          | none => ceilDiv (Nat.mul σ.hPowNum remCoeff.absUB) σ.hPowDen)
  have e : z h i - (value prec (hornerRev prec σ.hBall σ.hShift rowRev).c +
      Aff.evalG prec ε 0 (hornerRev prec σ.hBall σ.hShift rowRev).g) =
      (taylorVal f h order (.var i) x₀ -
        (value prec (hornerRev prec σ.hBall σ.hShift rowRev).c +
          Aff.evalG prec ε 0 (hornerRev prec σ.hBall σ.hShift rowRev).g)) +
        (z h i - taylorVal f h order (.var i) x₀) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hpoly hrem_le)

/-- One self-contained validated fixed-point dyadic zonotope step. -/
def zstep {n : ℕ} (σ : ZScheme n) (S : ZSt) : Option ZSt :=
  let p := σ.prec
  let X0 : List BallZ := S.map Aff.toBallZ
  let hUB := σ.hBall.absUB
  let a0 := ceilShift (Nat.mul hUB (maxAbsZList p σ.fList X0)) p
  let a := findAZ p σ.fList hUB X0 σ.fuel a0
  match zstepCoreWithBox σ X0 a S with
  | some Snext => some (reduceZ p σ.maxGens Snext)
  | none => none

theorem zstep_sound {n : ℕ} {f : Fin n → MExpr n} {h : ℚ}
    {order prec fuel maxGens : ℕ} {lo hi : Fin n → ℚ} {S S' : ZSt}
    (hh : 0 ≤ h)
    (hs : zstep (ZScheme.ofField f h order prec fuel maxGens lo hi) S = some S')
    {x₀ : Fin n → ℝ} (hx₀ : InZ prec S x₀) :
    ∃ z : ℝ → Fin n → ℝ, z 0 = x₀ ∧ IsSolOn (field f) z 0 h ∧
      (∀ t ∈ Icc (0 : ℝ) h, Within lo hi (z t)) ∧ InZ prec S' (z h) := by
  unfold zstep at hs
  dsimp only at hs
  split at hs
  · rename_i Snext hcore
    simp only [Option.some.injEq] at hs
    obtain ⟨z, hz0, hz, hB, hE⟩ := zstepCore_sound hh hcore hx₀
    exact ⟨z, hz0, hz, hB, hs ▸ inZ_reduceZ hE⟩
  · simp at hs

/-! ### Multi-step runs, checkpoint chains, and target bounds -/

/-- Run `N + 1` validated zonotope steps. -/
def zrun {n : ℕ} (σ : ZScheme n) : ℕ → ZSt → Option ZSt
  | 0, S => zstep σ S
  | N + 1, S =>
      match zstep σ S with
      | some S₁ => zrun σ N S₁
      | none => none

theorem zrun_reach {n : ℕ} {f : Fin n → MExpr n} {h : ℚ}
    {order prec fuel maxGens : ℕ} {lo hi : Fin n → ℚ} (hh : 0 ≤ h) (N : ℕ) {S S' : ZSt}
    (hr : zrun (ZScheme.ofField f h order prec fuel maxGens lo hi) N S = some S') :
    Reach f (((N + 1 : ℕ) : ℝ) * h) lo hi (InZ prec S) (InZ prec S') := by
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  induction N generalizing S with
  | zero =>
      intro x₀ hx₀
      simpa using zstep_sound hh hr hx₀
  | succ N ih =>
      rw [zrun] at hr
      cases hst : zstep (ZScheme.ofField f h order prec fuel maxGens lo hi) S with
      | none => simp [hst] at hr
      | some S₁ =>
          simp only [hst] at hr
          have hstep : Reach f h lo hi (InZ prec S) (InZ prec S₁) :=
            fun x₀ hx₀ => zstep_sound hh hst hx₀
          have hT : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * h := by positivity
          have hc := Reach.trans hh' hT hstep (ih hr)
          have e : (h : ℝ) + ((N + 1 : ℕ) : ℝ) * h = ((N + 1 + 1 : ℕ) : ℝ) * h := by
            push_cast; ring
          rwa [e] at hc

/-- Exact equality check for `Aff` (structurally fast for kernel). -/
def affEq (a b : Aff) : Bool :=
  Int.beq' a.c b.c && Nat.beq a.r b.r &&
    (a.g.length == b.g.length) &&
    (List.zipWith Int.beq' a.g b.g).all id

private theorem list_eq_of_zipWith {α : Type} {f : α → α → Bool}
    (hf : ∀ {x y}, f x y = true → x = y) :
    ∀ {a b : List α}, a.length = b.length → (List.zipWith f a b).all id = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hzip => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at hzip
      rw [hf hzip.1, list_eq_of_zipWith hf hlen hzip.2]

private theorem affEq_eq_true {a b : Aff} (h : affEq a b = true) : a = b := by
  cases a with | mk ac ag ar =>
  cases b with | mk bc bg br =>
  simp only [affEq, Bool.and_eq_true, Z.beq'_iff, Nat.beq_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hc, hr⟩, hlen⟩, hzip⟩ := h
  subst hc hr
  congr 1
  exact list_eq_of_zipWith (fun hx => (Z.beq'_iff _ _).mp hx) hlen hzip

/-- Exact equality check for `ZSt`. -/
def zstEq (S T : ZSt) : Bool :=
  (S.length == T.length) && (List.zipWith affEq S T).all id

theorem zstEq_eq_true {S T : ZSt} (h : zstEq S T = true) : S = T := by
  simp only [zstEq, Bool.and_eq_true, beq_iff_eq] at h
  exact list_eq_of_zipWith affEq_eq_true h.1 h.2

/-- Check a single segment of `N + 1` zonotope steps from `S` to `T`. -/
def zsegCheck {n : ℕ} (f : Fin n → MExpr n) (h : ℚ) (order prec fuel maxGens : ℕ)
    (lo hi : Fin n → ℚ) (N : ℕ) (S T : ZSt) : Bool :=
  match zrun (ZScheme.ofField f h order prec fuel maxGens lo hi) N S with
  | some R => zstEq R T
  | none => false

theorem reach_of_zsegCheck {n : ℕ} {f : Fin n → MExpr n} {h : ℚ}
    {order prec fuel maxGens N : ℕ} {lo hi : Fin n → ℚ} {S T : ZSt} (hh : 0 ≤ h)
    (hc : zsegCheck f h order prec fuel maxGens lo hi N S T = true) :
    Reach f (((N + 1 : ℕ) : ℝ) * h) lo hi (InZ prec S) (InZ prec T) := by
  unfold zsegCheck at hc
  cases hr : zrun (ZScheme.ofField f h order prec fuel maxGens lo hi) N S with
  | none => simp [hr] at hc
  | some R =>
      simp only [hr] at hc
      have hRT := zstEq_eq_true hc
      exact zrun_reach hh N (hr.trans (congrArg some hRT))

/-- Check that the bounding box of zonotope `S` lies in `[lo, hi]`. -/
def zInBounds {n : ℕ} (prec : ℕ) (lo hi : Fin n → ℚ) (S : ZSt) : Bool :=
  inBoundsZList (List.ofFn fun i => (enclose prec (lo i)).hi)
    (List.ofFn fun i => (enclose prec (hi i)).lo) (S.map Aff.toBallZ)

theorem within_of_zInBounds {n : ℕ} {prec : ℕ} {lo hi : Fin n → ℚ} {S : ZSt}
    (hSlen : S.length = n) (h : zInBounds prec lo hi S = true)
    {x : Fin n → ℝ} (hx : InZ prec S x) : Within lo hi x := by
  obtain ⟨ε, hε, hx_aff⟩ := hx
  apply within_of_inBoundsZList h
  intro i
  have hi : (i : ℕ) < S.length := hSlen.symm ▸ i.2
  have hget : (S.map Aff.toBallZ).getD i.val BallZ.zero = (S.getD i.val Aff.zero).toBallZ := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hget]
  exact Aff.mem_toBallZ hε (hx_aff i)

/-- Full single-run check: `N + 1` zonotope steps from `S` staying in `[lo, hi]` and ending in `[tlo, thi]`. -/
def zodeCheck {n : ℕ} (f : Fin n → MExpr n) (h : ℚ) (order prec fuel maxGens N : ℕ)
    (lo hi tlo thi : Fin n → ℚ) (S : ZSt) : Bool :=
  match zrun (ZScheme.ofField f h order prec fuel maxGens lo hi) N S with
  | some R => (R.length == n) && zInBounds prec tlo thi R
  | none => false

theorem zode_certified {n : ℕ} {f : Fin n → MExpr n} {h : ℚ}
    {order prec fuel maxGens N : ℕ} {lo hi tlo thi : Fin n → ℚ} {S : ZSt} (hh : 0 ≤ h)
    (hc : zodeCheck f h order prec fuel maxGens N lo hi tlo thi S = true)
    {x₀ : Fin n → ℝ} (hx : InZ prec S x₀) :
    ∃ y : ℝ → Fin n → ℝ, y 0 = x₀ ∧
      IsSolOn (field f) y 0 (((N + 1 : ℕ) : ℝ) * h) ∧
      (∀ t ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h), Within lo hi (y t)) ∧
      Within tlo thi (y (((N + 1 : ℕ) : ℝ) * h)) := by
  unfold zodeCheck at hc
  cases hr : zrun (ZScheme.ofField f h order prec fuel maxGens lo hi) N S with
  | none => simp [hr] at hc
  | some R =>
      simp only [hr, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨y, hy0, hy, hB, hE⟩ := zrun_reach hh N hr x₀ hx
      exact ⟨y, hy0, hy, hB, within_of_zInBounds hc.1 hc.2 hE⟩

/-- A single untrusted generator-reduction operation. Soundness holds for arbitrary arguments. -/
inductive ReduceOp where
  | drop (idx : ℕ)
  | merge (a b : ℕ) (α : Int)
  deriving DecidableEq, Repr

/-- Apply a sequence of reduction operations. -/
def applyOps (p : ℕ) : List ReduceOp → ZSt → ZSt
  | [], S => S
  | .drop idx :: rest, S => applyOps p rest (dropGen idx S)
  | .merge a b α :: rest, S => applyOps p rest (mergeGen p a b α S)

theorem inZ_applyOps {n p : ℕ} (ops : List ReduceOp) {S : ZSt} {x : Fin n → ℝ} (hS : InZ p S x) :
    InZ p (applyOps p ops S) x := by
  induction ops generalizing S with
  | nil => exact hS
  | cons op rest ih =>
      cases op with
      | drop idx => exact ih (inZ_dropGen idx hS)
      | merge a b α => exact ih (inZ_mergeGen a b α hS)

/-- Untrusted per-step hint: a priori widening `a` and generator-reduction operations `ops`. -/
abbrev StepHint := ℕ × List ReduceOp

/-- Untrusted heuristic choosing a single reduction op for `bestReduceStep`. -/
def chooseReduceOp (p m : ℕ) (S : ZSt) : ReduceOp :=
  let d := findMinDropCol m S
  match scanMergePair p m S with
  | some (a, b, α, cost) =>
      if Nat.ble (Nat.add cost 2) d.2 then .merge a b α else .drop d.1
  | none => .drop d.1

/-- Untrusted heuristic planning reduction ops down to `maxGens` generators. -/
def planReduceOps (p maxGens : ℕ) (S : ZSt) : List ReduceOp × ZSt :=
  let m := maxGenLen S
  let rec go (steps curM : ℕ) (cur : ZSt) (acc : List ReduceOp) : List ReduceOp × ZSt :=
    match steps with
    | 0 => (acc.reverse, cur)
    | k + 1 =>
        let op := chooseReduceOp p curM cur
        let cur' := applyOps p [op] cur
        go k (curM - 1) cur' (op :: acc)
  if m ≤ maxGens then ([], S) else go (m - maxGens) m S []

/-- Validated zonotope step given an explicit a priori widening `a` and reduction ops `ops`.
Skips both the `findAZ` doubling search and the `O(m²)` pair scan in the kernel. -/
def zstepHint {n : ℕ} (σ : ZScheme n) (hint : StepHint) (S : ZSt) : Option ZSt :=
  match zstepCore σ hint.1 S with
  | some Snext => some (applyOps σ.prec hint.2 Snext)
  | none => none

theorem zstepHint_sound {n : ℕ} {f : Fin n → MExpr n} {h : ℚ}
    {order prec fuel maxGens : ℕ} {lo hi : Fin n → ℚ} {hint : StepHint} {S S' : ZSt}
    (hh : 0 ≤ h)
    (hs : zstepHint (ZScheme.ofField f h order prec fuel maxGens lo hi) hint S = some S')
    {x₀ : Fin n → ℝ} (hx₀ : InZ prec S x₀) :
    ∃ z : ℝ → Fin n → ℝ, z 0 = x₀ ∧ IsSolOn (field f) z 0 h ∧
      (∀ t ∈ Icc (0 : ℝ) h, Within lo hi (z t)) ∧ InZ prec S' (z h) := by
  unfold zstepHint at hs
  cases hcore : zstepCore (ZScheme.ofField f h order prec fuel maxGens lo hi) hint.1 S with
  | none => simp [hcore] at hs
  | some Snext =>
      simp only [hcore, Option.some.injEq] at hs
      obtain ⟨z, hz0, hz, hB, hE⟩ := zstepCore_sound hh hcore hx₀
      exact ⟨z, hz0, hz, hB, hs ▸ inZ_applyOps hint.2 hE⟩

/-- Run a non-empty sequence of hinted zonotope steps (`rest.length + 1` steps). -/
def zrunHints {n : ℕ} (σ : ZScheme n) : StepHint → List StepHint → ZSt → Option ZSt
  | hint, [], S => zstepHint σ hint S
  | hint, next :: rest, S =>
      match zstepHint σ hint S with
      | some S₁ => zrunHints σ next rest S₁
      | none => none

theorem zrunHints_reach {n : ℕ} {f : Fin n → MExpr n} {h : ℚ}
    {order prec fuel maxGens : ℕ} {lo hi : Fin n → ℚ} (hh : 0 ≤ h)
    (hint : StepHint) (rest : List StepHint) {S S' : ZSt}
    (hr : zrunHints (ZScheme.ofField f h order prec fuel maxGens lo hi) hint rest S = some S') :
    Reach f (((rest.length + 1 : ℕ) : ℝ) * h) lo hi (InZ prec S) (InZ prec S') := by
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  induction rest generalizing hint S with
  | nil =>
      intro x₀ hx₀
      simpa [zrunHints] using zstepHint_sound hh hr hx₀
  | cons next tail ih =>
      simp only [zrunHints] at hr
      cases hst : zstepHint (ZScheme.ofField f h order prec fuel maxGens lo hi) hint S with
      | none => simp [hst] at hr
      | some S₁ =>
          simp only [hst] at hr
          have hstep : Reach f h lo hi (InZ prec S) (InZ prec S₁) :=
            fun x₀ hx₀ => zstepHint_sound hh hst hx₀
          have hT : (0 : ℝ) ≤ ((tail.length + 1 : ℕ) : ℝ) * h := by positivity
          have hc := Reach.trans hh' hT hstep (ih next hr)
          have e : (h : ℝ) + ((tail.length + 1 : ℕ) : ℝ) * h =
              (((next :: tail).length + 1 : ℕ) : ℝ) * h := by
            simp only [List.length_cons]
            push_cast; ring
          rwa [e] at hc

/-- Untrusted planner: runs up to `steps` steps, returning `(hints, reached, lastState)`. -/
def zplanTrace {n : ℕ} (σ : ZScheme n) : ℕ → ℕ → List StepHint → ZSt → List StepHint × ℕ × ZSt
  | 0, done, acc, S => (acc.reverse, done, S)
  | k + 1, done, acc, S =>
      let p := σ.prec
      let X0 : List BallZ := S.map Aff.toBallZ
      let hUB := σ.hBall.absUB
      let a0 := ceilShift (Nat.mul hUB (maxAbsZList p σ.fList X0)) p
      let a := findAZ p σ.fList hUB X0 σ.fuel a0
      match zstepCoreWithBox σ X0 a S with
      | none => (acc.reverse, done, S)
      | some Snext =>
          let (ops, Sred) := planReduceOps p σ.maxGens Snext
          zplanTrace σ k (done + 1) ((a, ops) :: acc) Sred

/-- Untrusted planner: runs `steps` steps and records `(a, ops)` hints plus the final state. -/
def zplanHints {n : ℕ} (σ : ZScheme n) (steps : ℕ) (S : ZSt) : Option (List StepHint × ZSt) :=
  let (hs, done, Sfinal) := zplanTrace σ steps 0 [] S
  if done == steps then some (hs, Sfinal) else none

/-- Runs up to `steps` unhinted zonotope steps, returning how many succeeded and the last state. -/
def zprogress {n : ℕ} (σ : ZScheme n) : ℕ → ℕ → ZSt → ℕ × ZSt
  | 0, done, S => (done, S)
  | k + 1, done, S =>
      match zstep σ S with
      | some S' => zprogress σ k (done + 1) S'
      | none => (done, S)

/-- Rigorous rational coordinate hull `[lo, hi]` for the first `n0` coordinates of `S`. -/
def zhull (prec n0 : ℕ) (S : ZSt) : List (ℚ × ℚ) :=
  (List.range n0).map fun i =>
    let b := (S.getD i Aff.zero).toBallZ
    (toRat prec (Z.sub b.c (Int.ofNat b.r)), toRat prec (Z.add b.c (Int.ofNat b.r)))

/-- Returns `true` when the enclosure of some coordinate of `S` lies strictly outside `[lo, hi]`. -/
def zOutside {n : ℕ} (prec : ℕ) (lo hi : Fin n → ℚ) (S : ZSt) : Bool :=
  (List.finRange n).any fun i =>
    let b := (S.getD i.val Aff.zero).toBallZ
    let l := toRat prec (Z.sub b.c (Int.ofNat b.r))
    let u := toRat prec (Z.add b.c (Int.ofNat b.r))
    decide (u < lo i) || decide (hi i < l)

/-- Runs up to `steps` steps in the scheme's tube, returning the first state whose enclosure lies
strictly outside `[tlo, thi]`. Used by `smooth_ode` for rigorous counterexample detection. -/
def zfindExit {n : ℕ} (σ : ZScheme n) (tlo thi : Fin n → ℚ) : ℕ → ℕ → ZSt → Option (ℕ × ZSt)
  | 0, _, _ => none
  | k + 1, done, S =>
      match zstep σ S with
      | none => none
      | some S' =>
          if zOutside σ.prec tlo thi S' then some (done + 1, S')
          else zfindExit σ tlo thi k (done + 1) S'

/-- Check a hinted run (`hint :: rest`) staying in `[lo, hi]` and ending in `[tlo, thi]`. -/
def zodeCheckHints {n : ℕ} (f : Fin n → MExpr n) (h : ℚ) (order prec : ℕ)
    (lo hi tlo thi : Fin n → ℚ) (hint : StepHint) (rest : List StepHint) (S : ZSt) : Bool :=
  match zrunHints (ZScheme.ofField f h order prec 0 0 lo hi) hint rest S with
  | some R => (R.length == n) && zInBounds prec tlo thi R
  | none => false

theorem zode_certified_hints {n : ℕ} {f : Fin n → MExpr n} {h : ℚ}
    {order prec : ℕ} {lo hi tlo thi : Fin n → ℚ}
    {hint : StepHint} {rest : List StepHint} {S : ZSt} (hh : 0 ≤ h)
    (hc : zodeCheckHints f h order prec lo hi tlo thi hint rest S = true)
    {x₀ : Fin n → ℝ} (hx : InZ prec S x₀) :
    ∃ y : ℝ → Fin n → ℝ, y 0 = x₀ ∧
      IsSolOn (field f) y 0 (((rest.length + 1 : ℕ) : ℝ) * h) ∧
      (∀ t ∈ Icc (0 : ℝ) (((rest.length + 1 : ℕ) : ℝ) * h), Within lo hi (y t)) ∧
      Within tlo thi (y (((rest.length + 1 : ℕ) : ℝ) * h)) := by
  unfold zodeCheckHints at hc
  cases hr : zrunHints (ZScheme.ofField f h order prec 0 0 lo hi) hint rest S with
  | none => simp [hr] at hc
  | some R =>
      simp only [hr, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨y, hy0, hy, hB, hE⟩ := zrunHints_reach hh hint rest hr x₀ hx
      exact ⟨y, hy0, hy, hB, within_of_zInBounds hc.1 hc.2 hE⟩

/-- Box-start specialization of `zode_certified_hints`, for `smooth_ode`. -/
theorem zode_box {n : ℕ} {f : Fin n → MExpr n} {h : ℚ}
    {order prec K : ℕ} {c r lo hi tlo thi : Fin n → ℚ}
    {hint : StepHint} {rest : List StepHint} (x₀ : Fin n → ℝ) (hh : 0 ≤ h)
    (hK : rest.length + 1 = K) (hx : ∀ i, |x₀ i - (c i : ℝ)| ≤ (r i : ℝ))
    (hc : zodeCheckHints f h order prec lo hi tlo thi hint rest (boxZ prec c r) = true) :
    ∃ y : ℝ → Fin n → ℝ, y 0 = x₀ ∧
      IsSolOn (field f) y 0 ((K : ℝ) * h) ∧
      (∀ t ∈ Icc (0 : ℝ) ((K : ℝ) * h), Within lo hi (y t)) ∧
      Within tlo thi (y ((K : ℝ) * h)) := by
  subst hK
  exact zode_certified_hints hh hc (mem_boxZ prec hx)

/-- Check a single hinted segment from `S` to `T`. -/
def zsegCheckHints {n : ℕ} (f : Fin n → MExpr n) (h : ℚ) (order prec : ℕ)
    (lo hi : Fin n → ℚ) (hint : StepHint) (rest : List StepHint) (S T : ZSt) : Bool :=
  match zrunHints (ZScheme.ofField f h order prec 0 0 lo hi) hint rest S with
  | some R => zstEq R T
  | none => false

theorem reach_of_zsegCheckHints {n : ℕ} {f : Fin n → MExpr n} {h : ℚ}
    {order prec : ℕ} {lo hi : Fin n → ℚ}
    {hint : StepHint} {rest : List StepHint} {S T : ZSt} (hh : 0 ≤ h)
    (hc : zsegCheckHints f h order prec lo hi hint rest S T = true) :
    Reach f (((rest.length + 1 : ℕ) : ℝ) * h) lo hi (InZ prec S) (InZ prec T) := by
  unfold zsegCheckHints at hc
  cases hr : zrunHints (ZScheme.ofField f h order prec 0 0 lo hi) hint rest S with
  | none => simp [hr] at hc
  | some R =>
      simp only [hr] at hc
      have hRT := zstEq_eq_true hc
      exact zrunHints_reach hh hint rest (hr.trans (congrArg some hRT))

end Smooth.Dynamics.Zonotope
