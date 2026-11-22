module

public import Smooth.Interval.Basic
public import Smooth.Interval.Elementary
public import Smooth.Core.Jet
public import Smooth.Core.JetElementary
public import Smooth.Primitives.Integral
public import Smooth.Primitives.Optimize
public import Smooth.Primitives.Root

@[expose] public section

/-!
# Reflective Kernel-Checked Certificates (`Smooth.Cert.Basic`)

Provides compact, kernel-friendly certificate structures (`deriving DecidableEq, Repr`),
one-pass computable `Bool` checkers designed to reduce fast under `decide +kernel`,
and full Mathlib `ℝ` soundness theorems for:

- Interval containment and rational real-bound / positivity checks (`PointBoundCert`)
- Universal and existential positivity on `[0, 1]` (`Forall01Cert`, `Exists01Cert`)
- Riemann and adaptive order-`n` Taylor quadrature on `[0, 1]` (`Integral01Cert`)
- Global supremum certification on `[0, 1]` via upper cover + witness (`Max01Cert`)
- Unique root brackets (`cutRoot`) and leftmost root prefixes (`firstRoot`) (`Root01Cert`)
- Arbitrary-order `iteratedDeriv n f x₀` bounds via `Carrier.extractDeriv` (`DerivBoundCert`)
-/

namespace Smooth.Cert

open Smooth
open FloatLib.Numerics.Interval
open FloatLib.Numerics.Kernel
open MeasureTheory

/-! ### Certificate Data Types -/

/-- Certificate for bounding a single real value within `[lo, hi]` on binary grid `p`. -/
structure PointBoundCert where
  p : Nat
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

/-- Certificate for universal positivity `∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x`. -/
structure Forall01Cert where
  p : Nat
  cells : List (Int × Int)
  deriving DecidableEq, Repr

/-- Certificate for existential positivity `∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x`. -/
structure Exists01Cert where
  p : Nat
  cell : Int × Int
  deriving DecidableEq, Repr

/-- Certificate for `∫ x in (0 : ℝ)..1, f x ∈ Set.Icc (lo : ℝ) (hi : ℝ)` via Riemann (`order = 0`)
    or order-`n` Taylor quadrature (`order = n`). -/
structure Integral01Cert where
  p : Nat
  order : Nat := 0
  cells : List (Int × Int)
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

/-- Certificate for bracketed root finding (`cutRoot`, empty `prefixCells`) or leftmost root
    (`firstRoot`, `prefixCells` covering `[0, bracket.1]`). -/
structure Root01Cert where
  p : Nat
  bracket : Int × Int
  prefixCells : List (Int × Int) := []
  deriving DecidableEq, Repr

/-- Certificate for `sSup (f '' Set.Icc (0 : ℝ) 1) ∈ Set.Icc (lo : ℝ) (hi : ℝ)` via an upper
    cover of `[0, 1]` and a grid witness point in `[0, 1]`. -/
structure Max01Cert where
  p : Nat
  cells : List (Int × Int)
  witness : Int
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

/-- Certificate for `iteratedDeriv n f (x0 : ℝ) ∈ Set.Icc (lo : ℝ) (hi : ℝ)`. -/
structure DerivBoundCert where
  p : Nat
  n : Nat
  x0 : Rat
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

/-! ### Basic Interval and Real-Bound Checkers -/

/-- Check that every element of `I` lies in `target` (vacuously true when `I` is empty). -/
def checkIntervalSubset (I target : SInterval) : Bool :=
  I.isEmpty || (target.lo.ble I.lo && I.hi.ble target.hi)

theorem mem_of_checkIntervalSubset {p : Nat} {x : ℝ} {I target : SInterval}
    (hsub : checkIntervalSubset I target = true) (hx : SInterval.mem p x I) :
    SInterval.mem p x target := by
  unfold checkIntervalSubset at hsub
  rcases Bool.or_eq_true_iff.1 hsub with hemp | hbounds
  · exact False.elim (SInterval.not_mem_of_isEmpty hemp hx)
  · rcases Bool.and_eq_true_iff.1 hbounds with ⟨hlo, hhi⟩
    have hlo' := (EBound.ble_iff p target.lo I.lo).1 hlo
    have hhi' := (EBound.ble_iff p I.hi target.hi).1 hhi
    exact ⟨hlo'.trans hx.1, hx.2.trans hhi'⟩

/-- Check that `valI` is a nonempty finite binary-grid interval contained in `[lo, hi]`. -/
def checkRealBound (p : Nat) (valI : SInterval) (lo hi : Rat) : Bool :=
  match valI with
  | ⟨.finite a, .finite b⟩ =>
      Int.ble' a b &&
        Int.ble' (Z.mul lo.num (BinaryGrid.scale p)) (Z.mul a (Int.ofNat lo.den)) &&
        Int.ble' (Z.mul b (Int.ofNat hi.den)) (Z.mul hi.num (BinaryGrid.scale p))
  | _ => false

/-- Check only the upper bound `valI ⊆ (-∞, hi]` for a nonempty finite grid interval. -/
def checkUpperRat (p : Nat) (valI : SInterval) (hi : Rat) : Bool :=
  match valI with
  | ⟨.finite a, .finite b⟩ =>
      Int.ble' a b &&
        Int.ble' (Z.mul b (Int.ofNat hi.den)) (Z.mul hi.num (BinaryGrid.scale p))
  | _ => false

/-- Check only the lower bound `valI ⊆ [lo, +∞)` for a nonempty finite grid interval. -/
def checkLowerRat (p : Nat) (valI : SInterval) (lo : Rat) : Bool :=
  match valI with
  | ⟨.finite a, .finite b⟩ =>
      Int.ble' a b &&
        Int.ble' (Z.mul lo.num (BinaryGrid.scale p)) (Z.mul a (Int.ofNat lo.den))
  | _ => false

theorem le_of_checkUpperRat {p : Nat} {x : ℝ} {valI : SInterval} {hi : Rat}
    (hchk : checkUpperRat p valI hi = true) (hx : SInterval.mem p x valI) :
    x ≤ (hi : ℝ) := by
  cases valI with
  | mk vlo vhi =>
    cases vlo with
    | negInf => simp [checkUpperRat] at hchk
    | posInf => simp [checkUpperRat] at hchk
    | finite a =>
      cases vhi with
      | negInf => simp [checkUpperRat] at hchk
      | posInf => simp [checkUpperRat] at hchk
      | finite b =>
        simp only [checkUpperRat, Bool.and_eq_true, Int.ble'_eq_true, Z.mul_eq,
          Int.ofNat_eq_natCast] at hchk
        rcases hchk with ⟨_, hhi⟩
        have hxhi : x ≤ BinaryGrid.value p b := by
          simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.2
        have hhi_den : (0 : ℝ) < (hi.den : ℝ) := by exact_mod_cast hi.den_pos
        have hsc_pos : (0 : ℝ) < (BinaryGrid.scale p : ℝ) := by exact_mod_cast BinaryGrid.scale_pos p
        have hhiR : BinaryGrid.value p b ≤ (hi : ℝ) := by
          rw [Rat.cast_def, BinaryGrid.value, div_le_div_iff₀ hsc_pos hhi_den]
          exact_mod_cast hhi
        exact hxhi.trans hhiR

theorem le_of_checkLowerRat {p : Nat} {x : ℝ} {valI : SInterval} {lo : Rat}
    (hchk : checkLowerRat p valI lo = true) (hx : SInterval.mem p x valI) :
    (lo : ℝ) ≤ x := by
  cases valI with
  | mk vlo vhi =>
    cases vlo with
    | negInf => simp [checkLowerRat] at hchk
    | posInf => simp [checkLowerRat] at hchk
    | finite a =>
      cases vhi with
      | negInf => simp [checkLowerRat] at hchk
      | posInf => simp [checkLowerRat] at hchk
      | finite b =>
        simp only [checkLowerRat, Bool.and_eq_true, Int.ble'_eq_true, Z.mul_eq,
          Int.ofNat_eq_natCast] at hchk
        rcases hchk with ⟨_, hlo⟩
        have hxlo : BinaryGrid.value p a ≤ x := by
          simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.1
        have hlo_den : (0 : ℝ) < (lo.den : ℝ) := by exact_mod_cast lo.den_pos
        have hsc_pos : (0 : ℝ) < (BinaryGrid.scale p : ℝ) := by exact_mod_cast BinaryGrid.scale_pos p
        have hloR : (lo : ℝ) ≤ BinaryGrid.value p a := by
          rw [Rat.cast_def, BinaryGrid.value, div_le_div_iff₀ hlo_den hsc_pos]
          exact_mod_cast hlo
        exact hloR.trans hxlo

theorem mem_Icc_of_checkRealBound {p : Nat} {x : ℝ} {valI : SInterval} {lo hi : Rat}
    (hchk : checkRealBound p valI lo hi = true) (hx : SInterval.mem p x valI) :
    x ∈ Set.Icc (lo : ℝ) (hi : ℝ) := by
  cases valI with
  | mk vlo vhi =>
    cases vlo with
    | negInf => simp [checkRealBound] at hchk
    | posInf => simp [checkRealBound] at hchk
    | finite a =>
      cases vhi with
      | negInf => simp [checkRealBound] at hchk
      | posInf => simp [checkRealBound] at hchk
      | finite b =>
        simp only [checkRealBound, Bool.and_eq_true, Int.ble'_eq_true, Z.mul_eq,
          Int.ofNat_eq_natCast] at hchk
        rcases hchk with ⟨⟨hab, hlo⟩, hhi⟩
        have hlo_chk : checkLowerRat p ⟨.finite a, .finite b⟩ lo = true := by
          simp only [checkLowerRat, Bool.and_eq_true, Int.ble'_eq_true, Z.mul_eq,
            Int.ofNat_eq_natCast]
          exact ⟨hab, hlo⟩
        have hhi_chk : checkUpperRat p ⟨.finite a, .finite b⟩ hi = true := by
          simp only [checkUpperRat, Bool.and_eq_true, Int.ble'_eq_true, Z.mul_eq,
            Int.ofNat_eq_natCast]
          exact ⟨hab, hhi⟩
        exact ⟨le_of_checkLowerRat hlo_chk hx, le_of_checkUpperRat hhi_chk hx⟩

private theorem toRat_mul_eq (p : Nat) (z : Int) :
    (BinaryGrid.toRat p z).num * BinaryGrid.scale p = z * ((BinaryGrid.toRat p z).den : Int) := by
  have hden : ((BinaryGrid.toRat p z).den : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (BinaryGrid.toRat p z).den_nz
  have hsc : (BinaryGrid.scale p : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (ne_of_gt (BinaryGrid.scale_pos p))
  have h1 : (((BinaryGrid.toRat p z).num : ℚ) / ((BinaryGrid.toRat p z).den : ℚ)) =
      (z : ℚ) / (BinaryGrid.scale p : ℚ) := by
    rw [Rat.num_div_den, BinaryGrid.toRat_def, Rat.divInt_eq_div]
  have hmul : ((BinaryGrid.toRat p z).num : ℚ) * (BinaryGrid.scale p : ℚ) =
      (z : ℚ) * ((BinaryGrid.toRat p z).den : ℚ) := by
    field_simp [hden, hsc] at h1
    linarith
  exact_mod_cast hmul

theorem checkUpperRat_self {p : Nat} {a b : Int} (hab : a ≤ b) :
    checkUpperRat p ⟨.finite a, .finite b⟩ (BinaryGrid.toRat p b) = true := by
  simp only [checkUpperRat, Bool.and_eq_true, Int.ble'_eq_true, Z.mul_eq, Int.ofNat_eq_natCast]
  exact ⟨hab, (toRat_mul_eq p b).symm.le⟩

theorem checkLowerRat_self {p : Nat} {a b : Int} (hab : a ≤ b) :
    checkLowerRat p ⟨.finite a, .finite b⟩ (BinaryGrid.toRat p a) = true := by
  simp only [checkLowerRat, Bool.and_eq_true, Int.ble'_eq_true, Z.mul_eq, Int.ofNat_eq_natCast]
  exact ⟨hab, (toRat_mul_eq p a).le⟩

theorem checkRealBound_self {p : Nat} {a b : Int} (hab : a ≤ b) :
    checkRealBound p ⟨.finite a, .finite b⟩ (BinaryGrid.toRat p a) (BinaryGrid.toRat p b) = true := by
  have hlo := checkLowerRat_self (p := p) hab
  have hhi := checkUpperRat_self (p := p) hab
  simp only [checkLowerRat, Bool.and_eq_true, Int.ble'_eq_true, Z.mul_eq,
    Int.ofNat_eq_natCast] at hlo
  simp only [checkUpperRat, Bool.and_eq_true, Int.ble'_eq_true, Z.mul_eq,
    Int.ofNat_eq_natCast] at hhi
  simp only [checkRealBound, Bool.and_eq_true, Int.ble'_eq_true, Z.mul_eq, Int.ofNat_eq_natCast]
  exact ⟨⟨hab, hlo.2⟩, hhi.2⟩

/-- Check a `PointBoundCert` against an enclosing `SInterval`. -/
def checkPointBoundCert (cert : PointBoundCert) (valI : SInterval) : Bool :=
  checkRealBound cert.p valI cert.lo cert.hi

theorem checkPointBoundCert_sound {cert : PointBoundCert} {valI : SInterval} {x : ℝ}
    (hchk : checkPointBoundCert cert valI = true) (hx : SInterval.mem cert.p x valI) :
    x ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) :=
  mem_Icc_of_checkRealBound hchk hx

/-- Check that `valI` is nonempty and strictly positive (`0 < lo`). -/
def checkRealPos (valI : SInterval) : Bool :=
  !valI.isEmpty && valI.isPos

theorem pos_of_checkRealPos {p : Nat} {x : ℝ} {valI : SInterval}
    (hpos : checkRealPos valI = true) (hx : SInterval.mem p x valI) :
    0 < x := by
  simp only [checkRealPos, Bool.and_eq_true] at hpos
  exact SInterval.pos_of_isPos hpos.2 hx

/-! ### Universal and Existential Quantification on `[0, 1]` -/

/-- Check a `Forall01Cert` against an interval evaluator `fI` in one pass. -/
def checkForall01Cert (cert : Forall01Cert) (fI : SInterval → SInterval) : Bool :=
  Smooth.Optimize.forall01Cert cert.p cert.cells fI

theorem checkForall01Cert_sound {cert : Forall01Cert} {fI : SInterval → SInterval} {f : ℝ → ℝ}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I → SInterval.mem cert.p (f x) (fI I))
    (hchk : checkForall01Cert cert fI = true) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x :=
  Smooth.Optimize.forall01Cert_sound hf hchk

/-- Check an `Exists01Cert` witness cell against `fI`. -/
def checkExists01Cert (cert : Exists01Cert) (fI : SInterval → SInterval) : Bool :=
  Smooth.Optimize.exists01Cert cert.p cert.cell fI

theorem checkExists01Cert_sound {cert : Exists01Cert} {fI : SInterval → SInterval} {f : ℝ → ℝ}
    (hf : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I → SInterval.mem cert.p (f x) (fI I))
    (hchk : checkExists01Cert cert fI = true) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x :=
  Smooth.Optimize.exists01Cert_sound hf hchk

/-! ### Integration Certificates on `[0, 1]` -/

private theorem le_hi_of_isValidPartition {b hi : Int} {rest : List (Int × Int)}
    (h : Smooth.Integral.isValidPartition b hi rest = true) : b ≤ hi := by
  induction rest generalizing b with
  | nil =>
      simp only [Smooth.Integral.isValidPartition, decide_eq_true_eq] at h
      omega
  | cons c rest' ih =>
      rcases c with ⟨u, v⟩
      simp only [Smooth.Integral.isValidPartition, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1 ▸ h.1.2.trans (ih h.2)

private theorem mem_isValidPartition_bounds {lo hi : Int} {cells : List (Int × Int)}
    (hpart : Smooth.Integral.isValidPartition lo hi cells = true) :
    ∀ c ∈ cells, lo ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ hi := by
  induction cells generalizing lo with
  | nil => intro c hc; simp at hc
  | cons c0 rest ih =>
      rcases c0 with ⟨a, b⟩
      simp only [Smooth.Integral.isValidPartition, Bool.and_eq_true, decide_eq_true_eq] at hpart
      rcases hpart with ⟨⟨rfl, hab⟩, hrest⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · exact ⟨le_rfl, hab, le_hi_of_isValidPartition hrest⟩
      · obtain ⟨h1, h2, h3⟩ := ih hrest c hm
        exact ⟨hab.trans h1, h2, h3⟩

/-- Check a Riemann quadrature certificate on `[0, 1]`. -/
def checkIntegral01RiemannCert (cert : Integral01Cert) (fI : SInterval → SInterval) : Bool :=
  Smooth.Integral.isValidPartition 0 (BinaryGrid.scale cert.p) cert.cells &&
    checkRealBound cert.p (Smooth.Integral.sumRiemannCells cert.p fI cert.cells) cert.lo cert.hi

theorem checkIntegral01RiemannCert_sound {cert : Integral01Cert} {f : ℝ → ℝ}
    {fI : SInterval → SInterval}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I → SInterval.mem cert.p (f x) (fI I))
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hchk : checkIntegral01RiemannCert cert fI = true) :
    (∫ x in (0 : ℝ)..1, f x) ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  simp only [checkIntegral01RiemannCert, Bool.and_eq_true] at hchk
  rcases hchk with ⟨hpart, hbound⟩
  have hb := mem_isValidPartition_bounds hpart
  have h01 : BinaryGrid.value cert.p 0 = 0 ∧ BinaryGrid.value cert.p (BinaryGrid.scale cert.p) = 1 :=
    ⟨BinaryGrid.value_zero cert.p, BinaryGrid.value_scale cert.p⟩
  have hmem := Smooth.Integral.mem_sumRiemannCells hpart hfI (fun c hc => by
    obtain ⟨hc0, hc12, hc1⟩ := hb c hc
    have hsub : Set.uIcc (BinaryGrid.value cert.p c.1) (BinaryGrid.value cert.p c.2) ⊆
        Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff cert.p _ _).2 hc12)]
      apply Set.Icc_subset_Icc
      · simpa [h01.1] using (BinaryGrid.value_le_value_iff cert.p 0 c.1).2 hc0
      · simpa [h01.2] using (BinaryGrid.value_le_value_iff cert.p c.2 (BinaryGrid.scale cert.p)).2 hc1
    exact (hcont.mono hsub).intervalIntegrable)
  rw [h01.1, h01.2] at hmem
  exact mem_Icc_of_checkRealBound hbound hmem

/-- Check an order-`n` Taylor quadrature certificate on `[0, 1]`, reusing
    `Smooth.Integral.sumTaylorCells`. -/
def checkIntegral01TaylorCert (cert : Integral01Cert)
    (fMid : SInterval → Carrier [cert.order])
    (fCell : SInterval → Carrier [cert.order + 1]) : Bool :=
  Smooth.Integral.isValidPartition 0 (BinaryGrid.scale cert.p) cert.cells &&
    checkRealBound cert.p
      (Smooth.Integral.sumTaylorCells cert.p cert.order
        (fun a b => fMid (Smooth.Integral.midInterval a b))
        (fun a b => fCell ⟨.finite a, .finite b⟩)
        cert.cells)
      cert.lo cert.hi

theorem checkIntegral01TaylorCert_sound {cert : Integral01Cert} {f : ℝ → ℝ}
    {fMid : SInterval → Carrier [cert.order]}
    {fCell : SInterval → Carrier [cert.order + 1]}
    (hfMid : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I →
      SoundAt cert.p [cert.order] (fMid I) (x, ()) (fun q => f q.1))
    (hfCell : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I →
      SoundAt cert.p [cert.order + 1] (fCell I) (x, ()) (fun q => f q.1))
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hchk : checkIntegral01TaylorCert cert fMid fCell = true) :
    (∫ x in (0 : ℝ)..1, f x) ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  simp only [checkIntegral01TaylorCert, Bool.and_eq_true] at hchk
  rcases hchk with ⟨hpart, hbound⟩
  have hb := mem_isValidPartition_bounds hpart
  have h01 : BinaryGrid.value cert.p 0 = 0 ∧ BinaryGrid.value cert.p (BinaryGrid.scale cert.p) = 1 :=
    ⟨BinaryGrid.value_zero cert.p, BinaryGrid.value_scale cert.p⟩
  have hmem := Smooth.Integral.mem_sumTaylorCells (n := cert.order)
    (fMid := fun a b => fMid (Smooth.Integral.midInterval a b))
    (fCell := fun a b => fCell ⟨.finite a, .finite b⟩) hpart
    (fun c _ => hfMid (Smooth.Integral.midInterval c.1 c.2)
      ((BinaryGrid.value cert.p c.1 + BinaryGrid.value cert.p c.2) / 2)
      (Smooth.Integral.mem_midInterval cert.p c.1 c.2))
    (fun c _ x hx => hfCell ⟨.finite c.1, .finite c.2⟩ x
      ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.1,
       by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.2⟩)
    (fun c hc => by
      obtain ⟨hc0, hc12, hc1⟩ := hb c hc
      have hsub : Set.uIcc (BinaryGrid.value cert.p c.1) (BinaryGrid.value cert.p c.2) ⊆
          Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le ((BinaryGrid.value_le_value_iff cert.p _ _).2 hc12)]
        apply Set.Icc_subset_Icc
        · simpa [h01.1] using (BinaryGrid.value_le_value_iff cert.p 0 c.1).2 hc0
        · simpa [h01.2] using (BinaryGrid.value_le_value_iff cert.p c.2 (BinaryGrid.scale cert.p)).2 hc1
      exact (hcont.mono hsub).intervalIntegrable)
  rw [h01.1, h01.2] at hmem
  exact mem_Icc_of_checkRealBound hbound hmem

/-! ### Global Supremum Certificate (`Max01Cert`) -/

/-- Check a `Max01Cert`: `cells` covers `[0, 1]` with every cell bounded above by `hi`, and
    `witness ∈ [0, 1]` has value bounded below by `lo`. -/
def checkMax01Cert (cert : Max01Cert) (fI : SInterval → SInterval) : Bool :=
  Smooth.Optimize.isValidCover01 cert.p cert.cells &&
    cert.cells.all (fun c => checkUpperRat cert.p (fI (Smooth.Optimize.cellInterval c.1 c.2)) cert.hi) &&
    Int.ble' 0 cert.witness &&
    Int.ble' cert.witness (BinaryGrid.scale cert.p) &&
    checkLowerRat cert.p (fI (SInterval.point cert.witness)) cert.lo

theorem checkMax01Cert_sound {cert : Max01Cert} {f : ℝ → ℝ} {fI : SInterval → SInterval}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I → SInterval.mem cert.p (f x) (fI I))
    (hchk : checkMax01Cert cert fI = true) :
    sSup (f '' Set.Icc (0 : ℝ) 1) ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  simp only [checkMax01Cert, Bool.and_eq_true, List.all_eq_true, Int.ble'_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hcov, hall⟩, hw0⟩, hw1⟩, hlow⟩
  have hupper : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ (cert.hi : ℝ) := by
    intro x hx
    obtain ⟨c, hc_mem, _, hcx⟩ := Smooth.Optimize.isValidCover01_sound hcov hx.1 hx.2
    have hmem := hfI (Smooth.Optimize.cellInterval c.1 c.2) x
      ((Smooth.Optimize.mem_cellInterval_iff cert.p x c.1 c.2).2 hcx)
    exact le_of_checkUpperRat (hall c hc_mem) hmem
  have hne : (f '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨f 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd : BddAbove (f '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨(cert.hi : ℝ), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hupper x hx
  have hsup_le : sSup (f '' Set.Icc (0 : ℝ) 1) ≤ (cert.hi : ℝ) := by
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    exact hupper x hx
  have hw_01 : BinaryGrid.value cert.p cert.witness ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by simpa [BinaryGrid.value_zero] using (BinaryGrid.value_le_value_iff cert.p 0 cert.witness).2 hw0,
     by simpa [BinaryGrid.value_scale] using
       (BinaryGrid.value_le_value_iff cert.p cert.witness (BinaryGrid.scale cert.p)).2 hw1⟩
  have hfw_mem : SInterval.mem cert.p (f (BinaryGrid.value cert.p cert.witness))
      (fI (SInterval.point cert.witness)) :=
    hfI _ _ ((SInterval.mem_point_iff cert.p (BinaryGrid.value cert.p cert.witness) cert.witness).2 rfl)
  have hlo_le : (cert.lo : ℝ) ≤ sSup (f '' Set.Icc (0 : ℝ) 1) :=
    (le_of_checkLowerRat hlow hfw_mem).trans
      (le_csSup hbdd ⟨_, hw_01, rfl⟩)
  exact ⟨hlo_le, hsup_le⟩

/-! ### Root Certificates (`cutRoot` and `firstRoot`) -/

theorem mem_of_isValidCoverFrom {p : Nat} {cur hi : Int} {cells : List (Int × Int)}
    (hlt : cur < hi) (hcov : Smooth.Optimize.isValidCoverFrom cur hi cells = true)
    {x : ℝ} (hx0 : BinaryGrid.value p cur ≤ x) (hx1 : x ≤ BinaryGrid.value p hi) :
    ∃ c ∈ cells, c.1 ≤ c.2 ∧
      x ∈ Set.Icc (BinaryGrid.value p c.1) (BinaryGrid.value p c.2) := by
  induction cells generalizing cur x with
  | nil =>
      simp only [Smooth.Optimize.isValidCoverFrom, decide_eq_true_eq] at hcov
      omega
  | cons cell rest ih =>
      rcases cell with ⟨a, b⟩
      unfold Smooth.Optimize.isValidCoverFrom at hcov
      by_cases h1 : (a ≤ cur && cur ≤ b) = true
      · simp only [h1, ↓reduceIte] at hcov
        rcases Bool.and_eq_true_iff.1 h1 with ⟨hac, hcb⟩
        have h1' : a ≤ cur := by simpa using hac
        have h2' : cur ≤ b := by simpa using hcb
        by_cases hxb : x ≤ BinaryGrid.value p b
        · refine ⟨(a, b), by simp, h1'.trans h2', ?_, hxb⟩
          exact ((BinaryGrid.value_le_value_iff p a cur).2 h1').trans hx0
        · have hxb' : BinaryGrid.value p b < x := lt_of_not_ge hxb
          have hbh : b < hi := by
            by_contra hnot
            have hle : hi ≤ b := by omega
            have hcontra : BinaryGrid.value p b < BinaryGrid.value p b :=
              hxb'.trans_le (hx1.trans ((BinaryGrid.value_le_value_iff p hi b).2 hle))
            exact lt_irrefl _ hcontra
          obtain ⟨c, hc_mem, hc_le, hcx⟩ := ih hbh hcov hxb'.le hx1
          exact ⟨c, by simp [hc_mem], hc_le, hcx⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcov
        by_cases h2 : (a ≤ b && b ≤ cur) = true
        · simp only [h2, ↓reduceIte] at hcov
          obtain ⟨c, hc_mem, hc_le, hcx⟩ := ih hlt hcov hx0 hx1
          exact ⟨c, by simp [hc_mem], hc_le, hcx⟩
        · simp [h2] at hcov

/-- Endpoint enclosures certify a weak sign change, so an endpoint may be an exact root. -/
def hasWeakSignChange (fa fb : SInterval) : Bool :=
  (Smooth.Root.isNonposInterval fa && Smooth.Root.isNonnegInterval fb) ||
    (Smooth.Root.isNonnegInterval fa && Smooth.Root.isNonposInterval fb)

theorem weakSign_of_hasWeakSignChange {p : Nat} {x y : ℝ} {fa fb : SInterval}
    (h : hasWeakSignChange fa fb = true)
    (hx : SInterval.mem p x fa) (hy : SInterval.mem p y fb) :
    (x ≤ 0 ∧ 0 ≤ y) ∨ (0 ≤ x ∧ y ≤ 0) := by
  rcases Bool.or_eq_true_iff.1 h with h1 | h2
  · rcases Bool.and_eq_true_iff.1 h1 with ⟨ha, hb⟩
    exact Or.inl ⟨Smooth.Root.nonpos_of_isNonposInterval ha hx,
      Smooth.Root.nonneg_of_isNonnegInterval hb hy⟩
  · rcases Bool.and_eq_true_iff.1 h2 with ⟨ha, hb⟩
    exact Or.inr ⟨Smooth.Root.nonneg_of_isNonnegInterval ha hx,
      Smooth.Root.nonpos_of_isNonposInterval hb hy⟩

/-- Check a unique-root certificate (`cutRoot`) on `cert.bracket = (a, b)`:
    endpoints have weakly opposite signs and `dfI` has constant strict sign on `[a, b]`. -/
def checkCutRootCert (cert : Root01Cert) (fI dfI : SInterval → SInterval) : Bool :=
  let a := cert.bracket.1
  let b := cert.bracket.2
  let fa := fI (SInterval.point a)
  let fb := fI (SInterval.point b)
  let df := dfI ⟨.finite a, .finite b⟩
  Int.ble' a b &&
    hasWeakSignChange fa fb &&
    (Smooth.Root.isStrictPos df || Smooth.Root.isStrictNeg df)

theorem checkCutRootCert_sound {cert : Root01Cert} {f : ℝ → ℝ}
    {fI dfI : SInterval → SInterval}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I → SInterval.mem cert.p (f x) (fI I))
    (hdfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I →
      SInterval.mem cert.p (deriv f x) (dfI I))
    (hcont : ContinuousOn f
      (Set.Icc (BinaryGrid.value cert.p cert.bracket.1) (BinaryGrid.value cert.p cert.bracket.2)))
    (hdiff : DifferentiableOn ℝ f
      (Set.Ioo (BinaryGrid.value cert.p cert.bracket.1) (BinaryGrid.value cert.p cert.bracket.2)))
    (hchk : checkCutRootCert cert fI dfI = true) :
    ∃! r, r ∈ Set.Icc (BinaryGrid.value cert.p cert.bracket.1)
      (BinaryGrid.value cert.p cert.bracket.2) ∧ f r = 0 := by
  rcases cert with ⟨p, ⟨a, b⟩, pfx⟩
  simp only [checkCutRootCert, Bool.and_eq_true, Int.ble'_eq_true] at hchk
  rcases hchk with ⟨⟨hab, hsignB⟩, hderivB⟩
  have hle : BinaryGrid.value p a ≤ BinaryGrid.value p b :=
    (BinaryGrid.value_le_value_iff p a b).2 hab
  have hfa := hfI (SInterval.point a) (BinaryGrid.value p a)
    ((SInterval.mem_point_iff p (BinaryGrid.value p a) a).2 rfl)
  have hfb := hfI (SInterval.point b) (BinaryGrid.value p b)
    ((SInterval.mem_point_iff p (BinaryGrid.value p b) b).2 rfl)
  have hsign : (f (BinaryGrid.value p a) ≤ 0 ∧ 0 ≤ f (BinaryGrid.value p b)) ∨
      (0 ≤ f (BinaryGrid.value p a) ∧ f (BinaryGrid.value p b) ≤ 0) :=
    weakSign_of_hasWeakSignChange hsignB hfa hfb
  have hderiv : (∀ x ∈ Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b), 0 < deriv f x) ∨
      (∀ x ∈ Set.Ioo (BinaryGrid.value p a) (BinaryGrid.value p b), deriv f x < 0) := by
    rcases Bool.or_eq_true_iff.1 hderivB with hpos | hneg
    · left
      intro x hx
      have hx_mem : SInterval.mem p x ⟨.finite a, .finite b⟩ :=
        ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.1.le,
         by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.2.le⟩
      exact Smooth.Root.pos_of_isStrictPos hpos (hdfI _ x hx_mem)
    · right
      intro x hx
      have hx_mem : SInterval.mem p x ⟨.finite a, .finite b⟩ :=
        ⟨by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.1.le,
         by simpa only [EBound.toEReal_finite, EReal.coe_le_coe_iff] using hx.2.le⟩
      exact Smooth.Root.neg_of_isStrictNeg hneg (hdfI _ x hx_mem)
  exact Smooth.Root.exists_unique_root_of_sign_change_and_deriv hle hcont hdiff hderiv hsign

/-- Check a leftmost-root certificate (`firstRoot`): `f(0) > 0`, `prefixCells` covers
    `[0, bracket.1]` with `0 < f`, and `f(bracket.2) ≤ 0`. -/
def checkFirstRootCert (cert : Root01Cert) (fI : SInterval → SInterval) : Bool :=
  let a := cert.bracket.1
  let b := cert.bracket.2
  Int.ble' 0 a && Int.ble' a b && Int.ble' b (BinaryGrid.scale cert.p) &&
    checkRealPos (fI (SInterval.point 0)) &&
    Smooth.Optimize.isValidCoverFrom 0 a cert.prefixCells &&
    cert.prefixCells.all (fun c => checkRealPos (fI (Smooth.Optimize.cellInterval c.1 c.2))) &&
    Smooth.Root.isNonposInterval (fI (SInterval.point b))

theorem checkFirstRootCert_sound {cert : Root01Cert} {f : ℝ → ℝ}
    {fI : SInterval → SInterval}
    (hfI : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I → SInterval.mem cert.p (f x) (fI I))
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hchk : checkFirstRootCert cert fI = true) :
    let rStar := sInf { x ∈ Set.Icc (0 : ℝ) 1 | f x ≤ 0 }
    rStar ∈ Set.Icc (0 : ℝ) 1 ∧
      rStar ∈ Set.Icc (BinaryGrid.value cert.p cert.bracket.1)
        (BinaryGrid.value cert.p cert.bracket.2) ∧
      f rStar = 0 ∧
      ∀ x ∈ Set.Ico (0 : ℝ) rStar, 0 < f x := by
  rcases cert with ⟨p, ⟨a, b⟩, pfx⟩
  simp only [checkFirstRootCert, Bool.and_eq_true, Int.ble'_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨ha0, hab⟩, hb1⟩, hf0_pos⟩, hcov⟩, hall⟩, hfb_np⟩
  have h01 : BinaryGrid.value p 0 = 0 ∧ BinaryGrid.value p (BinaryGrid.scale p) = 1 :=
    ⟨BinaryGrid.value_zero p, BinaryGrid.value_scale p⟩
  have hf0 : 0 < f 0 := by
    have hmem0 : SInterval.mem p (f 0) (fI (SInterval.point 0)) := by
      rw [← h01.1]
      exact hfI _ _ ((SInterval.mem_point_iff p (BinaryGrid.value p 0) 0).2 rfl)
    exact pos_of_checkRealPos hf0_pos hmem0
  have hprefix : ∀ x ∈ Set.Icc (0 : ℝ) (BinaryGrid.value p a), 0 < f x := by
    intro x hx
    by_cases ha_eq : a = 0
    · subst ha_eq
      rw [h01.1] at hx
      have hx0 : x = 0 := le_antisymm hx.2 hx.1
      simpa [hx0] using hf0
    · have ha_lt : (0 : Int) < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
      have hx0' : BinaryGrid.value p 0 ≤ x := by simpa [h01.1] using hx.1
      obtain ⟨c, hc_mem, _, hcx⟩ := mem_of_isValidCoverFrom ha_lt hcov hx0' hx.2
      have hmem := hfI (Smooth.Optimize.cellInterval c.1 c.2) x
        ((Smooth.Optimize.mem_cellInterval_iff p x c.1 c.2).2 hcx)
      exact pos_of_checkRealPos (hall c hc_mem) hmem
  have hfb : f (BinaryGrid.value p b) ≤ 0 := by
    have hmem := hfI (SInterval.point b) (BinaryGrid.value p b)
      ((SInterval.mem_point_iff p (BinaryGrid.value p b) b).2 rfl)
    exact Smooth.Root.nonpos_of_isNonposInterval hfb_np hmem
  have hb_01 : BinaryGrid.value p b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by simpa [h01.1] using (BinaryGrid.value_le_value_iff p 0 b).2 (ha0.trans hab),
     by simpa [h01.2] using (BinaryGrid.value_le_value_iff p b (BinaryGrid.scale p)).2 hb1⟩
  set S : Set ℝ := { x ∈ Set.Icc (0 : ℝ) 1 | f x ≤ 0 }
  set rStar : ℝ := sInf S
  have hS_ne : S.Nonempty := ⟨BinaryGrid.value p b, hb_01, hfb⟩
  have hS_closed : IsClosed S := by
    have hEq : S = Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Iic 0 := by ext x; simp [S]
    rw [hEq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddBelow S := ⟨0, fun _ hx => hx.1.1⟩
  have hr_mem_S : rStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hr_icc : rStar ∈ Set.Icc (0 : ℝ) 1 := hr_mem_S.1
  have hr_le : f rStar ≤ 0 := hr_mem_S.2
  have hr_lt : ∀ x ∈ Set.Ico (0 : ℝ) rStar, 0 < f x := by
    intro x hx
    by_contra hnot
    have hfx : f x ≤ 0 := not_lt.mp hnot
    have hx_mem : x ∈ S := ⟨⟨hx.1, hx.2.le.trans hr_icc.2⟩, hfx⟩
    have hle : rStar ≤ x := csInf_le hS_bdd hx_mem
    linarith [hx.2]
  have hr_pos : 0 < rStar := by
    by_contra hnot
    have hr0 : rStar = 0 := le_antisymm (not_lt.mp hnot) hr_icc.1
    rw [hr0] at hr_le
    linarith
  have hr_ge : 0 ≤ f rStar := by
    have hsub : nhdsWithin rStar (Set.Iio rStar) ≤ nhdsWithin rStar (Set.Icc (0 : ℝ) 1) := by
      rw [nhdsWithin_le_iff]
      exact Filter.mem_of_superset (Ioo_mem_nhdsLT hr_pos)
        (fun x hx => ⟨hx.1.le, hx.2.le.trans hr_icc.2⟩)
    have htend : Filter.Tendsto f (nhdsWithin rStar (Set.Iio rStar)) (nhds (f rStar)) :=
      (hcont rStar hr_icc).tendsto.mono_left hsub
    have hev : ∀ᶠ x in nhdsWithin rStar (Set.Iio rStar), 0 ≤ f x := by
      filter_upwards [Ioo_mem_nhdsLT hr_pos] with x hx
      exact (hr_lt x ⟨hx.1.le, hx.2⟩).le
    exact ge_of_tendsto htend hev
  have hr_bracket : rStar ∈ Set.Icc (BinaryGrid.value p a) (BinaryGrid.value p b) := by
    refine ⟨?_, csInf_le hS_bdd ⟨hb_01, hfb⟩⟩
    by_contra hnot
    have hlt : rStar < BinaryGrid.value p a := not_le.mp hnot
    have := hprefix rStar ⟨hr_icc.1, hlt.le⟩
    linarith
  exact ⟨hr_icc, hr_bracket, le_antisymm hr_le hr_ge, hr_lt⟩

/-! ### Arbitrary-Order Derivative Certificate (`DerivBoundCert`) -/

/-- Check an `n`-th derivative bound certificate using `Carrier.extractDeriv`. -/
def checkNthDerivBoundCert (cert : DerivBoundCert)
    (fJet : SInterval → Carrier [cert.n]) : Bool :=
  let j := fJet (SInterval.ofRat cert.p cert.x0)
  j.smooth &&
    checkRealBound cert.p (Carrier.extractDeriv cert.p cert.n j) cert.lo cert.hi

theorem checkNthDerivBoundCert_sound {cert : DerivBoundCert} {f : ℝ → ℝ}
    {fJet : SInterval → Carrier [cert.n]}
    (hfJet : ∀ (I : SInterval) (x : ℝ), SInterval.mem cert.p x I →
      SoundAt cert.p [cert.n] (fJet I) (x, ()) (fun q => f q.1))
    (hchk : checkNthDerivBoundCert cert fJet = true) :
    iteratedDeriv cert.n f (cert.x0 : ℝ) ∈ Set.Icc (cert.lo : ℝ) (cert.hi : ℝ) := by
  simp only [checkNthDerivBoundCert, Bool.and_eq_true] at hchk
  have hj := hfJet (SInterval.ofRat cert.p cert.x0) (cert.x0 : ℝ) (SInterval.mem_ofRat cert.p cert.x0)
  have hex : SInterval.mem cert.p (iteratedDeriv cert.n f (cert.x0 : ℝ))
      (Carrier.extractDeriv cert.p cert.n (fJet (SInterval.ofRat cert.p cert.x0))) :=
    Carrier.soundAt_extractDeriv hj
  exact mem_Icc_of_checkRealBound hchk.2 hex

/-! ### Kernel-Verified Concrete Examples (`decide +kernel`) -/

/-- 1D specialization of `Carrier.soundAt_varBox` with canonical `Prod.fst` projection. -/
theorem soundAt_varBox_1d {p d : Nat} {I : SInterval} {x : ℝ} (hx : SInterval.mem p x I) :
    SoundAt p [d] (Carrier.varBox p d I) (x, ()) (fun q => q.1) := by
  refine soundAt_congr (Filter.EventuallyEq.of_eq ?_) (Carrier.soundAt_varBox d hx)
  funext ⟨t, u⟩; cases u; rfl

private def sqrt2Cert : PointBoundCert := ⟨16, 1414 / 1000, 1415 / 1000⟩

theorem sqrt_two_mem_Icc_cert :
    Real.sqrt 2 ∈ Set.Icc (1414 / 1000 : ℝ) (1415 / 1000) := by
  simpa [sqrt2Cert] using checkPointBoundCert_sound (cert := sqrt2Cert)
    (valI := SInterval.sqrt 16 (SInterval.ofInt 16 2))
    (by decide +kernel) (SInterval.mem_sqrt (SInterval.mem_ofInt 16 2))

private def expSubIdCert : Forall01Cert := ⟨8, [(0, 128), (128, 256)]⟩

theorem exp_sub_id_pos_on_Icc01_cert :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.exp x - x := by
  refine checkForall01Cert_sound (cert := expSubIdCert)
    (fI := fun I => SInterval.sub (SInterval.exp 8 12 I) I) ?_ ?_
  · intro I x hx
    exact SInterval.mem_sub (SInterval.mem_exp hx) hx
  · decide +kernel

theorem iteratedDeriv_3_sin_exp_at_zero_cert :
    iteratedDeriv 3 (fun x => Real.sin (Real.exp x)) 0 ∈
      Set.Icc (-253 / 100 : ℝ) (-252 / 100) := by
  have hchk : checkNthDerivBoundCert ⟨16, 3, 0, -253 / 100, -252 / 100⟩
      (fun I => Carrier.sin 16 14 [3] (Carrier.exp 16 14 [3] (Carrier.varBox 16 3 I))) = true := by
    decide +kernel
  have hres := checkNthDerivBoundCert_sound
    (cert := ⟨16, 3, 0, -253 / 100, -252 / 100⟩)
    (f := fun x => Real.sin (Real.exp x))
    (fJet := fun I => Carrier.sin 16 14 [3] (Carrier.exp 16 14 [3] (Carrier.varBox 16 3 I)))
    (fun I x hx => Carrier.soundAt_sin (Carrier.soundAt_exp (soundAt_varBox_1d hx)))
    hchk
  norm_num at hres ⊢
  exact hres

theorem integral01_exp_neg_sq_cert :
    (∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2)) ∈ Set.Icc (74 / 100 : ℝ) (75 / 100) := by
  have hchk : checkIntegral01TaylorCert ⟨12, 4, [(0, 2048), (2048, 4096)], 74 / 100, 75 / 100⟩
      (fun I => Carrier.exp 12 12 [4] (Carrier.neg [4] (Carrier.pow 12 [4] (Carrier.varBox 12 4 I) 2)))
      (fun I => Carrier.exp 12 12 [5] (Carrier.neg [5] (Carrier.pow 12 [5] (Carrier.varBox 12 5 I) 2))) = true := by
    decide +kernel
  have hres := checkIntegral01TaylorCert_sound
    (cert := ⟨12, 4, [(0, 2048), (2048, 4096)], 74 / 100, 75 / 100⟩)
    (f := fun x => Real.exp (-x ^ 2))
    (fMid := fun I => Carrier.exp 12 12 [4] (Carrier.neg [4] (Carrier.pow 12 [4] (Carrier.varBox 12 4 I) 2)))
    (fCell := fun I => Carrier.exp 12 12 [5] (Carrier.neg [5] (Carrier.pow 12 [5] (Carrier.varBox 12 5 I) 2)))
    (fun I x hx => Carrier.soundAt_exp (Carrier.soundAt_neg (Carrier.soundAt_pow (soundAt_varBox_1d hx) 2)))
    (fun I x hx => Carrier.soundAt_exp (Carrier.soundAt_neg (Carrier.soundAt_pow (soundAt_varBox_1d hx) 2)))
    (by fun_prop)
    hchk
  norm_num at hres ⊢
  exact hres

end Smooth.Cert
