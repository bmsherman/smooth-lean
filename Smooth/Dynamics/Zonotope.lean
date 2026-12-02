module

public import Smooth.Dynamics.Dyadic
public import Smooth.Dynamics.TaylorAD
public import Smooth.Dynamics.ZonotopeReduce

@[expose] public section

/-!
# Fixed-Point Dyadic AD-Taylor Zonotope ODE Integrator (`Smooth.Dynamics.Zonotope`)

Compiled dyadic ODE scheme, single validated zonotope step, multi-step runs, checkpoint chains,
and target-bound verification. Re-exports `Dyadic`, `TaylorAD`, and `ZonotopeReduce`.
-/

namespace Smooth.Dynamics.Zonotope

open Set Smooth.Multi Smooth.Dynamics.Flow
open scoped Nat
open FloatLib.Numerics.Kernel
open FloatLib.Numerics.Interval.BinaryGrid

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
def zrun {n : ℕ} (σ : ZScheme n) : ℕ → ZSt → Option ZSt :=
  runSteps (zstep σ)

theorem zrun_reach {n : ℕ} {f : Fin n → MExpr n} {h : ℚ}
    {order prec fuel maxGens : ℕ} {lo hi : Fin n → ℚ} (hh : 0 ≤ h) (N : ℕ) {S S' : ZSt}
    (hr : zrun (ZScheme.ofField f h order prec fuel maxGens lo hi) N S = some S') :
    Reach f (((N + 1 : ℕ) : ℝ) * h) lo hi (InZ prec S) (InZ prec S') :=
  runSteps_reach hh (fun hst _ hx₀ => zstep_sound hh hst hx₀) N hr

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
