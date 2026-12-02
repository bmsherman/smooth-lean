module

public import Smooth.Dynamics.TaylorAD

@[expose] public section

/-!
# Zonotope States and Zero-Inversion Generator Reduction (`Smooth.Dynamics.ZonotopeReduce`)

Zonotope states (`ZState`, `InZ`), sound dropping and parallel-merging of generators without
matrix inversion, and heuristic generator reduction planning.
-/

namespace Smooth.Dynamics.Zonotope

open Set Smooth.Multi Smooth.Dynamics.Flow
open scoped Nat
open FloatLib.Numerics.Kernel
open FloatLib.Numerics.Interval.BinaryGrid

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


end Smooth.Dynamics.Zonotope
