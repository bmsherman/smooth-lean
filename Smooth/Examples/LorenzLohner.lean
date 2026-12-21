module

public import Smooth.Dynamics.Lohner
meta import Smooth.Tactic.AxiomCheck

@[expose] public section

/-!
# Lorenz with a Moving Frame (`Smooth.Examples.LorenzLohner`)

The classical Lorenz system, `σ = 10`, `ρ = 28`, `β = 8/3`, from `(1, 1, 1)`. The kernel checks 256
order-6 Lohner steps in sixteen checkpointed segments. The result is an endpoint enclosure at
`t = 1` with width below `0.0008` per coordinate. A plain box run with the same step size and order
has radius up to `0.08`.

This module is not imported by `Smooth`. Check it with `lake build Smooth.Examples.LorenzLohner`.
-/

namespace Smooth.Examples.LorenzLohner

open Set Smooth.Multi Smooth.Dynamics.Flow Smooth.Dynamics.Lohner

/-- The Lorenz vector field. -/
def lorenz : Fin 3 → MExpr 3 := ![
  .mul (.const 10) (.sub (.var 1) (.var 0)),
  .sub (.mul (.var 0) (.sub (.const 28) (.var 2))) (.var 1),
  .sub (.mul (.var 0) (.var 1)) (.mul (.const (8 / 3)) (.var 2))]

theorem field_lorenz (x : Fin 3 → ℝ) :
    field lorenz x =
      ![10 * (x 1 - x 0), x 0 * (28 - x 2) - x 1, x 0 * x 1 - 8 / 3 * x 2] := by
  ext i
  fin_cases i <;> simp [field, lorenz, MExpr.denote]

/-- Lower bounds containing the whole trajectory. -/
def tubeLo : Fin 3 → ℚ := ![-25, -35, -1]

/-- Upper bounds containing the whole trajectory. -/
def tubeHi : Fin 3 → ℚ := ![25, 35, 55]

/-- The start state. -/
def start : LSt := pointL ![1, 1, 1]

/-- A checkpoint with entries in units of `2⁻⁴⁰`. -/
def ck (m : List ℤ) (A : List (List ℤ)) (u : List ℤ) : LSt :=
  let sc : ℤ → ℚ := fun x => (x : ℚ) / 2 ^ 40
  ⟨m.map sc, A.map (·.map sc), u.map sc⟩

/-- Checkpoint at `t = 1/16`. -/
def cp1 : LSt := ck
  [1587129370457, 3109384654089, 1073165435727]
  [[434895469935, -33020284727, 1688568020012],
    [1289669264536, -135703879298, -568498195174],
    [102033163864, 1855999434690, -11525010869]]
  [18219, 10219, 3489]

/-- Checkpoint at `t = 2/16`. -/
def cp2 : LSt := ck
  [3097822014961, 6582571149204, 1488708864993]
  [[537545411533, -73861710612, 1680126861597],
    [1186806376730, -290083659183, -748461832978],
    [247714369455, 1550080283896, -60009474473]]
  [120281, 60232, 14491]

/-- Checkpoint at `t = 3/16`. -/
def cp3 : LSt := ck
  [6264540099753, 13236868353618, 3650201797539]
  [[541027913683, -134577324936, 1655365169561],
    [1097393772878, -521070004854, -751782585410],
    [518992441476, 1242077950240, -136027484495]]
  [903855, 472565, 111912]

/-- Checkpoint at `t = 4/16`. -/
def cp4 : LSt := ck
  [12141735684109, 23942324418927, 12113070590566]
  [[457417814246, -245658833028, 1694190330695],
    [705176356742, -870793204545, -737931140567],
    [903814744762, 803739383673, -281674144208]]
  [8281780, 4664087, 927466]

/-- Checkpoint at `t = 5/16`. -/
def cp5 : LSt := ck
  [19681143536255, 29357677428295, 34194726868400]
  [[373786586621, -459441065981, 1001912191301],
    [-353838254917, -1115812248568, -376730791653],
    [1683743606522, -132492946182, -301591704347]]
  [50767211, 45169235, 19247470]

/-- Checkpoint at `t = 6/16`. -/
def cp6 : LSt := ck
  [20139920367124, 10483984521817, 52437459606817]
  [[-375769387912, -541459904476, 1691737128298],
    [-1577142812724, -17718703712, -501183547613],
    [198678204485, -1164742673673, -778822242549]]
  [160640141, 130394645, 28332456]

/-- Checkpoint at `t = 7/16`. -/
def cp7 : LSt := ck
  [10436092621878, -7029510925069, 45077600975329]
  [[-676473204354, -58499591982, 1042614914774],
    [-494955884458, 996878151689, -384136463356],
    [-725718874836, -625362404868, -709876051453]]
  [239069924, 162472564, 42972454]

/-- Checkpoint at `t = 8/16`. -/
def cp8 : LSt := ck
  [1317514810564, -9749587371753, 35684364306664]
  [[410894776387, -855714577688, 1289322390852],
    [984070376943, 32765411662, -1077010225750],
    [-385595344376, -828239198691, -1374700268236]]
  [169798042, 145263654, 22873734]

/-- Checkpoint at `t = 9/16`. -/
def cp9 : LSt := ck
  [-3663692120786, -9082831641198, 30949315134679]
  [[635485124455, -892139334125, 676199276590],
    [814722214107, 81103048209, -1293481551787],
    [-664390692646, -753870917089, -939377356193]]
  [178970138, 86623343, 23192279]

/-- Checkpoint at `t = 10/16`. -/
def cp10 : LSt := ck
  [-6099371913273, -8885574333039, 28552647029678]
  [[659471458931, -949622306689, 470753555189],
    [564893189107, -182852937138, -1174408238971],
    [-1052865006863, -692910470067, -335244004964]]
  [187566268, 57840828, 23508352]

/-- Checkpoint at `t = 11/16`. -/
def cp11 : LSt := ck
  [-7513767602399, -9443780659595, 27453494697438]
  [[520300556372, -1180303198079, 877920296945],
    [170047961411, -820737565541, -1381190930261],
    [-1310517568984, -575098860450, 169332882055]]
  [202156001, 41075385, 11895015]

/-- Checkpoint at `t = 12/16`. -/
def cp12 : LSt := ck
  [-8649681585978, -10398448689400, 27454657709083]
  [[225898849536, -1010774863884, 1108715808337],
    [-356213681986, -1093244733671, -970104235870],
    [-1263960454194, 127453238324, 471551167093]]
  [216311913, 48589042, 6088136]

/-- Checkpoint at `t = 13/16`. -/
def cp13 : LSt := ck
  [-9691412999619, -11228208788841, 28472372230180]
  [[-180276559458, -1010334053888, 1019465943411],
    [-861195239753, -847446329769, -608122089080],
    [-776109680039, 1175035327784, 437987109661]]
  [223794307, 50356445, 3249279]

/-- Checkpoint at `t = 14/16`. -/
def cp14 : LSt := ck
  [-10479058046663, -11378046611986, 30137906822914]
  [[-560124942510, -494998451271, 1716811039624],
    [-1032088231186, 435766060635, -863083940502],
    [99843043653, 1727592002017, 709612855962]]
  [246948685, 50889431, 1018497]

/-- Checkpoint at `t = 15/16`. -/
def cp15 : LSt := ck
  [-10727062398274, -10582886384842, 31675006327634]
  [[-698894234520, 202202348562, 1447011930074],
    [-633789152714, 1294789997751, -693547319874],
    [953128383797, 1009246946777, 599862029817]]
  [254963973, 51545906, 749719]

/-- Checkpoint at `t = 16/16`. -/
def cp16 : LSt := ck
  [-10311846592553, -9188655869049, 32284217638465]
  [[-477524958388, 659295807223, 1253113631265],
    [128443576456, 1448890275205, -607673160298],
    [1266597716184, 101634127730, 534064399458]]
  [267833211, 52121093, 624160]

theorem segment {S T : LSt}
    (h : lsegCheck lorenz (1 / 256) 6 40 24 tubeLo tubeHi 15 S T = true) :
    Reach lorenz (1 / 16) tubeLo tubeHi (InL S) (InL T) := by
  have hr := reach_of_lsegCheck (by norm_num) h
  have ht : (((15 + 1 : ℕ) : ℝ) * ((1 / 256 : ℚ) : ℝ)) = 1 / 16 := by norm_num
  rwa [ht] at hr

theorem seg1 : Reach lorenz (1 / 16) tubeLo tubeHi (InL start) (InL cp1) :=
  segment (by decide +kernel)

theorem seg2 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp1) (InL cp2) :=
  segment (by decide +kernel)

theorem seg3 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp2) (InL cp3) :=
  segment (by decide +kernel)

theorem seg4 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp3) (InL cp4) :=
  segment (by decide +kernel)

theorem seg5 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp4) (InL cp5) :=
  segment (by decide +kernel)

theorem seg6 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp5) (InL cp6) :=
  segment (by decide +kernel)

theorem seg7 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp6) (InL cp7) :=
  segment (by decide +kernel)

theorem seg8 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp7) (InL cp8) :=
  segment (by decide +kernel)

theorem seg9 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp8) (InL cp9) :=
  segment (by decide +kernel)

theorem seg10 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp9) (InL cp10) :=
  segment (by decide +kernel)

theorem seg11 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp10) (InL cp11) :=
  segment (by decide +kernel)

theorem seg12 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp11) (InL cp12) :=
  segment (by decide +kernel)

theorem seg13 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp12) (InL cp13) :=
  segment (by decide +kernel)

theorem seg14 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp13) (InL cp14) :=
  segment (by decide +kernel)

theorem seg15 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp14) (InL cp15) :=
  segment (by decide +kernel)

theorem seg16 : Reach lorenz (1 / 16) tubeLo tubeHi (InL cp15) (InL cp16) :=
  segment (by decide +kernel)

theorem reach_one : Reach lorenz 1 tubeLo tubeHi (InL start) (InL cp16) := by
  have p : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have h2 := Reach.trans p p seg1 seg2
  have h3 := Reach.trans (by norm_num) p h2 seg3
  have h4 := Reach.trans (by norm_num) p h3 seg4
  have h5 := Reach.trans (by norm_num) p h4 seg5
  have h6 := Reach.trans (by norm_num) p h5 seg6
  have h7 := Reach.trans (by norm_num) p h6 seg7
  have h8 := Reach.trans (by norm_num) p h7 seg8
  have h9 := Reach.trans (by norm_num) p h8 seg9
  have h10 := Reach.trans (by norm_num) p h9 seg10
  have h11 := Reach.trans (by norm_num) p h10 seg11
  have h12 := Reach.trans (by norm_num) p h11 seg12
  have h13 := Reach.trans (by norm_num) p h12 seg13
  have h14 := Reach.trans (by norm_num) p h13 seg14
  have h15 := Reach.trans (by norm_num) p h14 seg15
  have h16 := Reach.trans (by norm_num) p h15 seg16
  have ht : (1 / 16 + 1 / 16 + 1 / 16 + 1 / 16 +
      1 / 16 + 1 / 16 + 1 / 16 + 1 / 16 +
      1 / 16 + 1 / 16 + 1 / 16 + 1 / 16 +
      1 / 16 + 1 / 16 + 1 / 16 + 1 / 16 : ℝ) = 1 := by
    norm_num
  rwa [ht] at h16

/-- The endpoint box, in units of `10⁻⁴`. -/
theorem cp16_bounds :
    lInBounds ![-93788 / 10000, -83572 / 10000, 293620 / 10000]
      ![-93784 / 10000, -83569 / 10000, 293627 / 10000] cp16 = true := by
  decide +kernel

theorem start_mem : InL (n := 3) start (![1, 1, 1] : Fin 3 → ℝ) := by
  have h := mem_pointL (n := 3) ![1, 1, 1]
  have e : (fun i => (((![1, 1, 1] : Fin 3 → ℚ) i : ℚ) : ℝ)) = ![1, 1, 1] := by
    ext i
    fin_cases i <;> simp
  rw [e] at h
  exact h

/-- The Lorenz solution from `(1, 1, 1)` exists on `[0, 1]`, stays in a box, and has a certified
endpoint. -/
theorem lorenz_exists :
    ∃ y : ℝ → Fin 3 → ℝ, y 0 = ![1, 1, 1] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y
        ![10 * (y t 1 - y t 0), y t 0 * (28 - y t 2) - y t 1, y t 0 * y t 1 - 8 / 3 * y t 2]
        (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |y t 0| ≤ 25 ∧ |y t 1| ≤ 35 ∧ -1 ≤ y t 2 ∧ y t 2 ≤ 55) ∧
      (-93788 / 10000 ≤ y 1 0 ∧ y 1 0 ≤ -93784 / 10000) ∧
      (-83572 / 10000 ≤ y 1 1 ∧ y 1 1 ≤ -83569 / 10000) ∧
      (293620 / 10000 ≤ y 1 2 ∧ y 1 2 ≤ 293627 / 10000) := by
  obtain ⟨y, hy0, hy, hB, hE⟩ := reach_one _ start_mem
  have hW := within_of_lInBounds cp16_bounds hE
  refine ⟨y, hy0, fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_⟩
  · simpa only [field_lorenz] using hy t ht
  · have h0 := hB t ht 0
    have h1 := hB t ht 1
    have h2 := hB t ht 2
    norm_num [tubeLo, tubeHi] at h0 h1 h2
    exact ⟨abs_le.mpr h0, abs_le.mpr h1, h2.1, h2.2⟩
  · have := hW 0
    norm_num at this ⊢
    exact this
  · have := hW 1
    norm_num at this ⊢
    exact this
  · have := hW 2
    norm_num at this ⊢
    exact this

end Smooth.Examples.LorenzLohner

#assert_standard_axioms Smooth.Examples.LorenzLohner.lorenz_exists
