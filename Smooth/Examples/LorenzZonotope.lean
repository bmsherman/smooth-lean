module

public import Smooth.Dynamics.Zonotope
meta import Smooth.Tactic.AxiomCheck

@[expose] public section

/-!
# Lorenz with Dyadic Zonotopes (`Smooth.Examples.LorenzZonotope`)

The classical Lorenz system, `σ = 10`, `ρ = 28`, `β = 8/3`, from `(1, 1, 1)`. The kernel checks
128 order-8 fixed-point dyadic zonotope steps (`h = 1/128`, `prec = 40`, `maxGens = 3`) in eight
checkpointed hinted segments. The result is an endpoint enclosure at `t = 1` with width below
`0.00035` per coordinate — tighter than `Smooth.Examples.LorenzLohner` (`< 0.0008`) while checking
in ~12 seconds instead of ~3 minutes.

This module is not imported by `Smooth`. Check it with `lake build Smooth.Examples.LorenzZonotope`.
-/

namespace Smooth.Examples.LorenzZonotope

open Set Smooth.Multi Smooth.Dynamics.Flow Smooth.Dynamics.Zonotope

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

/-- The start state at `(1, 1, 1)`. -/
def start : ZSt := pointZ 40 ![1, 1, 1]

/-- Checkpoint at `t = 1/8`. -/
def cp1 : ZSt :=
  [⟨3097822014942, [5573, (-722), 3081], 1022⟩,
   ⟨6582571146091, [11268, (-1902), 1343], 1214⟩,
   ⟨1488708869582, [2324, 4093, 299], 605⟩]

def hints1_0 : StepHint := (446676598787, [])
def hints1_rest : List StepHint :=
  [(446981976943, [.merge 2 5 1048428539977, .merge 1 4 1132513814459, .merge 0 3 1226378354057]),
   (454058151899, [.merge 2 5 557350101148, .merge 1 4 706868993690, .merge 0 3 846321695639]),
   (467454630873, [.merge 2 5 371853207124, .merge 1 4 515944396994, .merge 0 3 554595111008]),
   (486848932481, [.merge 2 5 295357532273, .merge 1 4 419368104427, .merge 0 3 425394415292]),
   (512030154641, [.merge 2 5 257823917105, .merge 1 4 356555325216, .drop 3]),
   (542885024221, [.merge 2 5 235334543985, .merge 1 4 246689433301, .drop 3]),
   (579385909647, [.merge 2 5 231874109779, .merge 1 4 245841300418, .drop 3]),
   (621580293105, [.merge 2 5 239280748767, .merge 1 4 247527457364, .merge 0 1 4417121177318]),
   (669581198559, [.merge 1 5 253070190713, .merge 2 3 1026554346592, .merge 0 3 238691893394]),
   (723558049667, [.merge 1 5 265811042661, .merge 2 3 387988353311, .merge 0 3 203304972883]),
   (783727390197, [.merge 1 5 273720257909, .merge 2 3 306636911024, .merge 0 3 197091340997]),
   (850342819221, [.merge 1 5 289995981251, .drop 3, .merge 0 3 205981443182]),
   (923683390745, [.merge 1 5 292305135209, .merge 0 2 389027612005, .merge 0 3 131912747184]),
   (1004039576341, [.merge 2 3 1107650528240, .merge 1 4 304216234633, .merge 0 3 154800217112]),
   (1091695696569, [.merge 2 3 431029049030, .merge 1 4 327687358381, .merge 0 3 151844977982])]

/-- Checkpoint at `t = 2/8`. -/
def cp2 : ZSt :=
  [⟨12141735644110, [224476, (-45176)], 126703⟩,
   ⟨23942324386484, [345577, (-152454), 241268], 36221⟩,
   ⟨12113070439712, [442589, 142747, 0], 282261⟩]

def hints2_0 : StepHint :=
  (1186907480427, [.merge 2 3 365918502506, .merge 1 4 342265373451, .merge 0 3 166678214663])
def hints2_rest : List StepHint :=
  [(1289873112047, [.drop 3, .merge 1 4 365502136154, .merge 0 3 191841352274]),
   (1400695764253, [.merge 0 2 267115686135, .drop 4, .merge 0 3 150319577780]),
   (1519335214141, [.merge 2 3 953301756729, .merge 0 3 129650267206, .drop 3]),
   (1645545705625, [.merge 2 3 332688431356, .merge 0 3 122994632918, .merge 0 1 (-101150632640)]),
   (1778796806907, [.merge 2 5 1231215724849, .merge 1 3 333748047270, .merge 0 3 152959250946]),
   (1918173705555, [.merge 2 5 421165562975, .drop 3, .merge 0 1 245013912771]),
   (2062253311845, [.merge 1 5 313592826466, .merge 2 4 1247330858618, .drop 3]),
   (2208952975849, [.merge 1 5 307219330176, .merge 2 4 597701854849, .drop 3]),
   (2355349769651, [.merge 1 5 340288634783, .merge 2 4 505637822006, .drop 3]),
   (2497470886885, [.merge 1 5 374720215839, .merge 2 4 458595950157, .drop 3]),
   (2630060116817, [.merge 1 5 405019755444, .merge 2 4 429105750961, .drop 3]),
   (2746332640633, [.merge 1 5 429458307917, .merge 2 4 408851685042, .drop 3]),
   (2837741340687, [.merge 1 5 449982883693, .merge 2 4 395870022219, .merge 0 2 1839735613321]),
   (2893793254199, [.merge 2 3 630483834127, .drop 4, .drop 3]),
   (3160291143109, [.merge 2 3 153583901390, .merge 0 2 322421112943, .drop 3])]

/-- Checkpoint at `t = 3/8`. -/
def cp3 : ZSt :=
  [⟨20139920025955, [(-5924674), 5570538, 10736125], 2619063⟩,
   ⟨10483983731320, [(-24887236), (-5780579), (-1761886)], 1763481⟩,
   ⟨52437458851717, [3142466, 22287731, 827546], 1544020⟩]

def hints3_0 : StepHint :=
  (3626404019485, [.merge 2 4 717465990623, .drop 3, .merge 0 1 (-24858514266)])
def hints3_rest : List StepHint :=
  [(4124885406559, [.merge 2 5 914732728015, .merge 1 4 851548408952, .drop 3]),
   (4643992617381, [.merge 2 5 474883044459, .merge 1 4 357710616447, .drop 3]),
   (5166179693903, [.merge 2 5 454660524514, .merge 1 4 356752993877, .drop 3]),
   (5667433821843, [.merge 0 5 836340996206, .drop 4, .drop 3]),
   (6117252756539, [.merge 0 5 542737354974, .drop 3, .merge 0 1 555236544262]),
   (6479635360099, [.merge 2 4 1401403414722, .merge 0 4 331257434947, .merge 0 1 223910583546]),
   (6715422814601, [.merge 2 3 675301099658, .merge 0 4 223880730588, .merge 1 3 573388054913]),
   (6786151458305, [.merge 2 3 260319167871, .merge 1 3 266869565100, .merge 0 3 234664447215]),
   (6659244606765, [.merge 2 3 222293395440, .merge 0 4 221496130940, .drop 3]),
   (6313883625905, [.drop 3, .merge 0 4 178783003366, .merge 0 2 272484995756]),
   (5746421724091, [.merge 2 4 763491527447, .merge 1 4 381120195858, .drop 3]),
   (5163237109571, [.merge 2 4 398999840328, .merge 1 4 352658590362, .drop 3]),
   (5805523330455, [.merge 1 5 317995476177, .merge 0 4 (-195602411322), .drop 3]),
   (6229213100305, [.merge 1 5 282608605859, .merge 0 4 (-200335463951), .merge 1 2 326487108052]),
   (6413415260153, [.merge 2 3 376211867202, .merge 1 4 168678282503, .merge 0 3 (-475305329630)])]

/-- Checkpoint at `t = 4/8`. -/
def cp4 : ZSt :=
  [⟨1317515069186, [(-17036333), (-30760673), (-108186)], 12819287⟩,
   ⟨(-9749586995822), [701523, (-45997152), (-1270046)], 1296095⟩,
   ⟨35684364232305, [(-16530975), 13713997, 39577923], 547278⟩]

def hints4_0 : StepHint :=
  (6360501319431, [.merge 0 4 (-132540907275), .merge 2 3 304980495031, .merge 1 3 116070872054])
def hints4_rest : List StepHint :=
  [(6094441560877, [.merge 2 3 158464438932, .merge 1 4 69373162741, .merge 0 3 (-123045065532)]),
   (5655623036587, [.merge 2 3 132830321928, .drop 4, .merge 0 3 (-107979297260)]),
   (5093626883413, [.drop 3, .merge 1 3 (-91996168858), .drop 3]),
   (4459798233769, [.merge 1 4 (-78354394317), .drop 3, .drop 3]),
   (3801085677771, [.merge 1 4 (-66625676639), .drop 3, .drop 3]),
   (3155997752545, [.merge 1 4 (-58777727461), .drop 3, .drop 3]),
   (2928247842139, [.merge 1 4 (-54186853112), .drop 3, .drop 3]),
   (2920763858521, [.merge 1 4 (-51258326257), .drop 3, .drop 3]),
   (2840114247509, [.merge 1 4 (-48865621935), .drop 3, .drop 3]),
   (2709077815217, [.merge 1 4 (-46637198938), .drop 3, .drop 3]),
   (2546708205457, [.merge 1 4 (-44413351613), .drop 3, .drop 3]),
   (2368044978571, [.merge 1 4 (-42063674076), .drop 3, .drop 3]),
   (2184330797525, [.merge 1 4 (-39455462489), .drop 3, .merge 1 2 235854526560]),
   (2016235651655, [.merge 2 5 801067273677, .merge 1 4 (-100091769226), .merge 0 3 (-930356635283)]),
   (1871286753613, [.merge 2 5 387966882289, .merge 1 4 (-44770482231), .drop 3])]

/-- Checkpoint at `t = 5/8`. -/
def cp5 : ZSt :=
  [⟨(-6099371633942), [(-33375511), 4627870, 19151823], 569683⟩,
   ⟨(-8885574107339), [(-25183604), 17027114, (-2286737)], 8809312⟩,
   ⟨28552646613249, [51087663, 44850065, (-16554867)], 677939⟩]

def hints5_0 : StepHint := (1729251883487, [.merge 2 5 43045522390, .drop 4, .drop 3])
def hints5_rest : List StepHint :=
  [(1592205812307, [.merge 2 5 28951805813, .drop 4, .drop 3]),
   (1461628221965, [.merge 2 5 31210806968, .drop 4, .drop 3]),
   (1338512155259, [.merge 2 5 34090804532, .drop 4, .drop 3]),
   (1223462097311, [.merge 2 5 37099327422, .drop 4, .drop 3]),
   (1116778208291, [.merge 2 5 40196217857, .drop 4, .drop 0]),
   (1018527075561, [.merge 1 5 281240372098, .merge 2 3 604866195329, .drop 3]),
   (928599789289, [.merge 1 5 20996838218, .merge 2 3 26770006815, .drop 3]),
   (846758171381, [.merge 1 5 6733026074, .merge 2 3 21997412243, .drop 3]),
   (772673628223, [.merge 1 5 7708441624, .merge 2 3 23018294716, .drop 3]),
   (705955314931, [.merge 1 5 9257803747, .merge 2 3 24579387103, .drop 3]),
   (646173015089, [.merge 1 5 10995712671, .merge 2 3 26437213450, .drop 3]),
   (592874659349, [.merge 1 5 12941141457, .merge 2 3 28598509305, .drop 3]),
   (545599498375, [.merge 1 5 15151380424, .merge 2 3 31137677943, .drop 3]),
   (503887813305, [.merge 1 5 17709701714, .merge 2 3 34149675450, .drop 3]),
   (467287986973, [.merge 1 5 20723101762, .merge 2 3 37750036075, .drop 3])]

/-- Checkpoint at `t = 6/8`. -/
def cp6 : ZSt :=
  [⟨(-8649681489302), [(-17913681), 43662113, 28380530], 660706⟩,
   ⟨(-10398448829787), [33490147, 67912178, 2210450], 535271⟩,
   ⟨27454657197142, [106706677, (-7411606), (-12064084)], 547360⟩]

def hints6_0 : StepHint := (435361485167, [.merge 1 5 24321853533, .drop 3, .drop 3])
def hints6_rest : List StepHint :=
  [(407686180985, [.merge 1 5 15623036179, .drop 3, .drop 3]),
   (383858449701, [.merge 1 5 16542660719, .drop 3, .drop 3]),
   (363494462825, [.merge 0 5 14130566734, .drop 3, .drop 3]),
   (346230438029, [.merge 0 5 16566846398, .drop 3, .drop 3]),
   (331722510523, [.merge 0 5 18951330134, .drop 3, .drop 3]),
   (319646291331, [.merge 0 5 21480064982, .drop 3, .merge 0 2 (-300757992922)]),
   (309696875405, [.merge 0 5 25438786307, .merge 2 4 876013274952, .drop 3]),
   (301584851969, [.merge 2 4 37941626145, .merge 0 4 22114441858, .drop 3]),
   (295038967877, [.merge 2 4 29711845032, .merge 0 4 17891437501, .drop 3]),
   (289803462627, [.merge 2 4 27568675620, .merge 0 4 19072612275, .merge 1 2 486070030744]),
   (285638701207, [.merge 2 3 197372032819, .merge 0 4 148412700466, .merge 1 3 110857421816]),
   (282316079925, [.merge 2 3 361693970843, .merge 0 4 37408643191, .merge 1 3 50333413353]),
   (279616801735, [.merge 2 3 116535891885, .merge 0 4 22018570522, .merge 1 3 25814506452]),
   (277337371437, [.merge 0 5 11542280018, .merge 2 3 62977832676, .merge 1 3 15090523596]),
   (275284548141, [.merge 0 5 7202254874, .merge 2 3 37373734736, .merge 1 3 9393921705])]

/-- Checkpoint at `t = 7/8`. -/
def cp7 : ZSt :=
  [⟨(-10479058270593), [51895404, 42529397, 4069952], 6261696⟩,
   ⟨(-11378047029435), [92642798, 5929378, (-17121928)], 73259⟩,
   ⟨30137906857926, [(-13536155), (-102322795), (-22210135)], 108032⟩]

def hints7_0 : StepHint :=
  (273275328995, [.merge 0 5 5920502113, .merge 2 3 24623950865, .merge 1 3 6433550830])
def hints7_rest : List StepHint :=
  [(271136686583, [.merge 0 5 5169731711, .merge 2 3 18279757654, .drop 3]),
   (268705391795, [.merge 2 3 8765089950, .merge 0 4 3950967446, .drop 3]),
   (265828339213, [.merge 2 3 6109315367, .merge 0 4 2824725713, .drop 3]),
   (262362676551, [.drop 3, .merge 0 4 2457510493, .drop 3]),
   (286193852435, [.merge 2 5 (-6192075540), .drop 3, .drop 3]),
   (312725474003, [.merge 2 5 (-6927056280), .drop 3, .drop 3]),
   (337435531133, [.merge 2 5 (-7817492291), .drop 3, .drop 3]),
   (360075740147, [.merge 2 5 (-8893497535), .drop 3, .merge 0 3 13286452699]),
   (380395846367, [.merge 0 4 6166189526, .merge 2 4 (-31202449349), .drop 3]),
   (398148201303, [.merge 0 4 4493298134, .merge 2 4 (-24671035393), .drop 3]),
   (413093427211, [.merge 0 4 3709944557, .merge 2 4 (-20299247667), .drop 3]),
   (425006409729, [.merge 0 4 3348084335, .merge 1 4 (-5116392817), .drop 3]),
   (433682272949, [.merge 0 4 2508506451, .merge 1 4 (-5243355090), .drop 3]),
   (438942525393, [.merge 0 4 2008246623, .merge 1 4 (-5221815672), .drop 3]),
   (440641362543, [.merge 0 4 1561273737, .merge 1 4 (-5446955454), .drop 3])]

/-- Checkpoint at `t = 1`. -/
def cp8 : ZSt :=
  [⟨(-10311846786253), [46724009, (-33042338), (-18688709)], 40027078⟩,
   ⟨(-9188655821951), [(-17200354), (-96290010), (-24214950)], 562354⟩,
   ⟨32284218146599, [(-129334371), (-33361369), 18178887], 686393⟩]

def hints8_0 : StepHint :=
  (438671330443, [.merge 0 4 1158192261, .merge 1 4 (-6032831335), .drop 3])
def hints8_rest : List StepHint :=
  [(432967523155, [.merge 2 4 (-3190758894), .merge 1 4 (-6655786853), .drop 3]),
   (423513959439, [.merge 2 4 (-5171719832), .merge 1 4 (-7575729044), .drop 3]),
   (410342294985, [.merge 2 4 (-7851073316), .merge 1 4 (-8572540363), .drop 3]),
   (393538007733, [.merge 2 4 (-12077896917), .merge 1 4 (-9699318057), .drop 3]),
   (373239109827, [.merge 2 4 (-17345353603), .merge 1 4 (-11026141451), .drop 3]),
   (349635519939, [.merge 2 4 (-23345882708), .merge 1 4 (-12439739820), .drop 3]),
   (322966150973, [.merge 2 4 (-29779863826), .merge 1 4 (-13853123542), .drop 3]),
   (300861214437, [.merge 2 4 (-36363228874), .merge 1 4 (-15194680174), .drop 3]),
   (319360217281, [.merge 2 4 (-42817170439), .merge 1 4 (-16398983486), .drop 3]),
   (334977275797, [.merge 2 4 (-48875725378), .merge 0 4 (-18309754776), .drop 3]),
   (347559144059, [.merge 2 4 (-32800788273), .merge 0 4 (-19290575732), .drop 3]),
   (357001414737, [.merge 1 4 (-8709761744), .merge 0 4 (-20705767405), .drop 3]),
   (363252803385, [.merge 1 4 (-9207798481), .merge 0 4 (-24056867262), .drop 3]),
   (366313324625, [.merge 1 4 (-7849593121), .merge 0 4 (-25113313557), .drop 3]),
   (366232618389, [.merge 1 4 (-8434996166), .merge 0 4 (-25376826463), .drop 3])]

theorem segment (hint : StepHint) (rest : List StepHint) {S T : ZSt} (hlen : rest.length = 15)
    (h : zsegCheckHints lorenz (1 / 128) 8 40 tubeLo tubeHi hint rest S T = true) :
    Reach lorenz (1 / 8) tubeLo tubeHi (InZ 40 S) (InZ 40 T) := by
  have hr := reach_of_zsegCheckHints (by norm_num) h
  rw [hlen] at hr
  have ht : (((15 + 1 : ℕ) : ℝ) * ((1 / 128 : ℚ) : ℝ)) = 1 / 8 := by norm_num
  rwa [ht] at hr

theorem seg1 : Reach lorenz (1 / 8) tubeLo tubeHi (InZ 40 start) (InZ 40 cp1) :=
  segment hints1_0 hints1_rest rfl (by decide +kernel)

theorem seg2 : Reach lorenz (1 / 8) tubeLo tubeHi (InZ 40 cp1) (InZ 40 cp2) :=
  segment hints2_0 hints2_rest rfl (by decide +kernel)

theorem seg3 : Reach lorenz (1 / 8) tubeLo tubeHi (InZ 40 cp2) (InZ 40 cp3) :=
  segment hints3_0 hints3_rest rfl (by decide +kernel)

theorem seg4 : Reach lorenz (1 / 8) tubeLo tubeHi (InZ 40 cp3) (InZ 40 cp4) :=
  segment hints4_0 hints4_rest rfl (by decide +kernel)

theorem seg5 : Reach lorenz (1 / 8) tubeLo tubeHi (InZ 40 cp4) (InZ 40 cp5) :=
  segment hints5_0 hints5_rest rfl (by decide +kernel)

theorem seg6 : Reach lorenz (1 / 8) tubeLo tubeHi (InZ 40 cp5) (InZ 40 cp6) :=
  segment hints6_0 hints6_rest rfl (by decide +kernel)

theorem seg7 : Reach lorenz (1 / 8) tubeLo tubeHi (InZ 40 cp6) (InZ 40 cp7) :=
  segment hints7_0 hints7_rest rfl (by decide +kernel)

theorem seg8 : Reach lorenz (1 / 8) tubeLo tubeHi (InZ 40 cp7) (InZ 40 cp8) :=
  segment hints8_0 hints8_rest rfl (by decide +kernel)

theorem reach_one : Reach lorenz 1 tubeLo tubeHi (InZ 40 start) (InZ 40 cp8) := by
  have p : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have h2 := Reach.trans p p seg1 seg2
  have h3 := Reach.trans (by norm_num) p h2 seg3
  have h4 := Reach.trans (by norm_num) p h3 seg4
  have h5 := Reach.trans (by norm_num) p h4 seg5
  have h6 := Reach.trans (by norm_num) p h5 seg6
  have h7 := Reach.trans (by norm_num) p h6 seg7
  have h8 := Reach.trans (by norm_num) p h7 seg8
  have ht : (1 / 8 + 1 / 8 + 1 / 8 + 1 / 8 + 1 / 8 + 1 / 8 + 1 / 8 + 1 / 8 : ℝ) = 1 := by
    norm_num
  rwa [ht] at h8

/-- Certified endpoint box, tighter than `LorenzLohner` (`width ≤ 0.0004` per coordinate). -/
theorem cp8_bounds :
    zInBounds 40 ![-93787 / 10000, -83572 / 10000, 293621 / 10000]
      ![-93784 / 10000, -83569 / 10000, 293625 / 10000] cp8 = true := by
  decide +kernel

theorem start_mem : InZ (n := 3) 40 start (![1, 1, 1] : Fin 3 → ℝ) := by
  have h := mem_pointZ (n := 3) 40 ![1, 1, 1]
  have e : (fun i => (((![1, 1, 1] : Fin 3 → ℚ) i : ℚ) : ℝ)) = ![1, 1, 1] := by
    ext i
    fin_cases i <;> simp
  rw [e] at h
  exact h

/-- The Lorenz solution from `(1, 1, 1)` exists on `[0, 1]`, stays in a box, and has a certified
endpoint enclosure with width at most `4 × 10⁻⁴` per coordinate. -/
theorem lorenz_exists :
    ∃ y : ℝ → Fin 3 → ℝ, y 0 = ![1, 1, 1] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y
        ![10 * (y t 1 - y t 0), y t 0 * (28 - y t 2) - y t 1, y t 0 * y t 1 - 8 / 3 * y t 2]
        (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |y t 0| ≤ 25 ∧ |y t 1| ≤ 35 ∧ -1 ≤ y t 2 ∧ y t 2 ≤ 55) ∧
      (-93787 / 10000 ≤ y 1 0 ∧ y 1 0 ≤ -93784 / 10000) ∧
      (-83572 / 10000 ≤ y 1 1 ∧ y 1 1 ≤ -83569 / 10000) ∧
      (293621 / 10000 ≤ y 1 2 ∧ y 1 2 ≤ 293625 / 10000) := by
  obtain ⟨y, hy0, hy, hB, hE⟩ := reach_one _ start_mem
  have hW := within_of_zInBounds (by decide) cp8_bounds hE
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

end Smooth.Examples.LorenzZonotope

#assert_standard_axioms Smooth.Examples.LorenzZonotope.lorenz_exists
