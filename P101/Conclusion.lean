module
public import P101.HJB
public import P101.Nodes.N0
public import P101.Nodes.N8
public import P101.Nodes.N16
public import P101.Nodes.N24
public import P101.Nodes.N32
public import P101.Nodes.N40
public import P101.Nodes.N48
public import P101.Nodes.N56
public import P101.Nodes.N64
public import P101.Nodes.N72
public import P101.Nodes.N80
public import P101.Nodes.N88
public import P101.Nodes.N96
public import P101.Nodes.N104
public import P101.Nodes.N112
public import P101.Nodes.N120
public import P101.Nodes.N128
public import P101.Nodes.N136
public import P101.Nodes.N144
public import P101.Nodes.N152
public import P101.Nodes.N160
public import P101.Nodes.N168
public import P101.Nodes.N176
public import P101.Nodes.N184
public import P101.Nodes.N192
public import P101.Nodes.N200
public import P101.Nodes.N208
public import P101.Nodes.N216
public import P101.Nodes.N224
public import P101.Nodes.N232

@[expose] public section
noncomputable section
namespace P101.Cert
open Storage CertificateData

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem interval0 : Mesh (knot 0) (knot 542927195213)
    (trace 0 row0) (trace 542927195213 row3) :=
  cell (width := 542927195213) (by decide) (by decide) node0 node1 node2 node3

theorem interval1 : Mesh (knot 542927195213) (knot 1645847488387)
    (trace 542927195213 row3) (trace 1645847488387 row6) :=
  cell (width := 1102920293174) (by decide) (by decide) node4 node5 node6 node7

theorem interval2 : Mesh (knot 1645847488387) (knot 3148731316473)
    (trace 1645847488387 row6) (trace 3148731316473 row9) :=
  cell (width := 1502883828086) (by decide) (by decide) node8 node9 node10 node11

theorem interval3 : Mesh (knot 3148731316473) (knot 4989276608195)
    (trace 3148731316473 row9) (trace 4989276608195 row12) :=
  cell (width := 1840545291722) (by decide) (by decide) node12 node13 node14 node15

theorem interval4 : Mesh (knot 4989276608195) (knot 7130066869970)
    (trace 4989276608195 row12) (trace 7130066869970 row15) :=
  cell (width := 2140790261775) (by decide) (by decide) node16 node17 node18 node19

theorem interval5 : Mesh (knot 7130066869970) (knot 9545168439736)
    (trace 7130066869970 row15) (trace 9545168439736 row18) :=
  cell (width := 2415101569766) (by decide) (by decide) node20 node21 node22 node23

theorem interval6 : Mesh (knot 9545168439736) (knot 12215140313825)
    (trace 9545168439736 row18) (trace 12215140313825 row21) :=
  cell (width := 2669971874089) (by decide) (by decide) node24 node25 node26 node27

theorem interval7 : Mesh (knot 12215140313825) (knot 15124658419888)
    (trace 12215140313825 row21) (trace 15124658419888 row24) :=
  cell (width := 2909518106063) (by decide) (by decide) node28 node29 node30 node31

theorem interval8 : Mesh (knot 15124658419888) (knot 18261212535960)
    (trace 15124658419888 row24) (trace 18261212535960 row27) :=
  cell (width := 3136554116072) (by decide) (by decide) node32 node33 node34 node35

theorem interval9 : Mesh (knot 18261212535960) (knot 21614320950281)
    (trace 18261212535960 row27) (trace 21614320950281 row30) :=
  cell (width := 3353108414321) (by decide) (by decide) node36 node37 node38 node39

theorem interval10 : Mesh (knot 21614320950281) (knot 25175023942389)
    (trace 21614320950281 row30) (trace 25175023942389 row33) :=
  cell (width := 3560702992108) (by decide) (by decide) node40 node41 node42 node43

theorem interval11 : Mesh (knot 25175023942389) (knot 28935539868481)
    (trace 25175023942389 row33) (trace 28935539868481 row36) :=
  cell (width := 3760515926092) (by decide) (by decide) node44 node45 node46 node47

theorem interval12 : Mesh (knot 28935539868481) (knot 32889022027185)
    (trace 28935539868481 row36) (trace 32889022027185 row39) :=
  cell (width := 3953482158704) (by decide) (by decide) node48 node49 node50 node51

theorem interval13 : Mesh (knot 32889022027185) (knot 37029381071828)
    (trace 32889022027185 row39) (trace 37029381071828 row42) :=
  cell (width := 4140359044643) (by decide) (by decide) node52 node53 node54 node55

theorem interval14 : Mesh (knot 37029381071828) (knot 41351151756566)
    (trace 37029381071828 row42) (trace 41351151756566 row45) :=
  cell (width := 4321770684738) (by decide) (by decide) node56 node57 node58 node59

theorem interval15 : Mesh (knot 41351151756566) (knot 45849390659669)
    (trace 41351151756566 row45) (trace 45849390659669 row48) :=
  cell (width := 4498238903103) (by decide) (by decide) node60 node61 node62 node63

theorem interval16 : Mesh (knot 45849390659669) (knot 50519596153460)
    (trace 45849390659669 row48) (trace 50519596153460 row51) :=
  cell (width := 4670205493791) (by decide) (by decide) node64 node65 node66 node67

theorem interval17 : Mesh (knot 50519596153460) (knot 55357644730643)
    (trace 50519596153460 row51) (trace 55357644730643 row54) :=
  cell (width := 4838048577183) (by decide) (by decide) node68 node69 node70 node71

theorem interval18 : Mesh (knot 55357644730643) (knot 60359739603401)
    (trace 55357644730643 row54) (trace 60359739603401 row57) :=
  cell (width := 5002094872758) (by decide) (by decide) node72 node73 node74 node75

theorem interval19 : Mesh (knot 60359739603401) (knot 65522368676426)
    (trace 60359739603401 row57) (trace 65522368676426 row60) :=
  cell (width := 5162629073025) (by decide) (by decide) node76 node77 node78 node79

theorem interval20 : Mesh (knot 65522368676426) (knot 70842269793027)
    (trace 65522368676426 row60) (trace 70842269793027 row63) :=
  cell (width := 5319901116601) (by decide) (by decide) node80 node81 node82 node83

theorem interval21 : Mesh (knot 70842269793027) (knot 76316401703550)
    (trace 70842269793027 row63) (trace 76316401703550 row66) :=
  cell (width := 5474131910523) (by decide) (by decide) node84 node85 node86 node87

theorem interval22 : Mesh (knot 76316401703550) (knot 81941919592597)
    (trace 76316401703550 row66) (trace 81941919592597 row69) :=
  cell (width := 5625517889047) (by decide) (by decide) node88 node89 node90 node91

theorem interval23 : Mesh (knot 81941919592597) (knot 87716154279159)
    (trace 81941919592597 row69) (trace 87716154279159 row72) :=
  cell (width := 5774234686562) (by decide) (by decide) node92 node93 node94 node95

theorem interval24 : Mesh (knot 87716154279159) (knot 93636594406170)
    (trace 87716154279159 row72) (trace 93636594406170 row75) :=
  cell (width := 5920440127011) (by decide) (by decide) node96 node97 node98 node99

theorem interval25 : Mesh (knot 93636594406170) (knot 99700871085861)
    (trace 93636594406170 row75) (trace 99700871085861 row78) :=
  cell (width := 6064276679691) (by decide) (by decide) node100 node101 node102 node103

theorem interval26 : Mesh (knot 99700871085861) (knot 105906744579601)
    (trace 99700871085861 row78) (trace 105906744579601 row81) :=
  cell (width := 6205873493740) (by decide) (by decide) node104 node105 node106 node107

theorem interval27 : Mesh (knot 105906744579601) (knot 112252092676392)
    (trace 105906744579601 row81) (trace 112252092676392 row84) :=
  cell (width := 6345348096791) (by decide) (by decide) node108 node109 node110 node111

theorem interval28 : Mesh (knot 112252092676392) (knot 118734900499715)
    (trace 112252092676392 row84) (trace 118734900499715 row87) :=
  cell (width := 6482807823323) (by decide) (by decide) node112 node113 node114 node115

theorem interval29 : Mesh (knot 118734900499715) (knot 125353251523425)
    (trace 118734900499715 row87) (trace 125353251523425 row90) :=
  cell (width := 6618351023710) (by decide) (by decide) node116 node117 node118 node119

theorem interval30 : Mesh (knot 125353251523425) (knot 132105319617307)
    (trace 125353251523425 row90) (trace 132105319617307 row93) :=
  cell (width := 6752068093882) (by decide) (by decide) node120 node121 node122 node123

theorem interval31 : Mesh (knot 132105319617307) (knot 138989361974536)
    (trace 132105319617307 row93) (trace 138989361974536 row96) :=
  cell (width := 6884042357229) (by decide) (by decide) node124 node125 node126 node127

theorem interval32 : Mesh (knot 138989361974536) (knot 146003712798461)
    (trace 138989361974536 row96) (trace 146003712798461 row99) :=
  cell (width := 7014350823925) (by decide) (by decide) node128 node129 node130 node131

theorem interval33 : Mesh (knot 146003712798461) (knot 153146777646429)
    (trace 146003712798461 row99) (trace 153146777646429 row102) :=
  cell (width := 7143064847968) (by decide) (by decide) node132 node133 node134 node135

theorem interval34 : Mesh (knot 153146777646429) (knot 160417028344777)
    (trace 153146777646429 row102) (trace 160417028344777 row105) :=
  cell (width := 7270250698348) (by decide) (by decide) node136 node137 node138 node139

theorem interval35 : Mesh (knot 160417028344777) (knot 167812998402466)
    (trace 160417028344777 row105) (trace 167812998402466 row108) :=
  cell (width := 7395970057689) (by decide) (by decide) node140 node141 node142 node143

theorem interval36 : Mesh (knot 167812998402466) (knot 175333278861874)
    (trace 167812998402466 row108) (trace 175333278861874 row111) :=
  cell (width := 7520280459408) (by decide) (by decide) node144 node145 node146 node147

theorem interval37 : Mesh (knot 175333278861874) (knot 182976514534256)
    (trace 175333278861874 row111) (trace 182976514534256 row114) :=
  cell (width := 7643235672382) (by decide) (by decide) node148 node149 node150 node151

theorem interval38 : Mesh (knot 182976514534256) (knot 190741400574960)
    (trace 182976514534256 row114) (trace 190741400574960 row117) :=
  cell (width := 7764886040704) (by decide) (by decide) node152 node153 node154 node155

theorem interval39 : Mesh (knot 190741400574960) (knot 198626679359723)
    (trace 190741400574960 row117) (trace 198626679359723 row120) :=
  cell (width := 7885278784763) (by decide) (by decide) node156 node157 node158 node159

theorem interval40 : Mesh (knot 198626679359723) (knot 206631137628659)
    (trace 198626679359723 row120) (trace 206631137628659 row123) :=
  cell (width := 8004458268936) (by decide) (by decide) node160 node161 node162 node163

theorem interval41 : Mesh (knot 206631137628659) (knot 214753603868981)
    (trace 206631137628659 row123) (trace 214753603868981 row126) :=
  cell (width := 8122466240322) (by decide) (by decide) node164 node165 node166 node167

theorem interval42 : Mesh (knot 214753603868981) (knot 222992945911240)
    (trace 214753603868981 row126) (trace 222992945911240 row129) :=
  cell (width := 8239342042259) (by decide) (by decide) node168 node169 node170 node171

theorem interval43 : Mesh (knot 222992945911240) (knot 231348068717065)
    (trace 222992945911240 row129) (trace 231348068717065 row132) :=
  cell (width := 8355122805825) (by decide) (by decide) node172 node173 node174 node175

theorem interval44 : Mesh (knot 231348068717065) (knot 239817912339125)
    (trace 231348068717065 row132) (trace 239817912339125 row135) :=
  cell (width := 8469843622060) (by decide) (by decide) node176 node177 node178 node179

theorem interval45 : Mesh (knot 239817912339125) (knot 248401450036326)
    (trace 239817912339125 row135) (trace 248401450036326 row138) :=
  cell (width := 8583537697201) (by decide) (by decide) node180 node181 node182 node183

theorem interval46 : Mesh (knot 248401450036326) (knot 257097686529307)
    (trace 248401450036326 row138) (trace 257097686529307 row141) :=
  cell (width := 8696236492981) (by decide) (by decide) node184 node185 node186 node187

theorem interval47 : Mesh (knot 257097686529307) (knot 265905656383005)
    (trace 257097686529307 row141) (trace 265905656383005 row144) :=
  cell (width := 8807969853698) (by decide) (by decide) node188 node189 node190 node191

theorem interval48 : Mesh (knot 265905656383005) (knot 274824422504553)
    (trace 265905656383005 row144) (trace 274824422504553 row147) :=
  cell (width := 8918766121548) (by decide) (by decide) node192 node193 node194 node195

theorem interval49 : Mesh (knot 274824422504553) (knot 283853074746095)
    (trace 274824422504553 row147) (trace 283853074746095 row150) :=
  cell (width := 9028652241542) (by decide) (by decide) node196 node197 node198 node199

theorem interval50 : Mesh (knot 283853074746095) (knot 292990728603219)
    (trace 283853074746095 row150) (trace 292990728603219 row153) :=
  cell (width := 9137653857124) (by decide) (by decide) node200 node201 node202 node203

theorem interval51 : Mesh (knot 292990728603219) (knot 302236524000713)
    (trace 292990728603219 row153) (trace 302236524000713 row156) :=
  cell (width := 9245795397494) (by decide) (by decide) node204 node205 node206 node207

theorem interval52 : Mesh (knot 302236524000713) (knot 311589624158198)
    (trace 302236524000713 row156) (trace 311589624158198 row159) :=
  cell (width := 9353100157485) (by decide) (by decide) node208 node209 node210 node211

theorem interval53 : Mesh (knot 311589624158198) (knot 321049214528973)
    (trace 311589624158198 row159) (trace 321049214528973 row162) :=
  cell (width := 9459590370775) (by decide) (by decide) node212 node213 node214 node215

theorem interval54 : Mesh (knot 321049214528973) (knot 330614501806075)
    (trace 321049214528973 row162) (trace 330614501806075 row165) :=
  cell (width := 9565287277102) (by decide) (by decide) node216 node217 node218 node219

theorem interval55 : Mesh (knot 330614501806075) (knot 340284712990136)
    (trace 330614501806075 row165) (trace 340284712990136 row168) :=
  cell (width := 9670211184061) (by decide) (by decide) node220 node221 node222 node223

theorem interval56 : Mesh (knot 340284712990136) (knot 350059094514153)
    (trace 340284712990136 row168) (trace 350059094514153 row171) :=
  cell (width := 9774381524017) (by decide) (by decide) node224 node225 node226 node227

theorem interval57 : Mesh (knot 350059094514153) (knot 359936911420765)
    (trace 350059094514153 row171) (trace 359936911420765 row174) :=
  cell (width := 9877816906612) (by decide) (by decide) node228 node229 node230 node231

theorem interval58 : Mesh (knot 359936911420765) (knot 369917446588020)
    (trace 359936911420765 row174) (trace 369917446588020 row177) :=
  cell (width := 9980535167255) (by decide) (by decide) node232 node233 node234 node235

theorem interval59 : Mesh (knot 369917446588020) (knot 380000000000000)
    (trace 369917446588020 row177) (trace 380000000000000 row180) :=
  cell (width := 10082553411980) (by decide) (by decide) node236 node237 node238 node239

theorem half : Mesh 0 (19/5) (store row0) (fun s => store row180 s - allowance * (19/5)) := by
  have mesh := (((((interval0.join (interval1.join interval2)).join ((interval3.join interval4).join (interval5.join interval6))).join (((interval7.join interval8).join (interval9.join interval10)).join ((interval11.join interval12).join (interval13.join interval14)))).join (((interval15.join (interval16.join interval17)).join ((interval18.join interval19).join (interval20.join interval21))).join (((interval22.join interval23).join (interval24.join interval25)).join ((interval26.join interval27).join (interval28.join interval29))))).join ((((interval30.join (interval31.join interval32)).join ((interval33.join interval34).join (interval35.join interval36))).join (((interval37.join interval38).join (interval39.join interval40)).join ((interval41.join interval42).join (interval43.join interval44)))).join (((interval45.join (interval46.join interval47)).join ((interval48.join interval49).join (interval50.join interval51))).join (((interval52.join interval53).join (interval54.join interval55)).join ((interval56.join interval57).join (interval58.join interval59))))))
  have first : knot 0 = 0 := by norm_num [knot]
  have last : knot 380000000000000 = 19/5 := by norm_num [knot]
  have start : trace 0 row0 = store row0 := by
    funext s; simp only [trace, first, mul_zero, sub_zero]
  have finish : trace 380000000000000 row180 = (fun s => store row180 s - allowance * (19/5)) := by
    funext s; simp only [trace, last]
  rw [first, last, start, finish] at mesh
  exact mesh

theorem separation : Separates (38/5) := by
  rw [show (38 : ℝ)/5 = 2 * (19/5) by norm_num]
  apply separates_of_half half
  · intro s
    exact congrArg Neg.neg (node_midpoint_odd s)
  · intro phase hp
    have initial : store row0 startState = -2889782554714926219264 := by
      change -SOS.eval (coords startState) node00 = _
      rw [node_initial, endpointNumerator]; norm_num
    have final : store row0 (flipSector (endState phase)) = store row0 startState :=
      congrArg Neg.neg (node_reflected_end row0 hp)
    rw [final, initial]
    norm_num [allowance]

end P101.Cert

namespace P101

theorem Gate.time_gt {first second : Sector} {T bound : ℝ} {drive : ℝ → ℂ} {det : ℝ → ℝ}
    (gate : Gate first second T bound drive det) : 38/5 < T * bound :=
  gate.ofMesh (by norm_num : (0 : ℝ) < 38/5) Cert.separation

end P101
