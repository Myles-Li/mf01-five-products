import Rich
import Dense
namespace MF01.Fibre.Uni
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F : Type*} [Field F] [CharP F 13]

def modulus : ℕ := dense% "work/modulus.vec"
theorem ok_modulus : ok modulus=true := by decide +kernel
def baseRow : ℕ := dense% "work/baseRow.vec"
theorem ok_baseRow : ok baseRow=true := by decide +kernel
def right0 : ℕ := dense% "work/right0.vec"
theorem ok_right0 : ok right0=true := by decide +kernel
def right1 : ℕ := dense% "work/right1.vec"
theorem ok_right1 : ok right1=true := by decide +kernel
def right2 : ℕ := dense% "work/right2.vec"
theorem ok_right2 : ok right2=true := by decide +kernel
def right3 : ℕ := dense% "work/right3.vec"
theorem ok_right3 : ok right3=true := by decide +kernel
def right4 : ℕ := dense% "work/right4.vec"
theorem ok_right4 : ok right4=true := by decide +kernel
lemma c0 (x : F) : U x 0 0 0 := by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using U.const x 0
lemma c1 (x : F) : U x 1 1 1 := by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using U.const x 1
lemma c2 (x : F) : U x 2 2 2 := by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using U.const x 2
lemma c3 (x : F) : U x 3 3 3 := by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using U.const x 3
lemma c7 (x : F) : U x 7 7 7 := by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using U.const x 7
lemma c12 (x : F) : U x 12 12 12 := by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using U.const x 12
def Recovered (T : F) (p : Pt F) : Prop :=
  let x := T-1
  val x baseRow=0 ∧
  horner x H0*p.z=val x right0 ∧ horner x H1*p.c=val x right1 ∧
  horner x H2*p.d=val x right2 ∧ horner x H3*p.e=val x right3 ∧ horner x H4*p.g=val x right4

def w7 : ℕ := dense% "work/w7.vec"
theorem ok_w7 : ok w7=true := by decide +kernel
def w8 : ℕ := dense% "work/w8.vec"
theorem ok_w8 : ok w8=true := by decide +kernel
def w9 : ℕ := dense% "work/w9.vec"
theorem ok_w9 : ok w9=true := by decide +kernel
def w10 : ℕ := dense% "work/w10.vec"
theorem ok_w10 : ok w10=true := by decide +kernel
def w11 : ℕ := dense% "work/w11.vec"
theorem ok_w11 : ok w11=true := by decide +kernel
def w12 : ℕ := dense% "work/w12.vec"
theorem ok_w12 : ok w12=true := by decide +kernel
def w13 : ℕ := dense% "work/w13.vec"
theorem ok_w13 : ok w13=true := by decide +kernel
def w14 : ℕ := dense% "work/w14.vec"
theorem ok_w14 : ok w14=true := by decide +kernel
def w15 : ℕ := dense% "work/w15.vec"
theorem ok_w15 : ok w15=true := by decide +kernel
def w16 : ℕ := dense% "work/w16.vec"
theorem ok_w16 : ok w16=true := by decide +kernel
def w17 : ℕ := dense% "work/w17.vec"
theorem ok_w17 : ok w17=true := by decide +kernel
def w18 : ℕ := dense% "work/w18.vec"
theorem ok_w18 : ok w18=true := by decide +kernel
def w19 : ℕ := dense% "work/w19.vec"
theorem ok_w19 : ok w19=true := by decide +kernel
def w20 : ℕ := dense% "work/w20.vec"
theorem ok_w20 : ok w20=true := by decide +kernel
def w21 : ℕ := dense% "work/w21.vec"
theorem ok_w21 : ok w21=true := by decide +kernel
def w22 : ℕ := dense% "work/w22.vec"
theorem ok_w22 : ok w22=true := by decide +kernel
def w23 : ℕ := dense% "work/w23.vec"
theorem ok_w23 : ok w23=true := by decide +kernel
def w24 : ℕ := dense% "work/w24.vec"
theorem ok_w24 : ok w24=true := by decide +kernel
def w25 : ℕ := dense% "work/w25.vec"
theorem ok_w25 : ok w25=true := by decide +kernel
def w26 : ℕ := dense% "work/w26.vec"
theorem ok_w26 : ok w26=true := by decide +kernel
def w27 : ℕ := dense% "work/w27.vec"
theorem ok_w27 : ok w27=true := by decide +kernel
def w28 : ℕ := dense% "work/w28.vec"
theorem ok_w28 : ok w28=true := by decide +kernel
def w29 : ℕ := dense% "work/w29.vec"
theorem ok_w29 : ok w29=true := by decide +kernel
def w30 : ℕ := dense% "work/w30.vec"
theorem ok_w30 : ok w30=true := by decide +kernel
def w31 : ℕ := dense% "work/w31.vec"
theorem ok_w31 : ok w31=true := by decide +kernel
def w32 : ℕ := dense% "work/w32.vec"
theorem ok_w32 : ok w32=true := by decide +kernel
def w33 : ℕ := dense% "work/w33.vec"
theorem ok_w33 : ok w33=true := by decide +kernel
def w34 : ℕ := dense% "work/w34.vec"
theorem ok_w34 : ok w34=true := by decide +kernel
def w35 : ℕ := dense% "work/w35.vec"
theorem ok_w35 : ok w35=true := by decide +kernel
def w36 : ℕ := dense% "work/w36.vec"
theorem ok_w36 : ok w36=true := by decide +kernel
def w37 : ℕ := dense% "work/w37.vec"
theorem ok_w37 : ok w37=true := by decide +kernel
def w38 : ℕ := dense% "work/w38.vec"
theorem ok_w38 : ok w38=true := by decide +kernel
def w39 : ℕ := dense% "work/w39.vec"
theorem ok_w39 : ok w39=true := by decide +kernel
def w40 : ℕ := dense% "work/w40.vec"
theorem ok_w40 : ok w40=true := by decide +kernel
def w41 : ℕ := dense% "work/w41.vec"
theorem ok_w41 : ok w41=true := by decide +kernel
def w42 : ℕ := dense% "work/w42.vec"
theorem ok_w42 : ok w42=true := by decide +kernel
def w43 : ℕ := dense% "work/w43.vec"
theorem ok_w43 : ok w43=true := by decide +kernel
def w44 : ℕ := dense% "work/w44.vec"
theorem ok_w44 : ok w44=true := by decide +kernel
def w45 : ℕ := dense% "work/w45.vec"
theorem ok_w45 : ok w45=true := by decide +kernel
def w46 : ℕ := dense% "work/w46.vec"
theorem ok_w46 : ok w46=true := by decide +kernel
def w47 : ℕ := dense% "work/w47.vec"
theorem ok_w47 : ok w47=true := by decide +kernel
def w48 : ℕ := dense% "work/w48.vec"
theorem ok_w48 : ok w48=true := by decide +kernel
def w49 : ℕ := dense% "work/w49.vec"
theorem ok_w49 : ok w49=true := by decide +kernel
def w50 : ℕ := dense% "work/w50.vec"
theorem ok_w50 : ok w50=true := by decide +kernel
def w51 : ℕ := dense% "work/w51.vec"
theorem ok_w51 : ok w51=true := by decide +kernel
def w52 : ℕ := dense% "work/w52.vec"
theorem ok_w52 : ok w52=true := by decide +kernel
def w53 : ℕ := dense% "work/w53.vec"
theorem ok_w53 : ok w53=true := by decide +kernel
def w54 : ℕ := dense% "work/w54.vec"
theorem ok_w54 : ok w54=true := by decide +kernel
def w55 : ℕ := dense% "work/w55.vec"
theorem ok_w55 : ok w55=true := by decide +kernel
def w56 : ℕ := dense% "work/w56.vec"
theorem ok_w56 : ok w56=true := by decide +kernel
def w57 : ℕ := dense% "work/w57.vec"
theorem ok_w57 : ok w57=true := by decide +kernel
def w58 : ℕ := dense% "work/w58.vec"
theorem ok_w58 : ok w58=true := by decide +kernel
def w59 : ℕ := dense% "work/w59.vec"
theorem ok_w59 : ok w59=true := by decide +kernel
def w60 : ℕ := dense% "work/w60.vec"
theorem ok_w60 : ok w60=true := by decide +kernel
def w61 : ℕ := dense% "work/w61.vec"
theorem ok_w61 : ok w61=true := by decide +kernel
def w62 : ℕ := dense% "work/w62.vec"
theorem ok_w62 : ok w62=true := by decide +kernel
def w63 : ℕ := dense% "work/w63.vec"
theorem ok_w63 : ok w63=true := by decide +kernel
def w64 : ℕ := dense% "work/w64.vec"
theorem ok_w64 : ok w64=true := by decide +kernel
def w65 : ℕ := dense% "work/w65.vec"
theorem ok_w65 : ok w65=true := by decide +kernel
def w66 : ℕ := dense% "work/w66.vec"
theorem ok_w66 : ok w66=true := by decide +kernel
def w67 : ℕ := dense% "work/w67.vec"
theorem ok_w67 : ok w67=true := by decide +kernel
def w68 : ℕ := dense% "work/w68.vec"
theorem ok_w68 : ok w68=true := by decide +kernel
def w69 : ℕ := dense% "work/w69.vec"
theorem ok_w69 : ok w69=true := by decide +kernel
def w70 : ℕ := dense% "work/w70.vec"
theorem ok_w70 : ok w70=true := by decide +kernel
def w71 : ℕ := dense% "work/w71.vec"
theorem ok_w71 : ok w71=true := by decide +kernel
def w72 : ℕ := dense% "work/w72.vec"
theorem ok_w72 : ok w72=true := by decide +kernel
def w73 : ℕ := dense% "work/w73.vec"
theorem ok_w73 : ok w73=true := by decide +kernel
def w74 : ℕ := dense% "work/w74.vec"
theorem ok_w74 : ok w74=true := by decide +kernel
def w75 : ℕ := dense% "work/w75.vec"
theorem ok_w75 : ok w75=true := by decide +kernel
def w76 : ℕ := dense% "work/w76.vec"
theorem ok_w76 : ok w76=true := by decide +kernel
def w77 : ℕ := dense% "work/w77.vec"
theorem ok_w77 : ok w77=true := by decide +kernel
def w78 : ℕ := dense% "work/w78.vec"
theorem ok_w78 : ok w78=true := by decide +kernel
def w79 : ℕ := dense% "work/w79.vec"
theorem ok_w79 : ok w79=true := by decide +kernel
def w80 : ℕ := dense% "work/w80.vec"
theorem ok_w80 : ok w80=true := by decide +kernel
def w81 : ℕ := dense% "work/w81.vec"
theorem ok_w81 : ok w81=true := by decide +kernel
def w82 : ℕ := dense% "work/w82.vec"
theorem ok_w82 : ok w82=true := by decide +kernel
def w83 : ℕ := dense% "work/w83.vec"
theorem ok_w83 : ok w83=true := by decide +kernel
def w84 : ℕ := dense% "work/w84.vec"
theorem ok_w84 : ok w84=true := by decide +kernel
def w85 : ℕ := dense% "work/w85.vec"
theorem ok_w85 : ok w85=true := by decide +kernel
def w86 : ℕ := dense% "work/w86.vec"
theorem ok_w86 : ok w86=true := by decide +kernel
def w87 : ℕ := dense% "work/w87.vec"
theorem ok_w87 : ok w87=true := by decide +kernel
def w88 : ℕ := dense% "work/w88.vec"
theorem ok_w88 : ok w88=true := by decide +kernel
def w89 : ℕ := dense% "work/w89.vec"
theorem ok_w89 : ok w89=true := by decide +kernel
def w90 : ℕ := dense% "work/w90.vec"
theorem ok_w90 : ok w90=true := by decide +kernel
def w91 : ℕ := dense% "work/w91.vec"
theorem ok_w91 : ok w91=true := by decide +kernel
def w92 : ℕ := dense% "work/w92.vec"
theorem ok_w92 : ok w92=true := by decide +kernel
def w93 : ℕ := dense% "work/w93.vec"
theorem ok_w93 : ok w93=true := by decide +kernel
def w94 : ℕ := dense% "work/w94.vec"
theorem ok_w94 : ok w94=true := by decide +kernel
def w95 : ℕ := dense% "work/w95.vec"
theorem ok_w95 : ok w95=true := by decide +kernel
def w96 : ℕ := dense% "work/w96.vec"
theorem ok_w96 : ok w96=true := by decide +kernel
def w97 : ℕ := dense% "work/w97.vec"
theorem ok_w97 : ok w97=true := by decide +kernel
def w98 : ℕ := dense% "work/w98.vec"
theorem ok_w98 : ok w98=true := by decide +kernel
def w99 : ℕ := dense% "work/w99.vec"
theorem ok_w99 : ok w99=true := by decide +kernel
def w100 : ℕ := dense% "work/w100.vec"
theorem ok_w100 : ok w100=true := by decide +kernel
def w101 : ℕ := dense% "work/w101.vec"
theorem ok_w101 : ok w101=true := by decide +kernel
def w102 : ℕ := dense% "work/w102.vec"
theorem ok_w102 : ok w102=true := by decide +kernel
def w103 : ℕ := dense% "work/w103.vec"
theorem ok_w103 : ok w103=true := by decide +kernel
def w104 : ℕ := dense% "work/w104.vec"
theorem ok_w104 : ok w104=true := by decide +kernel
def w105 : ℕ := dense% "work/w105.vec"
theorem ok_w105 : ok w105=true := by decide +kernel
def w106 : ℕ := dense% "work/w106.vec"
theorem ok_w106 : ok w106=true := by decide +kernel
def w107 : ℕ := dense% "work/w107.vec"
theorem ok_w107 : ok w107=true := by decide +kernel
def w108 : ℕ := dense% "work/w108.vec"
theorem ok_w108 : ok w108=true := by decide +kernel
def w109 : ℕ := dense% "work/w109.vec"
theorem ok_w109 : ok w109=true := by decide +kernel
def w110 : ℕ := dense% "work/w110.vec"
theorem ok_w110 : ok w110=true := by decide +kernel
def w111 : ℕ := dense% "work/w111.vec"
theorem ok_w111 : ok w111=true := by decide +kernel
def w112 : ℕ := dense% "work/w112.vec"
theorem ok_w112 : ok w112=true := by decide +kernel
def w113 : ℕ := dense% "work/w113.vec"
theorem ok_w113 : ok w113=true := by decide +kernel
def w114 : ℕ := dense% "work/w114.vec"
theorem ok_w114 : ok w114=true := by decide +kernel
def w115 : ℕ := dense% "work/w115.vec"
theorem ok_w115 : ok w115=true := by decide +kernel
def w116 : ℕ := dense% "work/w116.vec"
theorem ok_w116 : ok w116=true := by decide +kernel
def w117 : ℕ := dense% "work/w117.vec"
theorem ok_w117 : ok w117=true := by decide +kernel
def w118 : ℕ := dense% "work/w118.vec"
theorem ok_w118 : ok w118=true := by decide +kernel
def w119 : ℕ := dense% "work/w119.vec"
theorem ok_w119 : ok w119=true := by decide +kernel
def w120 : ℕ := dense% "work/w120.vec"
theorem ok_w120 : ok w120=true := by decide +kernel
def w121 : ℕ := dense% "work/w121.vec"
theorem ok_w121 : ok w121=true := by decide +kernel
def w122 : ℕ := dense% "work/w122.vec"
theorem ok_w122 : ok w122=true := by decide +kernel
def w123 : ℕ := dense% "work/w123.vec"
theorem ok_w123 : ok w123=true := by decide +kernel
def w124 : ℕ := dense% "work/w124.vec"
theorem ok_w124 : ok w124=true := by decide +kernel
def w125 : ℕ := dense% "work/w125.vec"
theorem ok_w125 : ok w125=true := by decide +kernel
def w126 : ℕ := dense% "work/w126.vec"
theorem ok_w126 : ok w126=true := by decide +kernel
def w127 : ℕ := dense% "work/w127.vec"
theorem ok_w127 : ok w127=true := by decide +kernel
def w128 : ℕ := dense% "work/w128.vec"
theorem ok_w128 : ok w128=true := by decide +kernel
def w129 : ℕ := dense% "work/w129.vec"
theorem ok_w129 : ok w129=true := by decide +kernel
def w130 : ℕ := dense% "work/w130.vec"
theorem ok_w130 : ok w130=true := by decide +kernel
def w131 : ℕ := dense% "work/w131.vec"
theorem ok_w131 : ok w131=true := by decide +kernel
def w132 : ℕ := dense% "work/w132.vec"
theorem ok_w132 : ok w132=true := by decide +kernel
def w133 : ℕ := dense% "work/w133.vec"
theorem ok_w133 : ok w133=true := by decide +kernel
def w134 : ℕ := dense% "work/w134.vec"
theorem ok_w134 : ok w134=true := by decide +kernel
def w135 : ℕ := dense% "work/w135.vec"
theorem ok_w135 : ok w135=true := by decide +kernel
def w136 : ℕ := dense% "work/w136.vec"
theorem ok_w136 : ok w136=true := by decide +kernel
def w137 : ℕ := dense% "work/w137.vec"
theorem ok_w137 : ok w137=true := by decide +kernel
def w138 : ℕ := dense% "work/w138.vec"
theorem ok_w138 : ok w138=true := by decide +kernel
def w139 : ℕ := dense% "work/w139.vec"
theorem ok_w139 : ok w139=true := by decide +kernel
def w140 : ℕ := dense% "work/w140.vec"
theorem ok_w140 : ok w140=true := by decide +kernel
def w141 : ℕ := dense% "work/w141.vec"
theorem ok_w141 : ok w141=true := by decide +kernel
def w142 : ℕ := dense% "work/w142.vec"
theorem ok_w142 : ok w142=true := by decide +kernel
def w143 : ℕ := dense% "work/w143.vec"
theorem ok_w143 : ok w143=true := by decide +kernel
def w144 : ℕ := dense% "work/w144.vec"
theorem ok_w144 : ok w144=true := by decide +kernel
def w145 : ℕ := dense% "work/w145.vec"
theorem ok_w145 : ok w145=true := by decide +kernel
theorem link0 : test (mass H5*300000+12*300000) (pack H5*modulus+12*baseRow)=true := by decide +kernel
theorem link1 : test (156000000+300000*300000+12*300000) (((pack H0)*w7)+w8*modulus+12*right0)=true := by decide +kernel
theorem link2 : test (187200000+300000*300000+12*300000) (((pack H1)*w9)+w10*modulus+12*right1)=true := by decide +kernel
theorem link3 : test (167700000+300000*300000+12*300000) (((pack H2)*w11)+w12*modulus+12*right2)=true := by decide +kernel
theorem link4 : test (175500000+300000*300000+12*300000) (((pack H3)*w13)+w14*modulus+12*right3)=true := by decide +kernel
theorem link5 : test (140400000+300000*300000+12*300000) (((pack H4)*w15)+w16*modulus+12*right4)=true := by decide +kernel
theorem link6 : congrTest 79800007 (7*(((0+(1*(1+(2*w7))))+((12*(3*w7))*1))+(12*0))) modulus w17 w18=true := by decide +kernel
theorem link7 : congrTest 90000000000 (w7*w7) modulus w19 w20=true := by decide +kernel
theorem link8 : congrTest 52920088200014 (7*((((0+(1*((B+1)+(3*w20))))+((12*(3*w7))*(1+(2*w7))))+((3*w20)*1))+(12*(0+(w18*w18))))) modulus w21 w22=true := by decide +kernel
theorem link9 : congrTest 90000000000 (w7*w20) modulus w23 w24=true := by decide +kernel
theorem link10 : congrTest 86940184800000 (7*(((((0+(1*w9))+((12*(3*w7))*((B+1)+(3*w20))))+((3*w20)*(1+(2*w7))))+((12*w24)*1))+(12*((0+(w18*w22))+(w22*w18))))) modulus w25 w26=true := by decide +kernel
theorem link11 : congrTest 66150039900000 (7*(((((0+(1*w11))+((12*(3*w7))*w9))+((3*w20)*((B+1)+(3*w20))))+((12*w24)*(1+(2*w7))))+(12*(((0+(w18*w26))+(w22*w22))+(w26*w18))))) modulus w27 w28=true := by decide +kernel
theorem link12 : congrTest 77490052500000 (7*(((((0+(1*w13))+((12*(3*w7))*w11))+((3*w20)*w9))+((12*w24)*((B+1)+(3*w20))))+(12*((((0+(w18*w28))+(w22*w26))+(w26*w22))+(w28*w18))))) modulus w29 w30=true := by decide +kernel
theorem link13 : congrTest 69930002100000 (7*(((((0+((12*(3*w7))*w13))+((3*w20)*w11))+((12*w24)*w9))+w15)+(12*(((((0+(w18*w30))+(w22*w28))+(w26*w26))+(w28*w22))+(w30*w18))))) modulus w31 w32=true := by decide +kernel
theorem link14 : congrTest 54810000000000 (7*(((0+((3*w20)*w13))+((12*w24)*w11))+(12*((((((0+(w18*w32))+(w22*w30))+(w26*w28))+(w28*w26))+(w30*w22))+(w32*w18))))) modulus w33 w34=true := by decide +kernel
theorem link15 : congrTest 60480000000000 (7*((0+((12*w24)*w13))+(12*(((((((0+(w18*w34))+(w22*w32))+(w26*w30))+(w28*w28))+(w30*w26))+(w32*w22))+(w34*w18))))) modulus w35 w36=true := by decide +kernel
theorem link16 : congrTest 60480000000000 (7*(0+(12*((((((((0+(w18*w36))+(w22*w34))+(w26*w32))+(w28*w30))+(w30*w28))+(w32*w26))+(w34*w22))+(w36*w18))))) modulus w37 w38=true := by decide +kernel
theorem link17 : congrTest 68040000000000 (7*(0+(12*(((((((((0+(w18*w38))+(w22*w36))+(w26*w34))+(w28*w32))+(w30*w30))+(w32*w28))+(w34*w26))+(w36*w22))+(w38*w18))))) modulus w39 w40=true := by decide +kernel
theorem link18 : congrTest 75600000000000 (7*(0+(12*((((((((((0+(w18*w40))+(w22*w38))+(w26*w36))+(w28*w34))+(w30*w32))+(w32*w30))+(w34*w28))+(w36*w26))+(w38*w22))+(w40*w18))))) modulus w41 w42=true := by decide +kernel
theorem link19 : congrTest 83160000000000 (7*(0+(12*(((((((((((0+(w18*w42))+(w22*w40))+(w26*w38))+(w28*w36))+(w30*w34))+(w32*w32))+(w34*w30))+(w36*w28))+(w38*w26))+(w40*w22))+(w42*w18))))) modulus w43 w44=true := by decide +kernel
theorem link20 : congrTest 90000000000 (w20*w20) modulus w45 w46=true := by decide +kernel
theorem link21 : congrTest 90000000000 (w20*w24) modulus w47 w48=true := by decide +kernel
theorem link22 : congrTest 90000000000 (w24*w24) modulus w49 w50=true := by decide +kernel
theorem link23 : congrTest 90000000000 (w24*w46) modulus w51 w52=true := by decide +kernel
theorem link24 : congrTest 90000000000 (w46*w46) modulus w53 w54=true := by decide +kernel
theorem link25 : congrTest 90000000000 (w46*w48) modulus w55 w56=true := by decide +kernel
theorem link26 : congrTest 90000000000 (w48*w48) modulus w57 w58=true := by decide +kernel
theorem link27 : congrTest 90000000000 (w48*w50) modulus w59 w60=true := by decide +kernel
theorem link28 : congrTest 90000000000 (w50*w50) modulus w61 w62=true := by decide +kernel
theorem link29 : congrTest 90000000000 (w50*w52) modulus w63 w64=true := by decide +kernel
theorem link30 : congrTest 90720025200000 (7*(((12*w64)*(0+(1*1)))+(12*((((((((((((0+(w18*w44))+(w22*w42))+(w26*w40))+(w28*w38))+(w30*w36))+(w32*w34))+(w34*w32))+(w36*w30))+(w38*w28))+(w40*w26))+(w42*w22))+(w44*w18))))) modulus w65 w66=true := by decide +kernel
theorem link31 : congrTest 385560025200000 (7*(((12*w64)*((0+(1*(1+(2*w7))))+((12*(3*w7))*1)))+(12*(((((((((((((0+(w18*w66))+(w22*w44))+(w26*w42))+(w28*w40))+(w30*w38))+(w32*w36))+(w34*w34))+(w36*w32))+(w38*w30))+(w40*w28))+(w42*w26))+(w44*w22))+(w66*w18))))) modulus w67 w68=true := by decide +kernel
theorem link32 : congrTest 3600000 (12*w64) modulus w17 w69=true := by decide +kernel
theorem link33 : congrTest 6480012600002 (((0+(1*((B+1)+(3*w20))))+((12*(3*w7))*(1+(2*w7))))+((3*w20)*1)) modulus w70 w71=true := by decide +kernel
theorem link34 : congrTest 106470000000000 (7*((w69*w71)+(12*((((((((((((((0+(w18*w68))+(w22*w66))+(w26*w44))+(w28*w42))+(w30*w40))+(w32*w38))+(w34*w36))+(w36*w34))+(w38*w32))+(w40*w30))+(w42*w28))+(w44*w26))+(w66*w22))+(w68*w18))))) modulus w72 w73=true := by decide +kernel
theorem link35 : congrTest 3600000 (12*w64) modulus w17 w69=true := by decide +kernel
theorem link36 : congrTest 10260026400000 ((((0+(1*w9))+((12*(3*w7))*((B+1)+(3*w20))))+((3*w20)*(1+(2*w7))))+((12*w24)*1)) modulus w74 w75=true := by decide +kernel
theorem link37 : congrTest 114030000000000 (7*((w69*w75)+(12*(((((((((((((((0+(w18*w73))+(w22*w68))+(w26*w66))+(w28*w44))+(w30*w42))+(w32*w40))+(w34*w38))+(w36*w36))+(w38*w34))+(w40*w32))+(w42*w30))+(w44*w28))+(w66*w26))+(w68*w22))+(w73*w18))))) modulus w76 w77=true := by decide +kernel
theorem link38 : congrTest 2100000 (7*(w18+(12*0))) modulus w17 w78=true := by decide +kernel
theorem link39 : congrTest 7560002100000 (7*(w22+(12*(0+(w78*w78))))) modulus w79 w80=true := by decide +kernel
theorem link40 : congrTest 15120002100000 (7*(w26+(12*((0+(w78*w80))+(w80*w78))))) modulus w81 w82=true := by decide +kernel
theorem link41 : congrTest 22680002100000 (7*(w28+(12*(((0+(w78*w82))+(w80*w80))+(w82*w78))))) modulus w83 w84=true := by decide +kernel
theorem link42 : congrTest 30240002100000 (7*(w30+(12*((((0+(w78*w84))+(w80*w82))+(w82*w80))+(w84*w78))))) modulus w85 w86=true := by decide +kernel
theorem link43 : congrTest 37800002100000 (7*(w32+(12*(((((0+(w78*w86))+(w80*w84))+(w82*w82))+(w84*w80))+(w86*w78))))) modulus w87 w88=true := by decide +kernel
theorem link44 : congrTest 45360002100000 (7*(w34+(12*((((((0+(w78*w88))+(w80*w86))+(w82*w84))+(w84*w82))+(w86*w80))+(w88*w78))))) modulus w89 w90=true := by decide +kernel
theorem link45 : congrTest 52920002100000 (7*(w36+(12*(((((((0+(w78*w90))+(w80*w88))+(w82*w86))+(w84*w84))+(w86*w82))+(w88*w80))+(w90*w78))))) modulus w91 w92=true := by decide +kernel
theorem link46 : congrTest 3600000 (12*w64) modulus w17 w69=true := by decide +kernel
theorem link47 : congrTest 1350000000000 ((0+((3*w20)*w13))+((12*w24)*w11)) modulus w93 w94=true := by decide +kernel
theorem link48 : congrTest 2250000000000 (((((((((((((((0+(w28*w77))+(w30*w73))+(w32*w68))+(w34*w66))+(w36*w44))+(w38*w42))+(w40*w40))+(w42*w38))+(w44*w36))+(w66*w34))+(w68*w32))+(w73*w30))+(w77*w28))+(12*(w69*w94)))+(12*0)) modulus w95 w96=true := by decide +kernel
theorem link49 : congrTest 3600000 (12*w64) modulus w17 w69=true := by decide +kernel
theorem link50 : congrTest 1080000000000 (0+((12*w24)*w13)) modulus w97 w98=true := by decide +kernel
theorem link51 : congrTest 3240000000000 ((((((((((((((0+(w30*w77))+(w32*w73))+(w34*w68))+(w36*w66))+(w38*w44))+(w40*w42))+(w42*w40))+(w44*w38))+(w66*w36))+(w68*w34))+(w73*w32))+(w77*w30))+(12*(w69*w98)))+(12*(0+(w78*w96)))) modulus w99 w100=true := by decide +kernel
theorem link52 : congrTest 3150000000000 (((((((((((((0+(w32*w77))+(w34*w73))+(w36*w68))+(w38*w66))+(w40*w44))+(w42*w42))+(w44*w40))+(w66*w38))+(w68*w36))+(w73*w34))+(w77*w32))+(12*0))+(12*((0+(w78*w100))+(w80*w96)))) modulus w101 w102=true := by decide +kernel
theorem link53 : congrTest 4140000000000 ((((((((((((0+(w34*w77))+(w36*w73))+(w38*w68))+(w40*w66))+(w42*w44))+(w44*w42))+(w66*w40))+(w68*w38))+(w73*w36))+(w77*w34))+(12*0))+(12*(((0+(w78*w102))+(w80*w100))+(w82*w96)))) modulus w103 w104=true := by decide +kernel
theorem link54 : congrTest 630004200000 ((((((((((0+(1*w92))+(w78*w90))+(w80*w88))+(w82*w86))+(w84*w84))+(w86*w82))+(w88*w80))+(w90*w78))+(w92*1))+(12*w36)) modulus w105 w17=true := by decide +kernel
theorem link55 : congrTest 1710003600000 (((((((((0+(w80*w92))+(w82*w90))+(w84*w88))+(w86*w86))+(w88*w84))+(w90*w82))+(w92*w80))+(12*w40))+(12*(w17*w80))) modulus w106 w107=true := by decide +kernel
theorem link56 : congrTest 5130000000000 ((((((((((0+(w36*w77))+(w38*w73))+(w40*w68))+(w42*w66))+(w44*w44))+(w66*w42))+(w68*w40))+(w73*w38))+(w77*w36))+(12*((((0+(w78*w104))+(w80*w102))+(w82*w100))+(w84*w96)))) modulus w108 w109=true := by decide +kernel
theorem link57 : congrTest 144720000000000 (12*(2*(((((((((0+(w40*w77))+(w42*w73))+(w44*w68))+(w66*w66))+(w68*w44))+(w73*w42))+(w77*w40))+(12*((((0+(w82*w104))+(w84*w102))+(w86*w100))+(w88*w96))))+(12*(w109*w80))))) modulus w110 w111=true := by decide +kernel
theorem link58 : congrTest 90000000000 (0+(w96*w96)) modulus w112 w113=true := by decide +kernel
theorem link59 : congrTest 1350000000000 ((((0+(w96*w102))+(w100*w100))+(w102*w96))+(12*(w113*w80))) modulus w114 w115=true := by decide +kernel
theorem link60 : congrTest 630004200000 ((((((((((0+(1*w92))+(w78*w90))+(w80*w88))+(w82*w86))+(w84*w84))+(w86*w82))+(w88*w80))+(w90*w78))+(w92*1))+(12*w36)) modulus w105 w17=true := by decide +kernel
theorem link61 : congrTest 1620003600000 ((((((((0+(w82*w92))+(w84*w90))+(w86*w88))+(w88*w86))+(w90*w84))+(w92*w82))+(12*w42))+(12*(w17*w82))) modulus w116 w117=true := by decide +kernel
theorem link62 : congrTest 5130000000000 ((((((((((0+(w36*w77))+(w38*w73))+(w40*w68))+(w42*w66))+(w44*w44))+(w66*w42))+(w68*w40))+(w73*w38))+(w77*w36))+(12*((((0+(w78*w104))+(w80*w102))+(w82*w100))+(w84*w96)))) modulus w108 w109=true := by decide +kernel
theorem link63 : congrTest 142560000000000 (12*(2*((((((((0+(w42*w77))+(w44*w73))+(w66*w68))+(w68*w66))+(w73*w44))+(w77*w42))+(12*((((0+(w84*w104))+(w86*w102))+(w88*w100))+(w90*w96))))+(12*(w109*w82))))) modulus w118 w119=true := by decide +kernel
theorem link64 : congrTest 90000000000 (0+(w96*w96)) modulus w112 w113=true := by decide +kernel
theorem link65 : congrTest 1440000000000 (((((0+(w96*w104))+(w100*w102))+(w102*w100))+(w104*w96))+(12*(w113*w82))) modulus w120 w121=true := by decide +kernel
theorem link66 : congrTest 630004200000 ((((((((((0+(1*w92))+(w78*w90))+(w80*w88))+(w82*w86))+(w84*w84))+(w86*w82))+(w88*w80))+(w90*w78))+(w92*1))+(12*w36)) modulus w105 w17=true := by decide +kernel
theorem link67 : congrTest 630004200000 ((((((((((0+(1*w92))+(w78*w90))+(w80*w88))+(w82*w86))+(w84*w84))+(w86*w82))+(w88*w80))+(w90*w78))+(w92*1))+(12*w36)) modulus w105 w17=true := by decide +kernel
theorem link68 : congrTest 1530003600000 (((((((0+(w84*w92))+(w86*w90))+(w88*w88))+(w90*w86))+(w92*w84))+(12*w44))+(12*(w17*w84))) modulus w122 w123=true := by decide +kernel
theorem link69 : congrTest 3960007200000 ((2*((((((0+(w86*w92))+(w88*w90))+(w90*w88))+(w92*w86))+(12*w66))+(12*(w17*w86))))+(12*(w78*w123))) modulus w124 w125=true := by decide +kernel
theorem link70 : congrTest 5130000000000 ((((((((((0+(w36*w77))+(w38*w73))+(w40*w68))+(w42*w66))+(w44*w44))+(w66*w42))+(w68*w40))+(w73*w38))+(w77*w36))+(12*((((0+(w78*w104))+(w80*w102))+(w82*w100))+(w84*w96)))) modulus w108 w109=true := by decide +kernel
theorem link71 : congrTest 5130000000000 ((((((((((0+(w36*w77))+(w38*w73))+(w40*w68))+(w42*w66))+(w44*w44))+(w66*w42))+(w68*w40))+(w73*w38))+(w77*w36))+(12*((((0+(w78*w104))+(w80*w102))+(w82*w100))+(w84*w96)))) modulus w108 w109=true := by decide +kernel
theorem link72 : congrTest 5850000000000 (((((((0+(w44*w77))+(w66*w73))+(w68*w68))+(w73*w66))+(w77*w44))+(12*((((0+(w86*w104))+(w88*w102))+(w90*w100))+(w92*w96))))+(12*(w109*w84))) modulus w126 w127=true := by decide +kernel
theorem link73 : congrTest 250560000000000 (12*(2*((2*((((((0+(w66*w77))+(w68*w73))+(w73*w68))+(w77*w66))+(12*(((0+(w88*w104))+(w90*w102))+(w92*w100))))+(12*(w109*w86))))+(12*(w78*w127))))) modulus w128 w129=true := by decide +kernel
theorem link74 : congrTest 90000000000 (0+(w96*w96)) modulus w112 w113=true := by decide +kernel
theorem link75 : congrTest 90000000000 (0+(w96*w96)) modulus w112 w113=true := by decide +kernel
theorem link76 : congrTest 1350000000000 ((((0+(w100*w104))+(w102*w102))+(w104*w100))+(12*(w113*w84))) modulus w130 w131=true := by decide +kernel
theorem link77 : congrTest 3600000000000 ((2*(((0+(w102*w104))+(w104*w102))+(12*(w113*w86))))+(12*(w78*w131))) modulus w132 w133=true := by decide +kernel
theorem link78 : test (270000000000+300000*300000+12*300000) ((((w134*w107)+(w135*w117))+(w136*w125))+w137*modulus+12*w15)=true := by decide +kernel
theorem link79 : test (270000000000+300000*300000+12*0) ((((w134*w111)+(w135*w119))+(w136*w129))+w138*modulus+12*0)=true := by decide +kernel
theorem link80 : test (270000000000+300000*300000+12*0) ((((w134*w115)+(w135*w121))+(w136*w133))+w139*modulus+12*0)=true := by decide +kernel
theorem link81 : test (270000000000+300000*300000+12*0) ((((w140*w107)+(w141*w117))+(w142*w125))+w143*modulus+12*0)=true := by decide +kernel
theorem link82 : test (270000000000+300000*300000+12*0) ((((w140*w111)+(w141*w119))+(w142*w129))+w144*modulus+12*0)=true := by decide +kernel
theorem link83 : test (270000000000+300000*300000+12*300000) ((((w140*w115)+(w141*w121))+(w142*w133))+w145*modulus+12*w15)=true := by decide +kernel
end MF01.Fibre.Uni
