import System176
import Sparse
namespace MF01.Fibre
set_option maxHeartbeats 15000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
variable {F : Type*} [Field F]
structure CornerTable where
  s1 : Cell
  s2 : Cell
  s3 : Cell
  s4 : Cell
  s5 : Cell
  s6 : Cell
  s7 : Cell
  s8 : Cell
  s9 : Cell
  s10 : Cell
  s11 : Cell
  s12 : Cell
  s13 : Cell
  s14 : Cell
  s15 : Cell
  s16 : Cell
  b1 : Cell
  b2 : Cell
  b3 : Cell
  b4 : Cell
  b5 : Cell
  b6 : Cell
  b7 : Cell
  b8 : Cell
  l0 : Cell
  l1 : Cell
  l2 : Cell
  l3 : Cell
  j9 : Cell
  g18 : Cell
  g17 : Cell
  g19 : Cell
  k21 : Cell
  k25 : Cell
  m0 : Cell
  m1 : Cell
  m2 : Cell
  m3 : Cell
  m4 : Cell
  m5 : Cell
  m6 : Cell
  m7 : Cell
  m8 : Cell
  m9 : Cell
  m10 : Cell
  m11 : Cell
  m12 : Cell
  m13 : Cell
  m14 : Cell
  m15 : Cell
  m16 : Cell
  m17 : Cell
  m18 : Cell
  m19 : Cell
  m20 : Cell
  m21 : Cell
  m22 : Cell
  m23 : Cell
structure CornerAudit (T : ℕ) (q : CornerTable) : Prop where
  as1 : safe q.s1=true
  as2 : safe q.s2=true
  as3 : safe q.s3=true
  as4 : safe q.s4=true
  as5 : safe q.s5=true
  as6 : safe q.s6=true
  as7 : safe q.s7=true
  as8 : safe q.s8=true
  as9 : safe q.s9=true
  as10 : safe q.s10=true
  as11 : safe q.s11=true
  as12 : safe q.s12=true
  as13 : safe q.s13=true
  as14 : safe q.s14=true
  as15 : safe q.s15=true
  as16 : safe q.s16=true
  ab1 : safe q.b1=true
  ab2 : safe q.b2=true
  ab3 : safe q.b3=true
  ab4 : safe q.b4=true
  ab5 : safe q.b5=true
  ab6 : safe q.b6=true
  ab7 : safe q.b7=true
  ab8 : safe q.b8=true
  al0 : safe q.l0=true
  al1 : safe q.l1=true
  al2 : safe q.l2=true
  al3 : safe q.l3=true
  aj9 : safe q.j9=true
  ag18 : safe q.g18=true
  ag17 : safe q.g17=true
  ag19 : safe q.g19=true
  ak21 : safe q.k21=true
  ak25 : safe q.k25=true
  am0 : safe q.m0=true
  am1 : safe q.m1=true
  am2 : safe q.m2=true
  am3 : safe q.m3=true
  am4 : safe q.m4=true
  am5 : safe q.m5=true
  am6 : safe q.m6=true
  am7 : safe q.m7=true
  am8 : safe q.m8=true
  am9 : safe q.m9=true
  am10 : safe q.m10=true
  am11 : safe q.m11=true
  am12 : safe q.m12=true
  am13 : safe q.m13=true
  am14 : safe q.m14=true
  am15 : safe q.m15=true
  am16 : safe q.m16=true
  am17 : safe q.m17=true
  am18 : safe q.m18=true
  am19 : safe q.m19=true
  am20 : safe q.m20=true
  am21 : safe q.m21=true
  am22 : safe q.m22=true
  am23 : safe q.m23=true
  rs1 : check 216600 (add (mul (atom 7 zero) (add (add (add (atom 0 zero) (mul (atom 1 zero) (add (atom 1 zero) (mul (atom 2 zero) (atom 12 zero))))) (mul (mul (atom 12 zero) (mul (atom 3 zero) (atom 12 zero))) (atom 1 zero))) (mul (atom 12 zero) (atom 0 zero)))) (mul (atom 12 zero) q.s1))=true
  rs2 : check 216600 (add (mul (atom 7 zero) (add (add (add (add (atom 0 zero) (mul (atom 1 zero) (add (atom T zero) (mul (atom 3 zero) (atom 1 zero))))) (mul (mul (atom 12 zero) (mul (atom 3 zero) (atom 12 zero))) (add (atom 1 zero) (mul (atom 2 zero) (atom 12 zero))))) (mul (mul (atom 3 zero) (atom 1 zero)) (atom 1 zero))) (mul (atom 12 zero) (add (atom 0 zero) (mul q.s1 q.s1))))) (mul (atom 12 zero) q.s2))=true
  rs3 : check 216600 (add (mul (atom 7 zero) (add (add (add (add (add (atom 0 zero) (mul (atom 1 zero) (atom 1 ⟨0,1,0,0,0⟩))) (mul (mul (atom 12 zero) (mul (atom 3 zero) (atom 12 zero))) (add (atom T zero) (mul (atom 3 zero) (atom 1 zero))))) (mul (mul (atom 3 zero) (atom 1 zero)) (add (atom 1 zero) (mul (atom 2 zero) (atom 12 zero))))) (mul (mul (atom 12 zero) (atom 12 zero)) (atom 1 zero))) (mul (atom 12 zero) (add (add (atom 0 zero) (mul q.s1 q.s2)) (mul q.s2 q.s1))))) (mul (atom 12 zero) q.s3))=true
  rs4 : check 216600 (add (mul (atom 7 zero) (add (add (add (add (add (atom 0 zero) (mul (atom 1 zero) (atom 1 ⟨0,0,1,0,0⟩))) (mul (mul (atom 12 zero) (mul (atom 3 zero) (atom 12 zero))) (atom 1 ⟨0,1,0,0,0⟩))) (mul (mul (atom 3 zero) (atom 1 zero)) (add (atom T zero) (mul (atom 3 zero) (atom 1 zero))))) (mul (mul (atom 12 zero) (atom 12 zero)) (add (atom 1 zero) (mul (atom 2 zero) (atom 12 zero))))) (mul (atom 12 zero) (add (add (add (atom 0 zero) (mul q.s1 q.s3)) (mul q.s2 q.s2)) (mul q.s3 q.s1))))) (mul (atom 12 zero) q.s4))=true
  rs5 : check 216600 (add (mul (atom 7 zero) (add (add (add (add (add (atom 0 zero) (mul (atom 1 zero) (atom 1 ⟨0,0,0,1,0⟩))) (mul (mul (atom 12 zero) (mul (atom 3 zero) (atom 12 zero))) (atom 1 ⟨0,0,1,0,0⟩))) (mul (mul (atom 3 zero) (atom 1 zero)) (atom 1 ⟨0,1,0,0,0⟩))) (mul (mul (atom 12 zero) (atom 12 zero)) (add (atom T zero) (mul (atom 3 zero) (atom 1 zero))))) (mul (atom 12 zero) (add (add (add (add (atom 0 zero) (mul q.s1 q.s4)) (mul q.s2 q.s3)) (mul q.s3 q.s2)) (mul q.s4 q.s1))))) (mul (atom 12 zero) q.s5))=true
  rs6 : check 433200 (add (mul (atom 7 zero) (add (add (add (add (add (atom 0 zero) (mul (mul (atom 12 zero) (mul (atom 3 zero) (atom 12 zero))) (atom 1 ⟨0,0,0,1,0⟩))) (mul (mul (atom 3 zero) (atom 1 zero)) (atom 1 ⟨0,0,1,0,0⟩))) (mul (mul (atom 12 zero) (atom 12 zero)) (atom 1 ⟨0,1,0,0,0⟩))) (atom 1 ⟨0,0,0,0,1⟩)) (mul (atom 12 zero) (add (add (add (add (add (atom 0 zero) (mul q.s1 q.s5)) (mul q.s2 q.s4)) (mul q.s3 q.s3)) (mul q.s4 q.s2)) (mul q.s5 q.s1))))) (mul (atom 12 zero) q.s6))=true
  rs7 : check 433200 (add (mul (atom 7 zero) (add (add (add (atom 0 zero) (mul (mul (atom 3 zero) (atom 1 zero)) (atom 1 ⟨0,0,0,1,0⟩))) (mul (mul (atom 12 zero) (atom 12 zero)) (atom 1 ⟨0,0,1,0,0⟩))) (mul (atom 12 zero) (add (add (add (add (add (add (atom 0 zero) (mul q.s1 q.s6)) (mul q.s2 q.s5)) (mul q.s3 q.s4)) (mul q.s4 q.s3)) (mul q.s5 q.s2)) (mul q.s6 q.s1))))) (mul (atom 12 zero) q.s7))=true
  rs8 : check 433200 (add (mul (atom 7 zero) (add (add (atom 0 zero) (mul (mul (atom 12 zero) (atom 12 zero)) (atom 1 ⟨0,0,0,1,0⟩))) (mul (atom 12 zero) (add (add (add (add (add (add (add (atom 0 zero) (mul q.s1 q.s7)) (mul q.s2 q.s6)) (mul q.s3 q.s5)) (mul q.s4 q.s4)) (mul q.s5 q.s3)) (mul q.s6 q.s2)) (mul q.s7 q.s1))))) (mul (atom 12 zero) q.s8))=true
  rs9 : check 433200 (add (mul (atom 7 zero) (add (atom 0 zero) (mul (atom 12 zero) (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s1 q.s8)) (mul q.s2 q.s7)) (mul q.s3 q.s6)) (mul q.s4 q.s5)) (mul q.s5 q.s4)) (mul q.s6 q.s3)) (mul q.s7 q.s2)) (mul q.s8 q.s1))))) (mul (atom 12 zero) q.s9))=true
  rs10 : check 433200 (add (mul (atom 7 zero) (add (atom 0 zero) (mul (atom 12 zero) (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s1 q.s9)) (mul q.s2 q.s8)) (mul q.s3 q.s7)) (mul q.s4 q.s6)) (mul q.s5 q.s5)) (mul q.s6 q.s4)) (mul q.s7 q.s3)) (mul q.s8 q.s2)) (mul q.s9 q.s1))))) (mul (atom 12 zero) q.s10))=true
  rs11 : check 433200 (add (mul (atom 7 zero) (add (atom 0 zero) (mul (atom 12 zero) (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s1 q.s10)) (mul q.s2 q.s9)) (mul q.s3 q.s8)) (mul q.s4 q.s7)) (mul q.s5 q.s6)) (mul q.s6 q.s5)) (mul q.s7 q.s4)) (mul q.s8 q.s3)) (mul q.s9 q.s2)) (mul q.s10 q.s1))))) (mul (atom 12 zero) q.s11))=true
  rs12 : check 649800 (add (mul (atom 7 zero) (add (atom 0 zero) (mul (atom 12 zero) (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s1 q.s11)) (mul q.s2 q.s10)) (mul q.s3 q.s9)) (mul q.s4 q.s8)) (mul q.s5 q.s7)) (mul q.s6 q.s6)) (mul q.s7 q.s5)) (mul q.s8 q.s4)) (mul q.s9 q.s3)) (mul q.s10 q.s2)) (mul q.s11 q.s1))))) (mul (atom 12 zero) q.s12))=true
  rs13 : check 649800 (add (mul (atom 7 zero) (add (mul (mul (atom 12 zero) (atom 12 zero)) (add (atom 0 zero) (mul (atom 1 zero) (atom 1 zero)))) (mul (atom 12 zero) (add (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s1 q.s12)) (mul q.s2 q.s11)) (mul q.s3 q.s10)) (mul q.s4 q.s9)) (mul q.s5 q.s8)) (mul q.s6 q.s7)) (mul q.s7 q.s6)) (mul q.s8 q.s5)) (mul q.s9 q.s4)) (mul q.s10 q.s3)) (mul q.s11 q.s2)) (mul q.s12 q.s1))))) (mul (atom 12 zero) q.s13))=true
  rs14 : check 649800 (add (mul (atom 7 zero) (add (mul (mul (atom 12 zero) (atom 12 zero)) (add (add (atom 0 zero) (mul (atom 1 zero) (add (atom 1 zero) (mul (atom 2 zero) (atom 12 zero))))) (mul (mul (atom 12 zero) (mul (atom 3 zero) (atom 12 zero))) (atom 1 zero)))) (mul (atom 12 zero) (add (add (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s1 q.s13)) (mul q.s2 q.s12)) (mul q.s3 q.s11)) (mul q.s4 q.s10)) (mul q.s5 q.s9)) (mul q.s6 q.s8)) (mul q.s7 q.s7)) (mul q.s8 q.s6)) (mul q.s9 q.s5)) (mul q.s10 q.s4)) (mul q.s11 q.s3)) (mul q.s12 q.s2)) (mul q.s13 q.s1))))) (mul (atom 12 zero) q.s14))=true
  rs15 : check 649800 (add (mul (atom 7 zero) (add (mul (mul (atom 12 zero) (atom 12 zero)) (add (add (add (atom 0 zero) (mul (atom 1 zero) (add (atom T zero) (mul (atom 3 zero) (atom 1 zero))))) (mul (mul (atom 12 zero) (mul (atom 3 zero) (atom 12 zero))) (add (atom 1 zero) (mul (atom 2 zero) (atom 12 zero))))) (mul (mul (atom 3 zero) (atom 1 zero)) (atom 1 zero)))) (mul (atom 12 zero) (add (add (add (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s1 q.s14)) (mul q.s2 q.s13)) (mul q.s3 q.s12)) (mul q.s4 q.s11)) (mul q.s5 q.s10)) (mul q.s6 q.s9)) (mul q.s7 q.s8)) (mul q.s8 q.s7)) (mul q.s9 q.s6)) (mul q.s10 q.s5)) (mul q.s11 q.s4)) (mul q.s12 q.s3)) (mul q.s13 q.s2)) (mul q.s14 q.s1))))) (mul (atom 12 zero) q.s15))=true
  rs16 : check 649800 (add (mul (atom 7 zero) (add (mul (mul (atom 12 zero) (atom 12 zero)) (add (add (add (add (atom 0 zero) (mul (atom 1 zero) (atom 1 ⟨0,1,0,0,0⟩))) (mul (mul (atom 12 zero) (mul (atom 3 zero) (atom 12 zero))) (add (atom T zero) (mul (atom 3 zero) (atom 1 zero))))) (mul (mul (atom 3 zero) (atom 1 zero)) (add (atom 1 zero) (mul (atom 2 zero) (atom 12 zero))))) (mul (mul (atom 12 zero) (atom 12 zero)) (atom 1 zero)))) (mul (atom 12 zero) (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s1 q.s15)) (mul q.s2 q.s14)) (mul q.s3 q.s13)) (mul q.s4 q.s12)) (mul q.s5 q.s11)) (mul q.s6 q.s10)) (mul q.s7 q.s9)) (mul q.s8 q.s8)) (mul q.s9 q.s7)) (mul q.s10 q.s6)) (mul q.s11 q.s5)) (mul q.s12 q.s4)) (mul q.s13 q.s3)) (mul q.s14 q.s2)) (mul q.s15 q.s1))))) (mul (atom 12 zero) q.s16))=true
  rb1 : check 216600 (add (mul (atom 7 zero) (add q.s1 (mul (atom 12 zero) (atom 0 zero)))) (mul (atom 12 zero) q.b1))=true
  rb2 : check 216600 (add (mul (atom 7 zero) (add q.s2 (mul (atom 12 zero) (add (atom 0 zero) (mul q.b1 q.b1))))) (mul (atom 12 zero) q.b2))=true
  rb3 : check 216600 (add (mul (atom 7 zero) (add q.s3 (mul (atom 12 zero) (add (add (atom 0 zero) (mul q.b1 q.b2)) (mul q.b2 q.b1))))) (mul (atom 12 zero) q.b3))=true
  rb4 : check 216600 (add (mul (atom 7 zero) (add q.s4 (mul (atom 12 zero) (add (add (add (atom 0 zero) (mul q.b1 q.b3)) (mul q.b2 q.b2)) (mul q.b3 q.b1))))) (mul (atom 12 zero) q.b4))=true
  rb5 : check 216600 (add (mul (atom 7 zero) (add q.s5 (mul (atom 12 zero) (add (add (add (add (atom 0 zero) (mul q.b1 q.b4)) (mul q.b2 q.b3)) (mul q.b3 q.b2)) (mul q.b4 q.b1))))) (mul (atom 12 zero) q.b5))=true
  rb6 : check 433200 (add (mul (atom 7 zero) (add q.s6 (mul (atom 12 zero) (add (add (add (add (add (atom 0 zero) (mul q.b1 q.b5)) (mul q.b2 q.b4)) (mul q.b3 q.b3)) (mul q.b4 q.b2)) (mul q.b5 q.b1))))) (mul (atom 12 zero) q.b6))=true
  rb7 : check 433200 (add (mul (atom 7 zero) (add q.s7 (mul (atom 12 zero) (add (add (add (add (add (add (atom 0 zero) (mul q.b1 q.b6)) (mul q.b2 q.b5)) (mul q.b3 q.b4)) (mul q.b4 q.b3)) (mul q.b5 q.b2)) (mul q.b6 q.b1))))) (mul (atom 12 zero) q.b7))=true
  rb8 : check 433200 (add (mul (atom 7 zero) (add q.s8 (mul (atom 12 zero) (add (add (add (add (add (add (add (atom 0 zero) (mul q.b1 q.b7)) (mul q.b2 q.b6)) (mul q.b3 q.b5)) (mul q.b4 q.b4)) (mul q.b5 q.b3)) (mul q.b6 q.b2)) (mul q.b7 q.b1))))) (mul (atom 12 zero) q.b8))=true
  rl0 : check 866400 (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s4 q.s16)) (mul q.s5 q.s15)) (mul q.s6 q.s14)) (mul q.s7 q.s13)) (mul q.s8 q.s12)) (mul q.s9 q.s11)) (mul q.s10 q.s10)) (mul q.s11 q.s9)) (mul q.s12 q.s8)) (mul q.s13 q.s7)) (mul q.s14 q.s6)) (mul q.s15 q.s5)) (mul q.s16 q.s4)) (mul (atom 12 zero) (mul (mul (atom 12 zero) (atom 12 zero)) (add (add (atom 0 zero) (mul (mul (atom 3 zero) (atom 1 zero)) (atom 1 ⟨0,0,0,1,0⟩))) (mul (mul (atom 12 zero) (atom 12 zero)) (atom 1 ⟨0,0,1,0,0⟩)))))) (mul (atom 12 zero) (atom 0 zero))) (mul (atom 12 zero) q.l0))=true
  rl1 : check 866400 (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s5 q.s16)) (mul q.s6 q.s15)) (mul q.s7 q.s14)) (mul q.s8 q.s13)) (mul q.s9 q.s12)) (mul q.s10 q.s11)) (mul q.s11 q.s10)) (mul q.s12 q.s9)) (mul q.s13 q.s8)) (mul q.s14 q.s7)) (mul q.s15 q.s6)) (mul q.s16 q.s5)) (mul (atom 12 zero) (mul (mul (atom 12 zero) (atom 12 zero)) (add (atom 0 zero) (mul (mul (atom 12 zero) (atom 12 zero)) (atom 1 ⟨0,0,0,1,0⟩)))))) (mul (atom 12 zero) (add (atom 0 zero) (mul q.b1 q.l0)))) (mul (atom 12 zero) q.l1))=true
  rl2 : check 866400 (add (add (add (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s6 q.s16)) (mul q.s7 q.s15)) (mul q.s8 q.s14)) (mul q.s9 q.s13)) (mul q.s10 q.s12)) (mul q.s11 q.s11)) (mul q.s12 q.s10)) (mul q.s13 q.s9)) (mul q.s14 q.s8)) (mul q.s15 q.s7)) (mul q.s16 q.s6)) (mul (atom 12 zero) (atom 0 zero))) (mul (atom 12 zero) (add (add (atom 0 zero) (mul q.b1 q.l1)) (mul q.b2 q.l0)))) (mul (atom 12 zero) q.l2))=true
  rl3 : check 866400 (add (add (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s7 q.s16)) (mul q.s8 q.s15)) (mul q.s9 q.s14)) (mul q.s10 q.s13)) (mul q.s11 q.s12)) (mul q.s12 q.s11)) (mul q.s13 q.s10)) (mul q.s14 q.s9)) (mul q.s15 q.s8)) (mul q.s16 q.s7)) (mul (atom 12 zero) (atom 0 zero))) (mul (atom 12 zero) (add (add (add (atom 0 zero) (mul q.b1 q.l2)) (mul q.b2 q.l1)) (mul q.b3 q.l0)))) (mul (atom 12 zero) q.l3))=true
  rj9 : check 433200 (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.b1 q.b8)) (mul q.b2 q.b7)) (mul q.b3 q.b6)) (mul q.b4 q.b5)) (mul q.b5 q.b4)) (mul q.b6 q.b3)) (mul q.b7 q.b2)) (mul q.b8 q.b1)) (mul (atom 12 zero) q.s9)) (mul (atom 12 zero) q.j9))=true
  rg18 : check 866400 (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s2 q.s16)) (mul q.s3 q.s15)) (mul q.s4 q.s14)) (mul q.s5 q.s13)) (mul q.s6 q.s12)) (mul q.s7 q.s11)) (mul q.s8 q.s10)) (mul q.s9 q.s9)) (mul q.s10 q.s8)) (mul q.s11 q.s7)) (mul q.s12 q.s6)) (mul q.s13 q.s5)) (mul q.s14 q.s4)) (mul q.s15 q.s3)) (mul q.s16 q.s2)) (mul (atom 12 zero) (mul (mul (atom 12 zero) (atom 12 zero)) (add (add (add (add (atom 0 zero) (mul (atom 1 zero) (atom 1 ⟨0,0,0,1,0⟩))) (mul (mul (atom 12 zero) (mul (atom 3 zero) (atom 12 zero))) (atom 1 ⟨0,0,1,0,0⟩))) (mul (mul (atom 3 zero) (atom 1 zero)) (atom 1 ⟨0,1,0,0,0⟩))) (mul (mul (atom 12 zero) (atom 12 zero)) (add (atom T zero) (mul (atom 3 zero) (atom 1 zero)))))))) (mul (atom 12 zero) q.g18))=true
  rg17 : check 649800 (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s1 q.s16)) (mul q.s2 q.s15)) (mul q.s3 q.s14)) (mul q.s4 q.s13)) (mul q.s5 q.s12)) (mul q.s6 q.s11)) (mul q.s7 q.s10)) (mul q.s8 q.s9)) (mul q.s9 q.s8)) (mul q.s10 q.s7)) (mul q.s11 q.s6)) (mul q.s12 q.s5)) (mul q.s13 q.s4)) (mul q.s14 q.s3)) (mul q.s15 q.s2)) (mul q.s16 q.s1)) (mul (atom 12 zero) (mul (mul (atom 12 zero) (atom 12 zero)) (add (add (add (add (atom 0 zero) (mul (atom 1 zero) (atom 1 ⟨0,0,1,0,0⟩))) (mul (mul (atom 12 zero) (mul (atom 3 zero) (atom 12 zero))) (atom 1 ⟨0,1,0,0,0⟩))) (mul (mul (atom 3 zero) (atom 1 zero)) (add (atom T zero) (mul (atom 3 zero) (atom 1 zero))))) (mul (mul (atom 12 zero) (atom 12 zero)) (add (atom 1 zero) (mul (atom 2 zero) (atom 12 zero)))))))) (mul (atom 12 zero) q.g17))=true
  rg19 : check 866400 (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s3 q.s16)) (mul q.s4 q.s15)) (mul q.s5 q.s14)) (mul q.s6 q.s13)) (mul q.s7 q.s12)) (mul q.s8 q.s11)) (mul q.s9 q.s10)) (mul q.s10 q.s9)) (mul q.s11 q.s8)) (mul q.s12 q.s7)) (mul q.s13 q.s6)) (mul q.s14 q.s5)) (mul q.s15 q.s4)) (mul q.s16 q.s3)) (mul (atom 12 zero) (add (mul (mul (atom 12 zero) (atom 12 zero)) (add (add (add (atom 0 zero) (mul (mul (atom 12 zero) (mul (atom 3 zero) (atom 12 zero))) (atom 1 ⟨0,0,0,1,0⟩))) (mul (mul (atom 3 zero) (atom 1 zero)) (atom 1 ⟨0,0,1,0,0⟩))) (mul (mul (atom 12 zero) (atom 12 zero)) (atom 1 ⟨0,1,0,0,0⟩)))) (mul (atom 12 zero) (mul (mul (atom 2 zero) (atom 1 ⟨0,0,0,0,1⟩)) (atom 12 zero)))))) (mul (atom 12 zero) q.g19))=true
  rk21 : check 866400 (add (add q.l1 (mul (atom 12 zero) (mul (mul (atom 7 zero) q.b1) q.l0))) (mul (atom 12 zero) q.k21))=true
  rk25 : check 1083000 (add (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s9 q.s16)) (mul q.s10 q.s15)) (mul q.s11 q.s14)) (mul q.s12 q.s13)) (mul q.s13 q.s12)) (mul q.s14 q.s11)) (mul q.s15 q.s10)) (mul q.s16 q.s9)) (mul (atom 12 zero) (atom 0 zero))) (mul (atom 12 zero) (add (add (add (add (atom 0 zero) (mul q.b2 q.l3)) (mul q.b3 q.l2)) (mul q.b4 q.l1)) (mul q.b5 q.l0)))) (mul (atom 12 zero) (mul q.b1 (add (add (add (add (add (add (add (add (add (add (add (atom 0 zero) (mul q.s8 q.s16)) (mul q.s9 q.s15)) (mul q.s10 q.s14)) (mul q.s11 q.s13)) (mul q.s12 q.s12)) (mul q.s13 q.s11)) (mul q.s14 q.s10)) (mul q.s15 q.s9)) (mul q.s16 q.s8)) (mul (atom 12 zero) (atom 0 zero))) (mul (atom 12 zero) (add (add (add (add (atom 0 zero) (mul q.b1 q.l3)) (mul q.b2 q.l2)) (mul q.b3 q.l1)) (mul q.b4 q.l0))))))) (mul (atom 12 zero) q.k25))=true
  result0 : check 1732800 (add (add (add (add (add (add (add (atom 0 zero) (mul q.m0 q.j9)) (mul q.m1 q.g18)) (mul q.m2 q.g17)) (mul q.m3 q.g19)) (mul q.m4 q.k21)) (mul q.m5 q.k25)) (mul (atom 12 zero) (mul (atom 1 ⟨0,0,0,0,1⟩) (add (atom 1 ⟨0,1,0,0,0⟩) (mul (atom 12 zero) (atom 1 zero))))))=true
  result1 : check 1732800 (add (add (add (add (add (add (add (atom 0 zero) (mul q.m6 q.j9)) (mul q.m7 q.g18)) (mul q.m8 q.g17)) (mul q.m9 q.g19)) (mul q.m10 q.k21)) (mul q.m11 q.k25)) (mul (atom 12 zero) (mul (atom 1 ⟨0,0,0,0,1⟩) (add (atom 1 ⟨0,0,1,0,0⟩) (mul (atom 12 zero) (atom 9 zero))))))=true
  result2 : check 1732800 (add (add (add (add (add (add (add (atom 0 zero) (mul q.m12 q.j9)) (mul q.m13 q.g18)) (mul q.m14 q.g17)) (mul q.m15 q.g19)) (mul q.m16 q.k21)) (mul q.m17 q.k25)) (mul (atom 12 zero) (mul (atom 1 ⟨0,0,0,0,1⟩) (add (atom 1 ⟨0,0,0,1,0⟩) (mul (atom 12 zero) (atom 6 zero))))))=true
  result3 : check 1732800 (add (add (add (add (add (add (add (atom 0 zero) (mul q.m18 q.j9)) (mul q.m19 q.g18)) (mul q.m20 q.g17)) (mul q.m21 q.g19)) (mul q.m22 q.k21)) (mul q.m23 q.k25)) (mul (atom 12 zero) (mul (atom 1 ⟨0,0,0,0,1⟩) (add (atom 1 ⟨0,0,0,0,1⟩) (mul (atom 12 zero) (atom 8 zero))))))=true

theorem CornerAudit.force [CharP F 13] {T : ℕ} {q : CornerTable}
    (h : CornerAudit T q) {p : Pt F} {s b l : ℕ → F} (a : Eqns T p s b l)
    (hz0 : p.z= -1) (hg0 : p.g≠0) :
    p.c=1 ∧ p.d=9 ∧ p.e=6 ∧ p.g=8 := by
  have neg12c : (12:F) = -1 := by
    have hz := CharP.cast_eq_zero F 13
    apply eq_neg_of_add_eq_zero_left
    norm_num at hz ⊢
    exact hz
  have hz : Rep p (atom 12 zero) (p.z) := by
    simpa [hz0,neg12c,show (-1:F)^3= -1 by ring,show (-1:F)^13= -1 by ring] using num p 12
  have hc : Rep p (atom 1 ⟨0,1,0,0,0⟩) (p.c) := by
    simpa only [ev,pow_zero,pow_one,one_mul,mul_one,Nat.cast_one] using Rep.of_good (Good.mon (p:=p) 1 ⟨0,1,0,0,0⟩)
  have hd : Rep p (atom 1 ⟨0,0,1,0,0⟩) (p.d) := by
    simpa only [ev,pow_zero,pow_one,one_mul,mul_one,Nat.cast_one] using Rep.of_good (Good.mon (p:=p) 1 ⟨0,0,1,0,0⟩)
  have he : Rep p (atom 1 ⟨0,0,0,1,0⟩) (p.e) := by
    simpa only [ev,pow_zero,pow_one,one_mul,mul_one,Nat.cast_one] using Rep.of_good (Good.mon (p:=p) 1 ⟨0,0,0,1,0⟩)
  have hg : Rep p (atom 1 ⟨0,0,0,0,1⟩) (p.g) := by
    simpa only [ev,pow_zero,pow_one,one_mul,mul_one,Nat.cast_one] using Rep.of_good (Good.mon (p:=p) 1 ⟨0,0,0,0,1⟩)
  have hz2 : Rep p (atom 1 zero) (p.z^2) := by
    simpa [hz0,neg12c,show (-1:F)^3= -1 by ring,show (-1:F)^13= -1 by ring] using num p 1
  have hz3 : Rep p (atom 12 zero) (p.z^3) := by
    simpa [hz0,neg12c,show (-1:F)^3= -1 by ring,show (-1:F)^13= -1 by ring] using num p 12
  have hz13 : Rep p (atom 12 zero) (p.z^13) := by
    simpa [hz0,neg12c,show (-1:F)^3= -1 by ring,show (-1:F)^13= -1 by ring] using num p 12
  have hs1 : Rep p q.s1 (s 1) := by
    rw [← a.s1]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((((num p 0).sum ((num p 1).prod ((num p 1).sum ((num p 2).prod hz)))).sum (((num p 12).prod ((num p 3).prod hz)).prod (num p 1))).sum ((num p 12).prod (num p 0)))).reduce q.s1 h.as1 h.rs1
  have hs2 : Rep p q.s2 (s 2) := by
    rw [← a.s2]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod (((((num p 0).sum ((num p 1).prod ((num p T).sum ((num p 3).prod hz2)))).sum (((num p 12).prod ((num p 3).prod hz)).prod ((num p 1).sum ((num p 2).prod hz)))).sum (((num p 3).prod hz2).prod (num p 1))).sum ((num p 12).prod ((num p 0).sum (hs1.prod hs1))))).reduce q.s2 h.as2 h.rs2
  have hs3 : Rep p q.s3 (s 3) := by
    rw [← a.s3]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((((((num p 0).sum ((num p 1).prod hc)).sum (((num p 12).prod ((num p 3).prod hz)).prod ((num p T).sum ((num p 3).prod hz2)))).sum (((num p 3).prod hz2).prod ((num p 1).sum ((num p 2).prod hz)))).sum (((num p 12).prod hz3).prod (num p 1))).sum ((num p 12).prod (((num p 0).sum (hs1.prod hs2)).sum (hs2.prod hs1))))).reduce q.s3 h.as3 h.rs3
  have hs4 : Rep p q.s4 (s 4) := by
    rw [← a.s4]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((((((num p 0).sum ((num p 1).prod hd)).sum (((num p 12).prod ((num p 3).prod hz)).prod hc)).sum (((num p 3).prod hz2).prod ((num p T).sum ((num p 3).prod hz2)))).sum (((num p 12).prod hz3).prod ((num p 1).sum ((num p 2).prod hz)))).sum ((num p 12).prod ((((num p 0).sum (hs1.prod hs3)).sum (hs2.prod hs2)).sum (hs3.prod hs1))))).reduce q.s4 h.as4 h.rs4
  have hs5 : Rep p q.s5 (s 5) := by
    rw [← a.s5]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((((((num p 0).sum ((num p 1).prod he)).sum (((num p 12).prod ((num p 3).prod hz)).prod hd)).sum (((num p 3).prod hz2).prod hc)).sum (((num p 12).prod hz3).prod ((num p T).sum ((num p 3).prod hz2)))).sum ((num p 12).prod (((((num p 0).sum (hs1.prod hs4)).sum (hs2.prod hs3)).sum (hs3.prod hs2)).sum (hs4.prod hs1))))).reduce q.s5 h.as5 h.rs5
  have hs6 : Rep p q.s6 (s 6) := by
    rw [← a.s6]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((((((num p 0).sum (((num p 12).prod ((num p 3).prod hz)).prod he)).sum (((num p 3).prod hz2).prod hd)).sum (((num p 12).prod hz3).prod hc)).sum hg).sum ((num p 12).prod ((((((num p 0).sum (hs1.prod hs5)).sum (hs2.prod hs4)).sum (hs3.prod hs3)).sum (hs4.prod hs2)).sum (hs5.prod hs1))))).reduce q.s6 h.as6 h.rs6
  have hs7 : Rep p q.s7 (s 7) := by
    rw [← a.s7]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((((num p 0).sum (((num p 3).prod hz2).prod he)).sum (((num p 12).prod hz3).prod hd)).sum ((num p 12).prod (((((((num p 0).sum (hs1.prod hs6)).sum (hs2.prod hs5)).sum (hs3.prod hs4)).sum (hs4.prod hs3)).sum (hs5.prod hs2)).sum (hs6.prod hs1))))).reduce q.s7 h.as7 h.rs7
  have hs8 : Rep p q.s8 (s 8) := by
    rw [← a.s8]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod (((num p 0).sum (((num p 12).prod hz3).prod he)).sum ((num p 12).prod ((((((((num p 0).sum (hs1.prod hs7)).sum (hs2.prod hs6)).sum (hs3.prod hs5)).sum (hs4.prod hs4)).sum (hs5.prod hs3)).sum (hs6.prod hs2)).sum (hs7.prod hs1))))).reduce q.s8 h.as8 h.rs8
  have hs9 : Rep p q.s9 (s 9) := by
    rw [← a.s9]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((num p 0).sum ((num p 12).prod (((((((((num p 0).sum (hs1.prod hs8)).sum (hs2.prod hs7)).sum (hs3.prod hs6)).sum (hs4.prod hs5)).sum (hs5.prod hs4)).sum (hs6.prod hs3)).sum (hs7.prod hs2)).sum (hs8.prod hs1))))).reduce q.s9 h.as9 h.rs9
  have hs10 : Rep p q.s10 (s 10) := by
    rw [← a.s10]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((num p 0).sum ((num p 12).prod ((((((((((num p 0).sum (hs1.prod hs9)).sum (hs2.prod hs8)).sum (hs3.prod hs7)).sum (hs4.prod hs6)).sum (hs5.prod hs5)).sum (hs6.prod hs4)).sum (hs7.prod hs3)).sum (hs8.prod hs2)).sum (hs9.prod hs1))))).reduce q.s10 h.as10 h.rs10
  have hs11 : Rep p q.s11 (s 11) := by
    rw [← a.s11]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((num p 0).sum ((num p 12).prod (((((((((((num p 0).sum (hs1.prod hs10)).sum (hs2.prod hs9)).sum (hs3.prod hs8)).sum (hs4.prod hs7)).sum (hs5.prod hs6)).sum (hs6.prod hs5)).sum (hs7.prod hs4)).sum (hs8.prod hs3)).sum (hs9.prod hs2)).sum (hs10.prod hs1))))).reduce q.s11 h.as11 h.rs11
  have hs12 : Rep p q.s12 (s 12) := by
    rw [← a.s12]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((num p 0).sum ((num p 12).prod ((((((((((((num p 0).sum (hs1.prod hs11)).sum (hs2.prod hs10)).sum (hs3.prod hs9)).sum (hs4.prod hs8)).sum (hs5.prod hs7)).sum (hs6.prod hs6)).sum (hs7.prod hs5)).sum (hs8.prod hs4)).sum (hs9.prod hs3)).sum (hs10.prod hs2)).sum (hs11.prod hs1))))).reduce q.s12 h.as12 h.rs12
  have hs13 : Rep p q.s13 (s 13) := by
    rw [← a.s13]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((((num p 12).prod hz13).prod ((num p 0).sum ((num p 1).prod (num p 1)))).sum ((num p 12).prod (((((((((((((num p 0).sum (hs1.prod hs12)).sum (hs2.prod hs11)).sum (hs3.prod hs10)).sum (hs4.prod hs9)).sum (hs5.prod hs8)).sum (hs6.prod hs7)).sum (hs7.prod hs6)).sum (hs8.prod hs5)).sum (hs9.prod hs4)).sum (hs10.prod hs3)).sum (hs11.prod hs2)).sum (hs12.prod hs1))))).reduce q.s13 h.as13 h.rs13
  have hs14 : Rep p q.s14 (s 14) := by
    rw [← a.s14]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((((num p 12).prod hz13).prod (((num p 0).sum ((num p 1).prod ((num p 1).sum ((num p 2).prod hz)))).sum (((num p 12).prod ((num p 3).prod hz)).prod (num p 1)))).sum ((num p 12).prod ((((((((((((((num p 0).sum (hs1.prod hs13)).sum (hs2.prod hs12)).sum (hs3.prod hs11)).sum (hs4.prod hs10)).sum (hs5.prod hs9)).sum (hs6.prod hs8)).sum (hs7.prod hs7)).sum (hs8.prod hs6)).sum (hs9.prod hs5)).sum (hs10.prod hs4)).sum (hs11.prod hs3)).sum (hs12.prod hs2)).sum (hs13.prod hs1))))).reduce q.s14 h.as14 h.rs14
  have hs15 : Rep p q.s15 (s 15) := by
    rw [← a.s15]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((((num p 12).prod hz13).prod ((((num p 0).sum ((num p 1).prod ((num p T).sum ((num p 3).prod hz2)))).sum (((num p 12).prod ((num p 3).prod hz)).prod ((num p 1).sum ((num p 2).prod hz)))).sum (((num p 3).prod hz2).prod (num p 1)))).sum ((num p 12).prod (((((((((((((((num p 0).sum (hs1.prod hs14)).sum (hs2.prod hs13)).sum (hs3.prod hs12)).sum (hs4.prod hs11)).sum (hs5.prod hs10)).sum (hs6.prod hs9)).sum (hs7.prod hs8)).sum (hs8.prod hs7)).sum (hs9.prod hs6)).sum (hs10.prod hs5)).sum (hs11.prod hs4)).sum (hs12.prod hs3)).sum (hs13.prod hs2)).sum (hs14.prod hs1))))).reduce q.s15 h.as15 h.rs15
  have hs16 : Rep p q.s16 (s 16) := by
    rw [← a.s16]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod ((((num p 12).prod hz13).prod (((((num p 0).sum ((num p 1).prod hc)).sum (((num p 12).prod ((num p 3).prod hz)).prod ((num p T).sum ((num p 3).prod hz2)))).sum (((num p 3).prod hz2).prod ((num p 1).sum ((num p 2).prod hz)))).sum (((num p 12).prod hz3).prod (num p 1)))).sum ((num p 12).prod ((((((((((((((((num p 0).sum (hs1.prod hs15)).sum (hs2.prod hs14)).sum (hs3.prod hs13)).sum (hs4.prod hs12)).sum (hs5.prod hs11)).sum (hs6.prod hs10)).sum (hs7.prod hs9)).sum (hs8.prod hs8)).sum (hs9.prod hs7)).sum (hs10.prod hs6)).sum (hs11.prod hs5)).sum (hs12.prod hs4)).sum (hs13.prod hs3)).sum (hs14.prod hs2)).sum (hs15.prod hs1))))).reduce q.s16 h.as16 h.rs16
  have hb1 : Rep p q.b1 (b 1) := by
    rw [← a.b1]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod (hs1.sum ((num p 12).prod (num p 0)))).reduce q.b1 h.ab1 h.rb1
  have hb2 : Rep p q.b2 (b 2) := by
    rw [← a.b2]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod (hs2.sum ((num p 12).prod ((num p 0).sum (hb1.prod hb1))))).reduce q.b2 h.ab2 h.rb2
  have hb3 : Rep p q.b3 (b 3) := by
    rw [← a.b3]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod (hs3.sum ((num p 12).prod (((num p 0).sum (hb1.prod hb2)).sum (hb2.prod hb1))))).reduce q.b3 h.ab3 h.rb3
  have hb4 : Rep p q.b4 (b 4) := by
    rw [← a.b4]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod (hs4.sum ((num p 12).prod ((((num p 0).sum (hb1.prod hb3)).sum (hb2.prod hb2)).sum (hb3.prod hb1))))).reduce q.b4 h.ab4 h.rb4
  have hb5 : Rep p q.b5 (b 5) := by
    rw [← a.b5]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod (hs5.sum ((num p 12).prod (((((num p 0).sum (hb1.prod hb4)).sum (hb2.prod hb3)).sum (hb3.prod hb2)).sum (hb4.prod hb1))))).reduce q.b5 h.ab5 h.rb5
  have hb6 : Rep p q.b6 (b 6) := by
    rw [← a.b6]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod (hs6.sum ((num p 12).prod ((((((num p 0).sum (hb1.prod hb5)).sum (hb2.prod hb4)).sum (hb3.prod hb3)).sum (hb4.prod hb2)).sum (hb5.prod hb1))))).reduce q.b6 h.ab6 h.rb6
  have hb7 : Rep p q.b7 (b 7) := by
    rw [← a.b7]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod (hs7.sum ((num p 12).prod (((((((num p 0).sum (hb1.prod hb6)).sum (hb2.prod hb5)).sum (hb3.prod hb4)).sum (hb4.prod hb3)).sum (hb5.prod hb2)).sum (hb6.prod hb1))))).reduce q.b7 h.ab7 h.rb7
  have hb8 : Rep p q.b8 (b 8) := by
    rw [← a.b8]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((num p 7).prod (hs8.sum ((num p 12).prod ((((((((num p 0).sum (hb1.prod hb7)).sum (hb2.prod hb6)).sum (hb3.prod hb5)).sum (hb4.prod hb4)).sum (hb5.prod hb3)).sum (hb6.prod hb2)).sum (hb7.prod hb1))))).reduce q.b8 h.ab8 h.rb8
  have hl0 : Rep p q.l0 (l 0) := by
    rw [← a.l0]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((((((((((((((((num p 0).sum (hs4.prod hs16)).sum (hs5.prod hs15)).sum (hs6.prod hs14)).sum (hs7.prod hs13)).sum (hs8.prod hs12)).sum (hs9.prod hs11)).sum (hs10.prod hs10)).sum (hs11.prod hs9)).sum (hs12.prod hs8)).sum (hs13.prod hs7)).sum (hs14.prod hs6)).sum (hs15.prod hs5)).sum (hs16.prod hs4)).sum ((num p 12).prod (((num p 12).prod hz13).prod (((num p 0).sum (((num p 3).prod hz2).prod he)).sum (((num p 12).prod hz3).prod hd))))).sum ((num p 12).prod (num p 0))).reduce q.l0 h.al0 h.rl0
  have hl1 : Rep p q.l1 (l 1) := by
    rw [← a.l1]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (((((((((((((((num p 0).sum (hs5.prod hs16)).sum (hs6.prod hs15)).sum (hs7.prod hs14)).sum (hs8.prod hs13)).sum (hs9.prod hs12)).sum (hs10.prod hs11)).sum (hs11.prod hs10)).sum (hs12.prod hs9)).sum (hs13.prod hs8)).sum (hs14.prod hs7)).sum (hs15.prod hs6)).sum (hs16.prod hs5)).sum ((num p 12).prod (((num p 12).prod hz13).prod ((num p 0).sum (((num p 12).prod hz3).prod he))))).sum ((num p 12).prod ((num p 0).sum (hb1.prod hl0)))).reduce q.l1 h.al1 h.rl1
  have hl2 : Rep p q.l2 (l 2) := by
    rw [← a.l2]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((((((((((((((num p 0).sum (hs6.prod hs16)).sum (hs7.prod hs15)).sum (hs8.prod hs14)).sum (hs9.prod hs13)).sum (hs10.prod hs12)).sum (hs11.prod hs11)).sum (hs12.prod hs10)).sum (hs13.prod hs9)).sum (hs14.prod hs8)).sum (hs15.prod hs7)).sum (hs16.prod hs6)).sum ((num p 12).prod (num p 0))).sum ((num p 12).prod (((num p 0).sum (hb1.prod hl1)).sum (hb2.prod hl0)))).reduce q.l2 h.al2 h.rl2
  have hl3 : Rep p q.l3 (l 3) := by
    rw [← a.l3]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (((((((((((((num p 0).sum (hs7.prod hs16)).sum (hs8.prod hs15)).sum (hs9.prod hs14)).sum (hs10.prod hs13)).sum (hs11.prod hs12)).sum (hs12.prod hs11)).sum (hs13.prod hs10)).sum (hs14.prod hs9)).sum (hs15.prod hs8)).sum (hs16.prod hs7)).sum ((num p 12).prod (num p 0))).sum ((num p 12).prod ((((num p 0).sum (hb1.prod hl2)).sum (hb2.prod hl1)).sum (hb3.prod hl0)))).reduce q.l3 h.al3 h.rl3
  have hj9 : Rep p q.j9 (0:F) := by
    rw [← a.j9]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((((((((((num p 0).sum (hb1.prod hb8)).sum (hb2.prod hb7)).sum (hb3.prod hb6)).sum (hb4.prod hb5)).sum (hb5.prod hb4)).sum (hb6.prod hb3)).sum (hb7.prod hb2)).sum (hb8.prod hb1)).sum ((num p 12).prod hs9)).reduce q.j9 h.aj9 h.rj9
  have hg18 : Rep p q.g18 (0:F) := by
    rw [← a.g18]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (((((((((((((((((num p 0).sum (hs2.prod hs16)).sum (hs3.prod hs15)).sum (hs4.prod hs14)).sum (hs5.prod hs13)).sum (hs6.prod hs12)).sum (hs7.prod hs11)).sum (hs8.prod hs10)).sum (hs9.prod hs9)).sum (hs10.prod hs8)).sum (hs11.prod hs7)).sum (hs12.prod hs6)).sum (hs13.prod hs5)).sum (hs14.prod hs4)).sum (hs15.prod hs3)).sum (hs16.prod hs2)).sum ((num p 12).prod (((num p 12).prod hz13).prod (((((num p 0).sum ((num p 1).prod he)).sum (((num p 12).prod ((num p 3).prod hz)).prod hd)).sum (((num p 3).prod hz2).prod hc)).sum (((num p 12).prod hz3).prod ((num p T).sum ((num p 3).prod hz2))))))).reduce q.g18 h.ag18 h.rg18
  have hg17 : Rep p q.g17 (0:F) := by
    rw [← a.g17]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((((((((((((((((((num p 0).sum (hs1.prod hs16)).sum (hs2.prod hs15)).sum (hs3.prod hs14)).sum (hs4.prod hs13)).sum (hs5.prod hs12)).sum (hs6.prod hs11)).sum (hs7.prod hs10)).sum (hs8.prod hs9)).sum (hs9.prod hs8)).sum (hs10.prod hs7)).sum (hs11.prod hs6)).sum (hs12.prod hs5)).sum (hs13.prod hs4)).sum (hs14.prod hs3)).sum (hs15.prod hs2)).sum (hs16.prod hs1)).sum ((num p 12).prod (((num p 12).prod hz13).prod (((((num p 0).sum ((num p 1).prod hd)).sum (((num p 12).prod ((num p 3).prod hz)).prod hc)).sum (((num p 3).prod hz2).prod ((num p T).sum ((num p 3).prod hz2)))).sum (((num p 12).prod hz3).prod ((num p 1).sum ((num p 2).prod hz))))))).reduce q.g17 h.ag17 h.rg17
  have hg19 : Rep p q.g19 (0:F) := by
    rw [← a.g19]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((((((((((((((((num p 0).sum (hs3.prod hs16)).sum (hs4.prod hs15)).sum (hs5.prod hs14)).sum (hs6.prod hs13)).sum (hs7.prod hs12)).sum (hs8.prod hs11)).sum (hs9.prod hs10)).sum (hs10.prod hs9)).sum (hs11.prod hs8)).sum (hs12.prod hs7)).sum (hs13.prod hs6)).sum (hs14.prod hs5)).sum (hs15.prod hs4)).sum (hs16.prod hs3)).sum ((num p 12).prod ((((num p 12).prod hz13).prod ((((num p 0).sum (((num p 12).prod ((num p 3).prod hz)).prod he)).sum (((num p 3).prod hz2).prod hd)).sum (((num p 12).prod hz3).prod hc))).sum ((num p 12).prod (((num p 2).prod hg).prod hz13))))).reduce q.g19 h.ag19 h.rg19
  have hk21 : Rep p q.k21 (0:F) := by
    rw [← a.k21]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (hl1.sum ((num p 12).prod (((num p 7).prod hb1).prod hl0))).reduce q.k21 h.ak21 h.rk21
  have hk25 : Rep p q.k25 (0:F) := by
    rw [← a.k25]
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using ((((((((((((num p 0).sum (hs9.prod hs16)).sum (hs10.prod hs15)).sum (hs11.prod hs14)).sum (hs12.prod hs13)).sum (hs13.prod hs12)).sum (hs14.prod hs11)).sum (hs15.prod hs10)).sum (hs16.prod hs9)).sum ((num p 12).prod (num p 0))).sum ((num p 12).prod (((((num p 0).sum (hb2.prod hl3)).sum (hb3.prod hl2)).sum (hb4.prod hl1)).sum (hb5.prod hl0)))).sum ((num p 12).prod (hb1.prod ((((((((((((num p 0).sum (hs8.prod hs16)).sum (hs9.prod hs15)).sum (hs10.prod hs14)).sum (hs11.prod hs13)).sum (hs12.prod hs12)).sum (hs13.prod hs11)).sum (hs14.prod hs10)).sum (hs15.prod hs9)).sum (hs16.prod hs8)).sum ((num p 12).prod (num p 0))).sum ((num p 12).prod (((((num p 0).sum (hb1.prod hl3)).sum (hb2.prod hl2)).sum (hb3.prod hl1)).sum (hb4.prod hl0))))))).reduce q.k25 h.ak25 h.rk25
  obtain ⟨m0,hm0⟩ := read p q.m0 h.am0
  obtain ⟨m1,hm1⟩ := read p q.m1 h.am1
  obtain ⟨m2,hm2⟩ := read p q.m2 h.am2
  obtain ⟨m3,hm3⟩ := read p q.m3 h.am3
  obtain ⟨m4,hm4⟩ := read p q.m4 h.am4
  obtain ⟨m5,hm5⟩ := read p q.m5 h.am5
  obtain ⟨m6,hm6⟩ := read p q.m6 h.am6
  obtain ⟨m7,hm7⟩ := read p q.m7 h.am7
  obtain ⟨m8,hm8⟩ := read p q.m8 h.am8
  obtain ⟨m9,hm9⟩ := read p q.m9 h.am9
  obtain ⟨m10,hm10⟩ := read p q.m10 h.am10
  obtain ⟨m11,hm11⟩ := read p q.m11 h.am11
  obtain ⟨m12,hm12⟩ := read p q.m12 h.am12
  obtain ⟨m13,hm13⟩ := read p q.m13 h.am13
  obtain ⟨m14,hm14⟩ := read p q.m14 h.am14
  obtain ⟨m15,hm15⟩ := read p q.m15 h.am15
  obtain ⟨m16,hm16⟩ := read p q.m16 h.am16
  obtain ⟨m17,hm17⟩ := read p q.m17 h.am17
  obtain ⟨m18,hm18⟩ := read p q.m18 h.am18
  obtain ⟨m19,hm19⟩ := read p q.m19 h.am19
  obtain ⟨m20,hm20⟩ := read p q.m20 h.am20
  obtain ⟨m21,hm21⟩ := read p q.m21 h.am21
  obtain ⟨m22,hm22⟩ := read p q.m22 h.am22
  obtain ⟨m23,hm23⟩ := read p q.m23 h.am23
  refine ⟨?_,?_,?_,?_⟩
  · have he := ((((((((num p 0).sum (hm0.prod hj9)).sum (hm1.prod hg18)).sum (hm2.prod hg17)).sum (hm3.prod hg19)).sum (hm4.prod hk21)).sum (hm5.prod hk25)).sum ((num p 12).prod (hg.prod (hc.sum ((num p 12).prod (num p 1)))))).vanish h.result0
    simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,mul_zero,add_zero,zero_add,neg12c,
      neg_one_mul,neg_eq_zero,← sub_eq_add_neg,mul_eq_zero,hg0,false_or,sub_eq_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hg0)
  · have he := ((((((((num p 0).sum (hm6.prod hj9)).sum (hm7.prod hg18)).sum (hm8.prod hg17)).sum (hm9.prod hg19)).sum (hm10.prod hk21)).sum (hm11.prod hk25)).sum ((num p 12).prod (hg.prod (hd.sum ((num p 12).prod (num p 9)))))).vanish h.result1
    simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,mul_zero,add_zero,zero_add,neg12c,
      neg_one_mul,neg_eq_zero,← sub_eq_add_neg,mul_eq_zero,hg0,false_or,sub_eq_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hg0)
  · have he := ((((((((num p 0).sum (hm12.prod hj9)).sum (hm13.prod hg18)).sum (hm14.prod hg17)).sum (hm15.prod hg19)).sum (hm16.prod hk21)).sum (hm17.prod hk25)).sum ((num p 12).prod (hg.prod (he.sum ((num p 12).prod (num p 6)))))).vanish h.result2
    simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,mul_zero,add_zero,zero_add,neg12c,
      neg_one_mul,neg_eq_zero,← sub_eq_add_neg,mul_eq_zero,hg0,false_or,sub_eq_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hg0)
  · have he := ((((((((num p 0).sum (hm18.prod hj9)).sum (hm19.prod hg18)).sum (hm20.prod hg17)).sum (hm21.prod hg19)).sum (hm22.prod hk21)).sum (hm23.prod hk25)).sum ((num p 12).prod (hg.prod (hg.sum ((num p 12).prod (num p 8)))))).vanish h.result3
    simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,mul_zero,add_zero,zero_add,neg12c,
      neg_one_mul,neg_eq_zero,← sub_eq_add_neg,mul_eq_zero,hg0,false_or,sub_eq_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hg0)
end MF01.Fibre
