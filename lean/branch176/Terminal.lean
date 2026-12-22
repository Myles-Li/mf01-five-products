import Data176
import General
namespace MF01.Fibre.Uni
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F : Type*} [Field F] [CharP F 13]

theorem terminal {T : F} {p : Pt F} {s b l : ℕ → F} {u v : F}
    (reg : Regular T) (packets : Recovered T p)
    (hg : p.g≠0) (h : General.Eqns T p s b l)
    (hu : u≠0 ∨ v≠0) (last : General.Last s b l u v) : False := by
  let x := T-1
  obtain ⟨n0,n1,n2,n3,n4,n5⟩ := reg
  obtain ⟨hb,h0,h1,h2,h3,h4⟩ := packets
  have he := ((U.horner x H5).mul (Uni.read x modulus ok_modulus)).same (Uni.read x baseRow ok_baseRow) link0
  have hzero : val x modulus=0 := (mul_eq_zero.mp (he.trans hb)).resolve_left n5
  have hm : U x 300000 modulus 0 := by
    simpa only [hzero] using Uni.read x modulus ok_modulus
  have ht : U x 2 (B+1) T := by
    simpa only [show x+1=T by unfold x; ring] using (U.arg x).add (c1 x)
  have pz : U x 300000 w7 p.z := by
    have he := ((U.horner x H0).mul (Uni.read x w7 ok_w7)).eqMod (Uni.read x right0 ok_right0) hm ok_w8 link1
    have hv : p.z=val x w7 := mul_left_cancel₀ n0 (h0.trans he.symm)
    rw [hv]
    exact (Uni.read x w7 ok_w7)
  have pc : U x 300000 w9 p.c := by
    have he := ((U.horner x H1).mul (Uni.read x w9 ok_w9)).eqMod (Uni.read x right1 ok_right1) hm ok_w10 link2
    have hv : p.c=val x w9 := mul_left_cancel₀ n1 (h1.trans he.symm)
    rw [hv]
    exact (Uni.read x w9 ok_w9)
  have pd : U x 300000 w11 p.d := by
    have he := ((U.horner x H2).mul (Uni.read x w11 ok_w11)).eqMod (Uni.read x right2 ok_right2) hm ok_w12 link3
    have hv : p.d=val x w11 := mul_left_cancel₀ n2 (h2.trans he.symm)
    rw [hv]
    exact (Uni.read x w11 ok_w11)
  have pe : U x 300000 w13 p.e := by
    have he := ((U.horner x H3).mul (Uni.read x w13 ok_w13)).eqMod (Uni.read x right3 ok_right3) hm ok_w14 link4
    have hv : p.e=val x w13 := mul_left_cancel₀ n3 (h3.trans he.symm)
    rw [hv]
    exact (Uni.read x w13 ok_w13)
  have pg : U x 300000 w15 p.g := by
    have he := ((U.horner x H4).mul (Uni.read x w15 ok_w15)).eqMod (Uni.read x right4 ok_right4) hm ok_w16 link5
    have hv : p.g=val x w15 := mul_left_cancel₀ n4 (h4.trans he.symm)
    rw [hv]
    exact (Uni.read x w15 ok_w15)
  have t6 : U x 300000 w18 (s 1) := by
    rw [← h.s1]
    exact ((c7 x).mul ((((c0 x).add ((c1 x).mul ((c1 x).add ((c2 x).mul pz)))).add (((c12 x).mul ((c3 x).mul pz)).mul (c1 x))).add ((c12 x).mul (c0 x)))).reduced hm ok_w17 ok_w18 link6
  have t7 : U x 300000 w20 (p.z*p.z) := by
    exact (pz.mul pz).reduced hm ok_w19 ok_w20 link7
  have z2 : U x 300000 w20 (p.z^2) := by
    rw [show p.z^2=p.z^1*p.z^1 by ring]
    simpa only [pow_one] using t7
  have t9 : U x 300000 w22 (s 2) := by
    rw [← h.s2]
    exact ((c7 x).mul (((((c0 x).add ((c1 x).mul (ht.add ((c3 x).mul z2)))).add (((c12 x).mul ((c3 x).mul pz)).mul ((c1 x).add ((c2 x).mul pz)))).add (((c3 x).mul z2).mul (c1 x))).add ((c12 x).mul ((c0 x).add (t6.mul t6))))).reduced hm ok_w21 ok_w22 link8
  have t10 : U x 300000 w24 (p.z*(p.z^2)) := by
    exact (pz.mul z2).reduced hm ok_w23 ok_w24 link9
  have z3 : U x 300000 w24 (p.z^3) := by
    rw [show p.z^3=p.z^1*p.z^2 by ring]
    simpa only [pow_one] using t10
  have t12 : U x 300000 w26 (s 3) := by
    rw [← h.s3]
    exact ((c7 x).mul ((((((c0 x).add ((c1 x).mul pc)).add (((c12 x).mul ((c3 x).mul pz)).mul (ht.add ((c3 x).mul z2)))).add (((c3 x).mul z2).mul ((c1 x).add ((c2 x).mul pz)))).add (((c12 x).mul z3).mul (c1 x))).add ((c12 x).mul (((c0 x).add (t6.mul t9)).add (t9.mul t6))))).reduced hm ok_w25 ok_w26 link10
  have t13 : U x 300000 w28 (s 4) := by
    rw [← h.s4]
    exact ((c7 x).mul ((((((c0 x).add ((c1 x).mul pd)).add (((c12 x).mul ((c3 x).mul pz)).mul pc)).add (((c3 x).mul z2).mul (ht.add ((c3 x).mul z2)))).add (((c12 x).mul z3).mul ((c1 x).add ((c2 x).mul pz)))).add ((c12 x).mul ((((c0 x).add (t6.mul t12)).add (t9.mul t9)).add (t12.mul t6))))).reduced hm ok_w27 ok_w28 link11
  have t14 : U x 300000 w30 (s 5) := by
    rw [← h.s5]
    exact ((c7 x).mul ((((((c0 x).add ((c1 x).mul pe)).add (((c12 x).mul ((c3 x).mul pz)).mul pd)).add (((c3 x).mul z2).mul pc)).add (((c12 x).mul z3).mul (ht.add ((c3 x).mul z2)))).add ((c12 x).mul (((((c0 x).add (t6.mul t13)).add (t9.mul t12)).add (t12.mul t9)).add (t13.mul t6))))).reduced hm ok_w29 ok_w30 link12
  have t15 : U x 300000 w32 (s 6) := by
    rw [← h.s6]
    exact ((c7 x).mul ((((((c0 x).add (((c12 x).mul ((c3 x).mul pz)).mul pe)).add (((c3 x).mul z2).mul pd)).add (((c12 x).mul z3).mul pc)).add pg).add ((c12 x).mul ((((((c0 x).add (t6.mul t14)).add (t9.mul t13)).add (t12.mul t12)).add (t13.mul t9)).add (t14.mul t6))))).reduced hm ok_w31 ok_w32 link13
  have t16 : U x 300000 w34 (s 7) := by
    rw [← h.s7]
    exact ((c7 x).mul ((((c0 x).add (((c3 x).mul z2).mul pe)).add (((c12 x).mul z3).mul pd)).add ((c12 x).mul (((((((c0 x).add (t6.mul t15)).add (t9.mul t14)).add (t12.mul t13)).add (t13.mul t12)).add (t14.mul t9)).add (t15.mul t6))))).reduced hm ok_w33 ok_w34 link14
  have t17 : U x 300000 w36 (s 8) := by
    rw [← h.s8]
    exact ((c7 x).mul (((c0 x).add (((c12 x).mul z3).mul pe)).add ((c12 x).mul ((((((((c0 x).add (t6.mul t16)).add (t9.mul t15)).add (t12.mul t14)).add (t13.mul t13)).add (t14.mul t12)).add (t15.mul t9)).add (t16.mul t6))))).reduced hm ok_w35 ok_w36 link15
  have t18 : U x 300000 w38 (s 9) := by
    rw [← h.s9]
    exact ((c7 x).mul ((c0 x).add ((c12 x).mul (((((((((c0 x).add (t6.mul t17)).add (t9.mul t16)).add (t12.mul t15)).add (t13.mul t14)).add (t14.mul t13)).add (t15.mul t12)).add (t16.mul t9)).add (t17.mul t6))))).reduced hm ok_w37 ok_w38 link16
  have t19 : U x 300000 w40 (s 10) := by
    rw [← h.s10]
    exact ((c7 x).mul ((c0 x).add ((c12 x).mul ((((((((((c0 x).add (t6.mul t18)).add (t9.mul t17)).add (t12.mul t16)).add (t13.mul t15)).add (t14.mul t14)).add (t15.mul t13)).add (t16.mul t12)).add (t17.mul t9)).add (t18.mul t6))))).reduced hm ok_w39 ok_w40 link17
  have t20 : U x 300000 w42 (s 11) := by
    rw [← h.s11]
    exact ((c7 x).mul ((c0 x).add ((c12 x).mul (((((((((((c0 x).add (t6.mul t19)).add (t9.mul t18)).add (t12.mul t17)).add (t13.mul t16)).add (t14.mul t15)).add (t15.mul t14)).add (t16.mul t13)).add (t17.mul t12)).add (t18.mul t9)).add (t19.mul t6))))).reduced hm ok_w41 ok_w42 link18
  have t21 : U x 300000 w44 (s 12) := by
    rw [← h.s12]
    exact ((c7 x).mul ((c0 x).add ((c12 x).mul ((((((((((((c0 x).add (t6.mul t20)).add (t9.mul t19)).add (t12.mul t18)).add (t13.mul t17)).add (t14.mul t16)).add (t15.mul t15)).add (t16.mul t14)).add (t17.mul t13)).add (t18.mul t12)).add (t19.mul t9)).add (t20.mul t6))))).reduced hm ok_w43 ok_w44 link19
  have t22 : U x 300000 w46 ((p.z^2)*(p.z^2)) := by
    exact (z2.mul z2).reduced hm ok_w45 ok_w46 link20
  have z4 : U x 300000 w46 (p.z^4) := by
    rw [show p.z^4=p.z^2*p.z^2 by ring]
    simpa only [pow_one] using t22
  have t24 : U x 300000 w48 ((p.z^2)*(p.z^3)) := by
    exact (z2.mul z3).reduced hm ok_w47 ok_w48 link21
  have z5 : U x 300000 w48 (p.z^5) := by
    rw [show p.z^5=p.z^2*p.z^3 by ring]
    simpa only [pow_one] using t24
  have t26 : U x 300000 w50 ((p.z^3)*(p.z^3)) := by
    exact (z3.mul z3).reduced hm ok_w49 ok_w50 link22
  have z6 : U x 300000 w50 (p.z^6) := by
    rw [show p.z^6=p.z^3*p.z^3 by ring]
    simpa only [pow_one] using t26
  have t28 : U x 300000 w52 ((p.z^3)*(p.z^4)) := by
    exact (z3.mul z4).reduced hm ok_w51 ok_w52 link23
  have z7 : U x 300000 w52 (p.z^7) := by
    rw [show p.z^7=p.z^3*p.z^4 by ring]
    simpa only [pow_one] using t28
  have t30 : U x 300000 w54 ((p.z^4)*(p.z^4)) := by
    exact (z4.mul z4).reduced hm ok_w53 ok_w54 link24
  have z8 : U x 300000 w54 (p.z^8) := by
    rw [show p.z^8=p.z^4*p.z^4 by ring]
    simpa only [pow_one] using t30
  have t32 : U x 300000 w56 ((p.z^4)*(p.z^5)) := by
    exact (z4.mul z5).reduced hm ok_w55 ok_w56 link25
  have z9 : U x 300000 w56 (p.z^9) := by
    rw [show p.z^9=p.z^4*p.z^5 by ring]
    simpa only [pow_one] using t32
  have t34 : U x 300000 w58 ((p.z^5)*(p.z^5)) := by
    exact (z5.mul z5).reduced hm ok_w57 ok_w58 link26
  have z10 : U x 300000 w58 (p.z^10) := by
    rw [show p.z^10=p.z^5*p.z^5 by ring]
    simpa only [pow_one] using t34
  have t36 : U x 300000 w60 ((p.z^5)*(p.z^6)) := by
    exact (z5.mul z6).reduced hm ok_w59 ok_w60 link27
  have z11 : U x 300000 w60 (p.z^11) := by
    rw [show p.z^11=p.z^5*p.z^6 by ring]
    simpa only [pow_one] using t36
  have t38 : U x 300000 w62 ((p.z^6)*(p.z^6)) := by
    exact (z6.mul z6).reduced hm ok_w61 ok_w62 link28
  have z12 : U x 300000 w62 (p.z^12) := by
    rw [show p.z^12=p.z^6*p.z^6 by ring]
    simpa only [pow_one] using t38
  have t40 : U x 300000 w64 ((p.z^6)*(p.z^7)) := by
    exact (z6.mul z7).reduced hm ok_w63 ok_w64 link29
  have z13 : U x 300000 w64 (p.z^13) := by
    rw [show p.z^13=p.z^6*p.z^7 by ring]
    simpa only [pow_one] using t40
  have t42 : U x 300000 w66 (s 13) := by
    rw [← h.s13]
    exact ((c7 x).mul ((((c12 x).mul z13).mul ((c0 x).add ((c1 x).mul (c1 x)))).add ((c12 x).mul (((((((((((((c0 x).add (t6.mul t21)).add (t9.mul t20)).add (t12.mul t19)).add (t13.mul t18)).add (t14.mul t17)).add (t15.mul t16)).add (t16.mul t15)).add (t17.mul t14)).add (t18.mul t13)).add (t19.mul t12)).add (t20.mul t9)).add (t21.mul t6))))).reduced hm ok_w65 ok_w66 link30
  have t43 : U x 300000 w68 (s 14) := by
    rw [← h.s14]
    exact ((c7 x).mul ((((c12 x).mul z13).mul (((c0 x).add ((c1 x).mul ((c1 x).add ((c2 x).mul pz)))).add (((c12 x).mul ((c3 x).mul pz)).mul (c1 x)))).add ((c12 x).mul ((((((((((((((c0 x).add (t6.mul t42)).add (t9.mul t21)).add (t12.mul t20)).add (t13.mul t19)).add (t14.mul t18)).add (t15.mul t17)).add (t16.mul t16)).add (t17.mul t15)).add (t18.mul t14)).add (t19.mul t13)).add (t20.mul t12)).add (t21.mul t9)).add (t42.mul t6))))).reduced hm ok_w67 ok_w68 link31
  have t44 : U x 300000 w69 (12*(p.z^13)) := by
    exact ((c12 x).mul z13).reduced hm ok_w17 ok_w69 link32
  have t45 : U x 300000 w71 (((0+(1*(T+(3*(p.z^2)))))+((12*(3*p.z))*(1+(2*p.z))))+((3*(p.z^2))*1)) := by
    exact ((((c0 x).add ((c1 x).mul (ht.add ((c3 x).mul z2)))).add (((c12 x).mul ((c3 x).mul pz)).mul ((c1 x).add ((c2 x).mul pz)))).add (((c3 x).mul z2).mul (c1 x))).reduced hm ok_w70 ok_w71 link33
  have t46 : U x 300000 w73 (s 15) := by
    rw [← h.s15]
    exact ((c7 x).mul ((t44.mul t45).add ((c12 x).mul (((((((((((((((c0 x).add (t6.mul t43)).add (t9.mul t42)).add (t12.mul t21)).add (t13.mul t20)).add (t14.mul t19)).add (t15.mul t18)).add (t16.mul t17)).add (t17.mul t16)).add (t18.mul t15)).add (t19.mul t14)).add (t20.mul t13)).add (t21.mul t12)).add (t42.mul t9)).add (t43.mul t6))))).reduced hm ok_w72 ok_w73 link34
  have t47 : U x 300000 w69 (12*(p.z^13)) := by
    exact ((c12 x).mul z13).reduced hm ok_w17 ok_w69 link35
  have t48 : U x 300000 w75 ((((0+(1*p.c))+((12*(3*p.z))*(T+(3*(p.z^2)))))+((3*(p.z^2))*(1+(2*p.z))))+((12*(p.z^3))*1)) := by
    exact (((((c0 x).add ((c1 x).mul pc)).add (((c12 x).mul ((c3 x).mul pz)).mul (ht.add ((c3 x).mul z2)))).add (((c3 x).mul z2).mul ((c1 x).add ((c2 x).mul pz)))).add (((c12 x).mul z3).mul (c1 x))).reduced hm ok_w74 ok_w75 link36
  have t49 : U x 300000 w77 (s 16) := by
    rw [← h.s16]
    exact ((c7 x).mul ((t47.mul t48).add ((c12 x).mul ((((((((((((((((c0 x).add (t6.mul t46)).add (t9.mul t43)).add (t12.mul t42)).add (t13.mul t21)).add (t14.mul t20)).add (t15.mul t19)).add (t16.mul t18)).add (t17.mul t17)).add (t18.mul t16)).add (t19.mul t15)).add (t20.mul t14)).add (t21.mul t13)).add (t42.mul t12)).add (t43.mul t9)).add (t46.mul t6))))).reduced hm ok_w76 ok_w77 link37
  have t50 : U x 300000 w78 (b 1) := by
    rw [← h.b1]
    exact ((c7 x).mul (t6.add ((c12 x).mul (c0 x)))).reduced hm ok_w17 ok_w78 link38
  have t51 : U x 300000 w80 (b 2) := by
    rw [← h.b2]
    exact ((c7 x).mul (t9.add ((c12 x).mul ((c0 x).add (t50.mul t50))))).reduced hm ok_w79 ok_w80 link39
  have t52 : U x 300000 w82 (b 3) := by
    rw [← h.b3]
    exact ((c7 x).mul (t12.add ((c12 x).mul (((c0 x).add (t50.mul t51)).add (t51.mul t50))))).reduced hm ok_w81 ok_w82 link40
  have t53 : U x 300000 w84 (b 4) := by
    rw [← h.b4]
    exact ((c7 x).mul (t13.add ((c12 x).mul ((((c0 x).add (t50.mul t52)).add (t51.mul t51)).add (t52.mul t50))))).reduced hm ok_w83 ok_w84 link41
  have t54 : U x 300000 w86 (b 5) := by
    rw [← h.b5]
    exact ((c7 x).mul (t14.add ((c12 x).mul (((((c0 x).add (t50.mul t53)).add (t51.mul t52)).add (t52.mul t51)).add (t53.mul t50))))).reduced hm ok_w85 ok_w86 link42
  have t55 : U x 300000 w88 (b 6) := by
    rw [← h.b6]
    exact ((c7 x).mul (t15.add ((c12 x).mul ((((((c0 x).add (t50.mul t54)).add (t51.mul t53)).add (t52.mul t52)).add (t53.mul t51)).add (t54.mul t50))))).reduced hm ok_w87 ok_w88 link43
  have t56 : U x 300000 w90 (b 7) := by
    rw [← h.b7]
    exact ((c7 x).mul (t16.add ((c12 x).mul (((((((c0 x).add (t50.mul t55)).add (t51.mul t54)).add (t52.mul t53)).add (t53.mul t52)).add (t54.mul t51)).add (t55.mul t50))))).reduced hm ok_w89 ok_w90 link44
  have t57 : U x 300000 w92 (b 8) := by
    rw [← h.b8]
    exact ((c7 x).mul (t17.add ((c12 x).mul ((((((((c0 x).add (t50.mul t56)).add (t51.mul t55)).add (t52.mul t54)).add (t53.mul t53)).add (t54.mul t52)).add (t55.mul t51)).add (t56.mul t50))))).reduced hm ok_w91 ok_w92 link45
  have t58 : U x 300000 w69 (12*(p.z^13)) := by
    exact ((c12 x).mul z13).reduced hm ok_w17 ok_w69 link46
  have t59 : U x 300000 w94 ((0+((3*(p.z^2))*p.e))+((12*(p.z^3))*p.d)) := by
    exact (((c0 x).add (((c3 x).mul z2).mul pe)).add (((c12 x).mul z3).mul pd)).reduced hm ok_w93 ok_w94 link47
  have t60 : U x 300000 w96 (l 0) := by
    rw [← h.l0]
    exact ((((((((((((((((c0 x).add (t13.mul t49)).add (t14.mul t46)).add (t15.mul t43)).add (t16.mul t42)).add (t17.mul t21)).add (t18.mul t20)).add (t19.mul t19)).add (t20.mul t18)).add (t21.mul t17)).add (t42.mul t16)).add (t43.mul t15)).add (t46.mul t14)).add (t49.mul t13)).add ((c12 x).mul (t58.mul t59))).add ((c12 x).mul (c0 x))).reduced hm ok_w95 ok_w96 link48
  have t61 : U x 300000 w69 (12*(p.z^13)) := by
    exact ((c12 x).mul z13).reduced hm ok_w17 ok_w69 link49
  have t62 : U x 300000 w98 (0+((12*(p.z^3))*p.e)) := by
    exact ((c0 x).add (((c12 x).mul z3).mul pe)).reduced hm ok_w97 ok_w98 link50
  have t63 : U x 300000 w100 (l 1) := by
    rw [← h.l1]
    exact (((((((((((((((c0 x).add (t14.mul t49)).add (t15.mul t46)).add (t16.mul t43)).add (t17.mul t42)).add (t18.mul t21)).add (t19.mul t20)).add (t20.mul t19)).add (t21.mul t18)).add (t42.mul t17)).add (t43.mul t16)).add (t46.mul t15)).add (t49.mul t14)).add ((c12 x).mul (t61.mul t62))).add ((c12 x).mul ((c0 x).add (t50.mul t60)))).reduced hm ok_w99 ok_w100 link51
  have t64 : U x 300000 w102 (l 2) := by
    rw [← h.l2]
    exact ((((((((((((((c0 x).add (t15.mul t49)).add (t16.mul t46)).add (t17.mul t43)).add (t18.mul t42)).add (t19.mul t21)).add (t20.mul t20)).add (t21.mul t19)).add (t42.mul t18)).add (t43.mul t17)).add (t46.mul t16)).add (t49.mul t15)).add ((c12 x).mul (c0 x))).add ((c12 x).mul (((c0 x).add (t50.mul t63)).add (t51.mul t60)))).reduced hm ok_w101 ok_w102 link52
  have t65 : U x 300000 w104 (l 3) := by
    rw [← h.l3]
    exact (((((((((((((c0 x).add (t16.mul t49)).add (t17.mul t46)).add (t18.mul t43)).add (t19.mul t42)).add (t20.mul t21)).add (t21.mul t20)).add (t42.mul t19)).add (t43.mul t18)).add (t46.mul t17)).add (t49.mul t16)).add ((c12 x).mul (c0 x))).add ((c12 x).mul ((((c0 x).add (t50.mul t64)).add (t51.mul t63)).add (t52.mul t60)))).reduced hm ok_w103 ok_w104 link53
  have t66 : U x 300000 w17 ((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8))) := by
    exact (((((((((((c0 x).add ((c1 x).mul t57)).add (t50.mul t56)).add (t51.mul t55)).add (t52.mul t54)).add (t53.mul t53)).add (t54.mul t52)).add (t55.mul t51)).add (t56.mul t50)).add (t57.mul (c1 x))).add ((c12 x).mul t17)).reduced hm ok_w105 ok_w17 link54
  have t67 : U x 300000 w107 (((((((((0+((b 2)*(b 8)))+((b 3)*(b 7)))+((b 4)*(b 6)))+((b 5)*(b 5)))+((b 6)*(b 4)))+((b 7)*(b 3)))+((b 8)*(b 2)))+(12*(s 10)))+(12*(((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8)))*(b 2)))) := by
    exact ((((((((((c0 x).add (t51.mul t57)).add (t52.mul t56)).add (t53.mul t55)).add (t54.mul t54)).add (t55.mul t53)).add (t56.mul t52)).add (t57.mul t51)).add ((c12 x).mul t19)).add ((c12 x).mul (t66.mul t51))).reduced hm ok_w106 ok_w107 link55
  have t68 : U x 300000 w109 ((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0))))) := by
    exact (((((((((((c0 x).add (t17.mul t49)).add (t18.mul t46)).add (t19.mul t43)).add (t20.mul t42)).add (t21.mul t21)).add (t42.mul t20)).add (t43.mul t19)).add (t46.mul t18)).add (t49.mul t17)).add ((c12 x).mul (((((c0 x).add (t50.mul t65)).add (t51.mul t64)).add (t52.mul t63)).add (t53.mul t60)))).reduced hm ok_w108 ok_w109 link56
  have t69 : U x 300000 w111 (12*(2*(((((((((0+((s 10)*(s 16)))+((s 11)*(s 15)))+((s 12)*(s 14)))+((s 13)*(s 13)))+((s 14)*(s 12)))+((s 15)*(s 11)))+((s 16)*(s 10)))+(12*((((0+((b 3)*(l 3)))+((b 4)*(l 2)))+((b 5)*(l 1)))+((b 6)*(l 0)))))+(12*(((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0)))))*(b 2)))))) := by
    exact ((c12 x).mul ((c2 x).mul ((((((((((c0 x).add (t19.mul t49)).add (t20.mul t46)).add (t21.mul t43)).add (t42.mul t42)).add (t43.mul t21)).add (t46.mul t20)).add (t49.mul t19)).add ((c12 x).mul (((((c0 x).add (t52.mul t65)).add (t53.mul t64)).add (t54.mul t63)).add (t55.mul t60)))).add ((c12 x).mul (t68.mul t51))))).reduced hm ok_w110 ok_w111 link57
  have t70 : U x 300000 w113 (0+((l 0)*(l 0))) := by
    exact ((c0 x).add (t60.mul t60)).reduced hm ok_w112 ok_w113 link58
  have t71 : U x 300000 w115 ((((0+((l 0)*(l 2)))+((l 1)*(l 1)))+((l 2)*(l 0)))+(12*((0+((l 0)*(l 0)))*(b 2)))) := by
    exact (((((c0 x).add (t60.mul t64)).add (t63.mul t63)).add (t64.mul t60)).add ((c12 x).mul (t70.mul t51))).reduced hm ok_w114 ok_w115 link59
  have t72 : U x 300000 w17 ((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8))) := by
    exact (((((((((((c0 x).add ((c1 x).mul t57)).add (t50.mul t56)).add (t51.mul t55)).add (t52.mul t54)).add (t53.mul t53)).add (t54.mul t52)).add (t55.mul t51)).add (t56.mul t50)).add (t57.mul (c1 x))).add ((c12 x).mul t17)).reduced hm ok_w105 ok_w17 link60
  have t73 : U x 300000 w117 ((((((((0+((b 3)*(b 8)))+((b 4)*(b 7)))+((b 5)*(b 6)))+((b 6)*(b 5)))+((b 7)*(b 4)))+((b 8)*(b 3)))+(12*(s 11)))+(12*(((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8)))*(b 3)))) := by
    exact (((((((((c0 x).add (t52.mul t57)).add (t53.mul t56)).add (t54.mul t55)).add (t55.mul t54)).add (t56.mul t53)).add (t57.mul t52)).add ((c12 x).mul t20)).add ((c12 x).mul (t72.mul t52))).reduced hm ok_w116 ok_w117 link61
  have t74 : U x 300000 w109 ((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0))))) := by
    exact (((((((((((c0 x).add (t17.mul t49)).add (t18.mul t46)).add (t19.mul t43)).add (t20.mul t42)).add (t21.mul t21)).add (t42.mul t20)).add (t43.mul t19)).add (t46.mul t18)).add (t49.mul t17)).add ((c12 x).mul (((((c0 x).add (t50.mul t65)).add (t51.mul t64)).add (t52.mul t63)).add (t53.mul t60)))).reduced hm ok_w108 ok_w109 link62
  have t75 : U x 300000 w119 (12*(2*((((((((0+((s 11)*(s 16)))+((s 12)*(s 15)))+((s 13)*(s 14)))+((s 14)*(s 13)))+((s 15)*(s 12)))+((s 16)*(s 11)))+(12*((((0+((b 4)*(l 3)))+((b 5)*(l 2)))+((b 6)*(l 1)))+((b 7)*(l 0)))))+(12*(((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0)))))*(b 3)))))) := by
    exact ((c12 x).mul ((c2 x).mul (((((((((c0 x).add (t20.mul t49)).add (t21.mul t46)).add (t42.mul t43)).add (t43.mul t42)).add (t46.mul t21)).add (t49.mul t20)).add ((c12 x).mul (((((c0 x).add (t53.mul t65)).add (t54.mul t64)).add (t55.mul t63)).add (t56.mul t60)))).add ((c12 x).mul (t74.mul t52))))).reduced hm ok_w118 ok_w119 link63
  have t76 : U x 300000 w113 (0+((l 0)*(l 0))) := by
    exact ((c0 x).add (t60.mul t60)).reduced hm ok_w112 ok_w113 link64
  have t77 : U x 300000 w121 (((((0+((l 0)*(l 3)))+((l 1)*(l 2)))+((l 2)*(l 1)))+((l 3)*(l 0)))+(12*((0+((l 0)*(l 0)))*(b 3)))) := by
    exact ((((((c0 x).add (t60.mul t65)).add (t63.mul t64)).add (t64.mul t63)).add (t65.mul t60)).add ((c12 x).mul (t76.mul t52))).reduced hm ok_w120 ok_w121 link65
  have t78 : U x 300000 w17 ((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8))) := by
    exact (((((((((((c0 x).add ((c1 x).mul t57)).add (t50.mul t56)).add (t51.mul t55)).add (t52.mul t54)).add (t53.mul t53)).add (t54.mul t52)).add (t55.mul t51)).add (t56.mul t50)).add (t57.mul (c1 x))).add ((c12 x).mul t17)).reduced hm ok_w105 ok_w17 link66
  have t79 : U x 300000 w17 ((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8))) := by
    exact (((((((((((c0 x).add ((c1 x).mul t57)).add (t50.mul t56)).add (t51.mul t55)).add (t52.mul t54)).add (t53.mul t53)).add (t54.mul t52)).add (t55.mul t51)).add (t56.mul t50)).add (t57.mul (c1 x))).add ((c12 x).mul t17)).reduced hm ok_w105 ok_w17 link67
  have t80 : U x 300000 w123 (((((((0+((b 4)*(b 8)))+((b 5)*(b 7)))+((b 6)*(b 6)))+((b 7)*(b 5)))+((b 8)*(b 4)))+(12*(s 12)))+(12*(((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8)))*(b 4)))) := by
    exact ((((((((c0 x).add (t53.mul t57)).add (t54.mul t56)).add (t55.mul t55)).add (t56.mul t54)).add (t57.mul t53)).add ((c12 x).mul t21)).add ((c12 x).mul (t79.mul t53))).reduced hm ok_w122 ok_w123 link68
  have t81 : U x 300000 w125 ((2*((((((0+((b 5)*(b 8)))+((b 6)*(b 7)))+((b 7)*(b 6)))+((b 8)*(b 5)))+(12*(s 13)))+(12*(((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8)))*(b 5)))))+(12*((b 1)*(((((((0+((b 4)*(b 8)))+((b 5)*(b 7)))+((b 6)*(b 6)))+((b 7)*(b 5)))+((b 8)*(b 4)))+(12*(s 12)))+(12*(((((((((((0+(1*(b 8)))+((b 1)*(b 7)))+((b 2)*(b 6)))+((b 3)*(b 5)))+((b 4)*(b 4)))+((b 5)*(b 3)))+((b 6)*(b 2)))+((b 7)*(b 1)))+((b 8)*1))+(12*(s 8)))*(b 4))))))) := by
    exact (((c2 x).mul (((((((c0 x).add (t54.mul t57)).add (t55.mul t56)).add (t56.mul t55)).add (t57.mul t54)).add ((c12 x).mul t42)).add ((c12 x).mul (t78.mul t54)))).add ((c12 x).mul (t50.mul t80))).reduced hm ok_w124 ok_w125 link69
  have t82 : U x 300000 w109 ((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0))))) := by
    exact (((((((((((c0 x).add (t17.mul t49)).add (t18.mul t46)).add (t19.mul t43)).add (t20.mul t42)).add (t21.mul t21)).add (t42.mul t20)).add (t43.mul t19)).add (t46.mul t18)).add (t49.mul t17)).add ((c12 x).mul (((((c0 x).add (t50.mul t65)).add (t51.mul t64)).add (t52.mul t63)).add (t53.mul t60)))).reduced hm ok_w108 ok_w109 link70
  have t83 : U x 300000 w109 ((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0))))) := by
    exact (((((((((((c0 x).add (t17.mul t49)).add (t18.mul t46)).add (t19.mul t43)).add (t20.mul t42)).add (t21.mul t21)).add (t42.mul t20)).add (t43.mul t19)).add (t46.mul t18)).add (t49.mul t17)).add ((c12 x).mul (((((c0 x).add (t50.mul t65)).add (t51.mul t64)).add (t52.mul t63)).add (t53.mul t60)))).reduced hm ok_w108 ok_w109 link71
  have t84 : U x 300000 w127 (((((((0+((s 12)*(s 16)))+((s 13)*(s 15)))+((s 14)*(s 14)))+((s 15)*(s 13)))+((s 16)*(s 12)))+(12*((((0+((b 5)*(l 3)))+((b 6)*(l 2)))+((b 7)*(l 1)))+((b 8)*(l 0)))))+(12*(((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0)))))*(b 4)))) := by
    exact ((((((((c0 x).add (t21.mul t49)).add (t42.mul t46)).add (t43.mul t43)).add (t46.mul t42)).add (t49.mul t21)).add ((c12 x).mul (((((c0 x).add (t54.mul t65)).add (t55.mul t64)).add (t56.mul t63)).add (t57.mul t60)))).add ((c12 x).mul (t83.mul t53))).reduced hm ok_w126 ok_w127 link72
  have t85 : U x 300000 w129 (12*(2*((2*((((((0+((s 13)*(s 16)))+((s 14)*(s 15)))+((s 15)*(s 14)))+((s 16)*(s 13)))+(12*(((0+((b 6)*(l 3)))+((b 7)*(l 2)))+((b 8)*(l 1)))))+(12*(((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0)))))*(b 5)))))+(12*((b 1)*(((((((0+((s 12)*(s 16)))+((s 13)*(s 15)))+((s 14)*(s 14)))+((s 15)*(s 13)))+((s 16)*(s 12)))+(12*((((0+((b 5)*(l 3)))+((b 6)*(l 2)))+((b 7)*(l 1)))+((b 8)*(l 0)))))+(12*(((((((((((0+((s 8)*(s 16)))+((s 9)*(s 15)))+((s 10)*(s 14)))+((s 11)*(s 13)))+((s 12)*(s 12)))+((s 13)*(s 11)))+((s 14)*(s 10)))+((s 15)*(s 9)))+((s 16)*(s 8)))+(12*((((0+((b 1)*(l 3)))+((b 2)*(l 2)))+((b 3)*(l 1)))+((b 4)*(l 0)))))*(b 4))))))))) := by
    exact ((c12 x).mul ((c2 x).mul (((c2 x).mul (((((((c0 x).add (t42.mul t49)).add (t43.mul t46)).add (t46.mul t43)).add (t49.mul t42)).add ((c12 x).mul ((((c0 x).add (t55.mul t65)).add (t56.mul t64)).add (t57.mul t63)))).add ((c12 x).mul (t82.mul t54)))).add ((c12 x).mul (t50.mul t84))))).reduced hm ok_w128 ok_w129 link73
  have t86 : U x 300000 w113 (0+((l 0)*(l 0))) := by
    exact ((c0 x).add (t60.mul t60)).reduced hm ok_w112 ok_w113 link74
  have t87 : U x 300000 w113 (0+((l 0)*(l 0))) := by
    exact ((c0 x).add (t60.mul t60)).reduced hm ok_w112 ok_w113 link75
  have t88 : U x 300000 w131 ((((0+((l 1)*(l 3)))+((l 2)*(l 2)))+((l 3)*(l 1)))+(12*((0+((l 0)*(l 0)))*(b 4)))) := by
    exact (((((c0 x).add (t63.mul t65)).add (t64.mul t64)).add (t65.mul t63)).add ((c12 x).mul (t87.mul t53))).reduced hm ok_w130 ok_w131 link76
  have t89 : U x 300000 w133 ((2*(((0+((l 2)*(l 3)))+((l 3)*(l 2)))+(12*((0+((l 0)*(l 0)))*(b 5)))))+(12*((b 1)*((((0+((l 1)*(l 3)))+((l 2)*(l 2)))+((l 3)*(l 1)))+(12*((0+((l 0)*(l 0)))*(b 4))))))) := by
    exact (((c2 x).mul ((((c0 x).add (t64.mul t65)).add (t65.mul t64)).add ((c12 x).mul (t86.mul t54)))).add ((c12 x).mul (t50.mul t88))).reduced hm ok_w132 ok_w133 link77
  have nou : u=0 := by
    have he := rows last.r0 last.r1 last.r2
      (((((Uni.read x w134 ok_w134).mul t67).add ((Uni.read x w135 ok_w135).mul t73)).add ((Uni.read x w136 ok_w136).mul t81)).eqMod pg hm ok_w137 link78)
      (((((Uni.read x w134 ok_w134).mul t69).add ((Uni.read x w135 ok_w135).mul t75)).add ((Uni.read x w136 ok_w136).mul t85)).eqMod (c0 x) hm ok_w138 link79)
      (((((Uni.read x w134 ok_w134).mul t71).add ((Uni.read x w135 ok_w135).mul t77)).add ((Uni.read x w136 ok_w136).mul t89)).eqMod (c0 x) hm ok_w139 link80)
    simp only [zero_mul,mul_zero,add_zero,zero_add,mul_eq_zero,hg,false_or] at he
    exact eq_zero_of_pow_eq_zero he
  have nov : v=0 := by
    have he := rows last.r0 last.r1 last.r2
      (((((Uni.read x w140 ok_w140).mul t67).add ((Uni.read x w141 ok_w141).mul t73)).add ((Uni.read x w142 ok_w142).mul t81)).eqMod (c0 x) hm ok_w143 link81)
      (((((Uni.read x w140 ok_w140).mul t69).add ((Uni.read x w141 ok_w141).mul t75)).add ((Uni.read x w142 ok_w142).mul t85)).eqMod (c0 x) hm ok_w144 link82)
      (((((Uni.read x w140 ok_w140).mul t71).add ((Uni.read x w141 ok_w141).mul t77)).add ((Uni.read x w142 ok_w142).mul t89)).eqMod pg hm ok_w145 link83)
    simp only [zero_mul,mul_zero,add_zero,zero_add,mul_eq_zero,hg,false_or] at he
    exact eq_zero_of_pow_eq_zero he
  exact hu.elim (· nou) (· nov)

#print axioms terminal
end MF01.Fibre.Uni
