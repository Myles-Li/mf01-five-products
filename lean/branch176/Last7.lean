import Rows176
import Point7
namespace MF01.Fibre
open Polynomial
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
variable {F : Type*} [Field F] [CharP F 13]
theorem cornerImpossible {p : Pt F} {S U L E : F[X]} (h : FullRows (output 7 p) S U L E)
    (hz : p.z= -1) (hg : p.g≠0) : False := by
  have hp : FullRows (output (↑(7:ℕ)) p) S U L E := by simpa using h
  have a := equations (T:=7) hp.toSix
  obtain ⟨hc,hd,he,hg'⟩ := cornerChecked.force a hz hg
  have hn : (13:F)=0 := by simpa using CharP.cast_eq_zero F 13
  have hz' : p.z=12 := hz.trans neg12.symm
  have s0 := h.topS
  have b0 := h.topB
  have l4 := h.zeroL
  have s1 : S.coeff 15 = 1 := by
    have hh := a.s1
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz'] at hh
    linear_combination -hh + 246 * hn
  have s2 : S.coeff 14 = 11 := by
    have hh := a.s2
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',s1] at hh
    linear_combination -hh + 6290 * hn
  have s3 : S.coeff 13 = 10 := by
    have hh := a.s3
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',hc,s1,s2] at hh
    linear_combination -hh + 119241 * hn
  have s4 : S.coeff 12 = 2 := by
    have hh := a.s4
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',hc,hd,s1,s2,s3] at hh
    linear_combination -hh + 382405 * hn
  have s5 : S.coeff 11 = 2 := by
    have hh := a.s5
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',hc,hd,he,s1,s2,s3,s4] at hh
    linear_combination -hh + 4905448 * hn
  have s6 : S.coeff 10 = 5 := by
    have hh := a.s6
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',hc,hd,he,hg',s1,s2,s3,s4,s5] at hh
    linear_combination -hh + 15615 * hn
  have s7 : S.coeff 9 = 12 := by
    have hh := a.s7
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',hd,he,s1,s2,s3,s4,s5,s6] at hh
    linear_combination -hh + 102492 * hn
  have s8 : S.coeff 8 = 5 := by
    have hh := a.s8
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',he,s1,s2,s3,s4,s5,s6,s7] at hh
    linear_combination -hh + 68143 * hn
  have s9 : S.coeff 7 = 4 := by
    have hh := a.s9
    simp only [Nat.reduceSub,Nat.cast_ofNat,s1,s2,s3,s4,s5,s6,s7,s8] at hh
    linear_combination -hh + 2468 * hn
  have s10 : S.coeff 6 = 4 := by
    have hh := a.s10
    simp only [Nat.reduceSub,Nat.cast_ofNat,s1,s2,s3,s4,s5,s6,s7,s8,s9] at hh
    linear_combination -hh + 2468 * hn
  have s11 : S.coeff 5 = 11 := by
    have hh := a.s11
    simp only [Nat.reduceSub,Nat.cast_ofNat,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10] at hh
    linear_combination -hh + 1705 * hn
  have s12 : S.coeff 4 = 8 := by
    have hh := a.s12
    simp only [Nat.reduceSub,Nat.cast_ofNat,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11] at hh
    linear_combination -hh + 1828 * hn
  have s13 : S.coeff 3 = 7 := by
    have hh := a.s13
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12] at hh
    linear_combination -hh + 691340711683349 * hn
  have s14 : S.coeff 2 = 8 := by
    have hh := a.s14
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13] at hh
    linear_combination -hh + 315942705237836104 * hn
  have s15 : S.coeff 1 = 3 := by
    have hh := a.s15
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14] at hh
    linear_combination -hh + 8068637446019122185 * hn
  have s16 : S.coeff 0 = 8 := by
    have hh := a.s16
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',hc,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15] at hh
    linear_combination -hh + 152914195312975648756 * hn
  have b1 : U.coeff 7 = 7 := by
    have hh := a.b1
    simp only [Nat.reduceSub,Nat.cast_ofNat,s1] at hh
    linear_combination -hh + 0 * hn
  have b2 : U.coeff 6 = 7 := by
    have hh := a.b2
    simp only [Nat.reduceSub,Nat.cast_ofNat,s2,b1] at hh
    linear_combination -hh + 322 * hn
  have b3 : U.coeff 5 = 8 := by
    have hh := a.b3
    simp only [Nat.reduceSub,Nat.cast_ofNat,s3,b1,b2] at hh
    linear_combination -hh + 638 * hn
  have b4 : U.coeff 4 = 5 := by
    have hh := a.b4
    simp only [Nat.reduceSub,Nat.cast_ofNat,s4,b1,b2,b3] at hh
    linear_combination -hh + 1041 * hn
  have b5 : U.coeff 3 = 1 := by
    have hh := a.b5
    simp only [Nat.reduceSub,Nat.cast_ofNat,s5,b1,b2,b3,b4] at hh
    linear_combination -hh + 1177 * hn
  have b6 : U.coeff 2 = 0 := by
    have hh := a.b6
    simp only [Nat.reduceSub,Nat.cast_ofNat,s6,b1,b2,b3,b4,b5] at hh
    linear_combination -hh + 959 * hn
  have b7 : U.coeff 1 = 11 := by
    have hh := a.b7
    simp only [Nat.reduceSub,Nat.cast_ofNat,s7,b1,b2,b3,b4,b5,b6] at hh
    linear_combination -hh + 613 * hn
  have b8 : U.coeff 0 = 9 := by
    have hh := a.b8
    simp only [Nat.reduceSub,Nat.cast_ofNat,s8,b1,b2,b3,b4,b5,b6,b7] at hh
    linear_combination -hh + 1262 * hn
  have l0 : L.coeff 4 = 7 := by
    have hh := a.l0
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',hd,he,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16] at hh
    linear_combination -hh + 224250384173610323689 * hn
  have l1 : L.coeff 3 = 5 := by
    have hh := a.l1
    simp only [Nat.reduceSub,Nat.cast_ofNat,hz',he,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,b1,l0] at hh
    linear_combination -hh + 147452307401825966319 * hn
  have l2 : L.coeff 2 = 12 := by
    have hh := a.l2
    simp only [Nat.reduceSub,Nat.cast_ofNat,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,b1,b2,l0,l1] at hh
    linear_combination -hh + 113 * hn
  have l3 : L.coeff 1 = 5 := by
    have hh := a.l3
    simp only [Nat.reduceSub,Nat.cast_ofNat,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,b1,b2,b3,l0,l1,l2] at hh
    linear_combination -hh + 201 * hn
  have lz5 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 5))
  have lz6 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 6))
  have lz7 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 7))
  have lz8 := coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt (by decide : 4 < 8))
  have e3 : E.coeff 3 = 9 := by
    have hh := congrArg (fun R : F[X] => R.coeff 3) hp.quotient
    simp only [coeff_sub,expansion,coeff_add,coeff_C_mul,coeff_X_pow] at hh
    norm_num [sq,cmul,Finset.sum_range_succ,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,b0,b1,b2,b3,b4,b5,b6,b7,b8,l0,l1,l2,l3,l4,lz5,lz6,lz7,lz8] at hh
    linear_combination -hh + (-2) * hn
  have e4 : E.coeff 4 = 7 := by
    have hh := congrArg (fun R : F[X] => R.coeff 4) hp.quotient
    simp only [coeff_sub,expansion,coeff_add,coeff_C_mul,coeff_X_pow] at hh
    norm_num [sq,cmul,Finset.sum_range_succ,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,b0,b1,b2,b3,b4,b5,b6,b7,b8,l0,l1,l2,l3,l4,lz5,lz6,lz7,lz8] at hh
    linear_combination -hh + (8) * hn
  have e5 : E.coeff 5 = 1 := by
    have hh := congrArg (fun R : F[X] => R.coeff 5) hp.quotient
    simp only [coeff_sub,expansion,coeff_add,coeff_C_mul,coeff_X_pow] at hh
    norm_num [sq,cmul,Finset.sum_range_succ,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,b0,b1,b2,b3,b4,b5,b6,b7,b8,l0,l1,l2,l3,l4,lz5,lz6,lz7,lz8] at hh
    linear_combination -hh + (17) * hn
  have e6 : E.coeff 6 = 7 := by
    have hh := congrArg (fun R : F[X] => R.coeff 6) hp.quotient
    simp only [coeff_sub,expansion,coeff_add,coeff_C_mul,coeff_X_pow] at hh
    norm_num [sq,cmul,Finset.sum_range_succ,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,b0,b1,b2,b3,b4,b5,b6,b7,b8,l0,l1,l2,l3,l4,lz5,lz6,lz7,lz8] at hh
    linear_combination -hh + (15) * hn
  have e8 : E.coeff 8 = 10 := by
    have hh := congrArg (fun R : F[X] => R.coeff 8) hp.quotient
    simp only [coeff_sub,expansion,coeff_add,coeff_C_mul,coeff_X_pow] at hh
    norm_num [sq,cmul,Finset.sum_range_succ,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,b0,b1,b2,b3,b4,b5,b6,b7,b8,l0,l1,l2,l3,l4,lz5,lz6,lz7,lz8] at hh
    linear_combination -hh + (14) * hn
  obtain ⟨u,v,hu,hv⟩ := h.root
  unfold LastRoot at hv
  have h6 := coeff_eq_zero_of_natDegree_lt (hv.deg.trans_lt (by decide : 4<6))
  have h5 := coeff_eq_zero_of_natDegree_lt (hv.deg.trans_lt (by decide : 4<5))
  have h3 := hv.skew
  norm_num [rem8,lastForm,coeff_C_mul,coeff_sub,coeff_add,sq,cmul,Finset.sum_range_succ,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,b0,b1,b2,b3,b4,b5,b6,b7,b8,l0,l1,l2,l3,l4,lz5,lz6,lz7,lz8,e3,e4,e5,e6,e8] at h6
  have r6 : 0*u^2+9*u*v+6*v^2=0 := by
    linear_combination h6 - ((-89)*u^2+(9)*u*v+(-12)*v^2)*hn
  norm_num [rem8,lastForm,coeff_C_mul,coeff_sub,coeff_add,sq,cmul,Finset.sum_range_succ,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,b0,b1,b2,b3,b4,b5,b6,b7,b8,l0,l1,l2,l3,l4,lz5,lz6,lz7,lz8,e3,e4,e5,e6,e8] at h5
  have r5 : 9*u^2+2*u*v+6*v^2=0 := by
    linear_combination h5 - ((-110)*u^2+(12)*u*v+(-16)*v^2)*hn
  norm_num [rem8,lastForm,coeff_C_mul,coeff_sub,coeff_add,sq,cmul,Finset.sum_range_succ,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,b0,b1,b2,b3,b4,b5,b6,b7,b8,l0,l1,l2,l3,l4,lz5,lz6,lz7,lz8,e3,e4,e5,e6,e8] at h3
  have r3 : 9*u^2+0*u*v+5*v^2=0 := by
    linear_combination h3 - ((473)*u^2+(-46)*u*v+(38)*v^2)*hn
  have zerou : u^2=0 := by
    linear_combination 3*r6+6*r5+10*r3-(11*u^2+3*u*v+8*v^2)*hn
  have zerov : v^2=0 := by
    linear_combination 5*r6+10*r5+3*r3-(9*u^2+5*u*v+8*v^2)*hn
  exact hu.elim (fun h => h (eq_zero_of_pow_eq_zero zerou)) (fun h => h (eq_zero_of_pow_eq_zero zerov))
end MF01.Fibre
