import Rows176
import NLA.MF01.StrictProbe

/-! No assumption of order preservation. In the separated chart the old
Core already contains the two factors needed for a monic quintic. -/
namespace MF01.Fibre
open Polynomial LastGate IsLocalRing
set_option maxHeartbeats 4000000
variable {F : Type*} [Field F] [CharP F 13]

def Exceptional (T : F) : Prop :=
  T=0 ∨ T=2 ∨ T=7 ∨ T=8 ∨ T=9 ∨ T=10 ∨ T=12

noncomputable def unitOutput (a b c d e g : F) : F[X] :=
  X^11*(X-1)^16*quintic a b c d e + C g*(X^26-C 2*X^13)

lemma separate (r : Core F 11 16) (hd : r.d=1) :
    ∃ a b c d e : F, universal r.d r.θ r.D = unitOutput a b c d e (-r.θ) := by
  obtain ⟨hl,hr⟩ : X∣r.D ∧ (X-1)^3∣r.D+C r.θ*X^3 := by
    rcases r.cases with ⟨-,hl,hr⟩|⟨h,-⟩
    · exact ⟨by simpa using hl,hr⟩
    exact (zero_ne_one (h.symm.trans hd)).elim
  have hx : X∣r.D+C r.θ*X^3 :=
    dvd_add hl (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3≠0)) _)
  obtain ⟨Q,hQ⟩ := (coprime01.pow_right (n:=3)).mul_dvd hx hr
  have hn : (C r.θ*X^3).natDegree < r.D.natDegree := by
    apply (natDegree_C_mul_le _ _).trans_lt
    rw [r.degree,natDegree_X_pow]; decide
  have hm := r.monic.add_of_left (degree_lt_degree hn)
  have he := natDegree_add_eq_left_of_natDegree_lt hn
  rw [hQ] at hm he
  have h1 : (X-1:F[X]).Monic := by simpa using monic_X_sub_C (1:F)
  have h2 := (monic_X (R:=F)).mul (h1.pow 3)
  have h3 := h2.of_mul_monic_left hm
  rw [h2.natDegree_mul h3,(monic_X (R:=F)).natDegree_mul (h1.pow 3),
    natDegree_X,deg_right,r.degree] at he
  have h5 : Q.natDegree=5 := by omega
  have hq : Q=quintic (Q.coeff 4) (Q.coeff 3) (Q.coeff 2) (Q.coeff 1) (Q.coeff 0) := by
    have ht := h3.coeff_natDegree
    rw [h5] at ht
    conv_lhs => rw [as_sum_range_C_mul_X_pow' Q (show Q.natDegree<6 by omega)]
    norm_num [Finset.sum_range_succ,quintic,ht]
    ring
  refine ⟨Q.coeff 4,Q.coeff 3,Q.coeff 2,Q.coeff 1,Q.coeff 0,?_⟩
  rw [universal,hd,map_one,unitOutput,← hq,eq_sub_of_add_eq hQ,
    show (X-1:F[X])^16=(X-1)^13*(X-1)^3 from pow_add _ 13 3,frob13,map_neg,map_ofNat]
  ring

omit [CharP F 13] in
lemma normalize {a b c d e g : F} (hz : a-2≠0) {S U L E : F[X]}
    (h : FullRows (unitOutput a b c d e g) S U L E) :
    let z := (a-2)⁻¹
    ∃ S' U' L' E' : F[X], FullRows
      (output (z^2*(b-3)) ⟨z,z^3*c,z^4*d,z^5*e,z^6*g⟩) S' U' L' E' := by
  let z := (a-2)⁻¹
  let Y : F[X] := C (a-2)*X
  have hk : (a-2)*z=1 := mul_inv_cancel₀ hz
  have hY : C z*Y=X := by
    rw [show Y=C (a-2)*X by rfl,← mul_assoc,← map_mul,mul_comm z,hk,map_one,one_mul]
  have ha : z*a=1+2*z := by linear_combination hk
  have hb : z^2*b=z^2*(b-3)+3*z^2 := by ring
  have ht := h.dilate (inv_ne_zero hz)
  rw [dil_comp_unit hk h.degP] at ht
  refine ⟨dil z 16 S,dil z 8 U,dil z 24 L,dil z 32 E,?_⟩
  have heq : C (z^32)*(unitOutput a b c d e g).comp Y =
      output (z^2*(b-3)) ⟨z,z^3*c,z^4*d,z^5*e,z^6*g⟩ := by
    have hq : C z^5*(quintic a b c d e).comp Y =
        quintic (1+2*z) (z^2*(b-3)+3*z^2) (z^3*c) (z^4*d) (z^5*e) := by
      rw [← ha,← hb]
      simp only [quintic,add_comp,mul_comp,pow_comp,X_comp,C_comp,map_mul,map_pow]
      conv_rhs => rw [← hY]
      ring
    simp only [unitOutput,output,add_comp,mul_comp,sub_comp,pow_comp,X_comp,one_comp,C_comp,
      map_mul,map_pow,← hq]
    conv_rhs => rw [← hY]
    ring
  rw [← heq]
  exact ht

def FibreFree (F : Type*) [Field F] : Prop :=
  ∀ (T : F) (p : Pt F) (S U L E : F[X]), p.z≠0 → p.g≠0 →
    FullRows (output T p) S U L E → ¬ Exceptional T

/-- Keep the original witness and its tests. In the separated chart with
distinct values, any quintic in the indicated form passes the new filter. -/
def Filter (r : Core F 11 16) : Prop :=
  r.d=0 ∨ r.θ=0 ∨
    ∃ a b c d e : F, universal r.d r.θ r.D=unitOutput a b c d e (-r.θ) ∧
      (a=2 ∨ ¬ Exceptional (((a-2)⁻¹)^2*(b-3)))

theorem filter (f : FibreFree F) (r : Core F 11 16) : Filter r := by
  by_cases hd : r.d=0
  · exact .inl hd
  by_cases ht : r.θ=0
  · exact .inr (.inl ht)
  obtain ⟨a,b,c,d,e,he⟩ := separate r (r.cases.elim And.left (fun h => (hd h.1).elim))
  refine .inr (.inr ⟨a,b,c,d,e,he,?_⟩)
  by_cases ha : a=2
  · exact .inl ha
  have hz := sub_ne_zero.mpr ha
  have h := r.prog
  rw [he] at h
  obtain ⟨S,U,L,E,hn⟩ := normalize hz h
  exact .inr (f _ _ _ _ _ _ (inv_ne_zero hz)
    (mul_ne_zero (pow_ne_zero 6 (inv_ne_zero hz)) (neg_ne_zero.mpr ht)) hn)

end MF01.Fibre
