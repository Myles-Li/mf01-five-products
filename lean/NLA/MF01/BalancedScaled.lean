import NLA.MF01.BalancedCoordinate

/-! Rescaling keeps both contacts and all rows over the same valuation
    ring. The new primitive pair is normalized after the dilation. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.Balanced

variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V
local notation "ι" => V.subtype

lemma scale_const (P : V[X]) (t d : V) (hP : P.natDegree=32) :
    (P+C t).scaleRoots d=P.scaleRoots d+C (t*d^32) := by
  ext i
  rw [coeff_scaleRoots,natDegree_add_C,coeff_add,coeff_add,coeff_scaleRoots,
    coeff_C,coeff_C,hP]
  by_cases hi : i=0
  · rw [if_pos hi,if_pos hi,hi,Nat.sub_zero,add_mul]
  rw [if_neg hi,if_neg hi,add_zero,add_zero]

lemma reduce_zero (P : V[X]) {d : V} (hd : π d=0) (hp : P.Monic) :
    (P.scaleRoots d).map π=X^P.natDegree := by
  rw [map_scaleRoots _ _ _ (by rw [hp.leadingCoeff,map_one];exact one_ne_zero),
    hd,scaleRoots_zero,(hp.map π).leadingCoeff,hp.natDegree_map,one_smul]

variable (c : LocalData V 13 13) {d k : V}

lemma contacts (d : V) :
    (X+C (c.z*d))^13 ∣ c.P.scaleRoots d+C (c.t*d^32) ∧
    (X-C (c.z*d))^13 ∣ c.P.scaleRoots d-C (c.t*d^32) := by
  have hl := scaleRoots_dvd _ _ (r:=d) c.left
  have hr := scaleRoots_dvd _ _ (r:=d) c.right
  rw [pow_scaleRoots_of_isReduced,X_add_C_scaleRoots,scale_const _ _ _ c.degP] at hl
  rw [pow_scaleRoots_of_isReduced,X_sub_C_scaleRoots,sub_eq_add_neg c.P,← map_neg,
    scale_const _ _ _ c.degP,neg_mul,map_neg,← sub_eq_add_neg] at hr
  exact ⟨hl,hr⟩

lemma sextic_coeff (d : V) (i : ℕ) (hi : i≤6) :
    (c.Q.scaleRoots d).coeff (6-i)=c.Q.coeff (6-i)*d^i := by
  rw [coeff_scaleRoots,degree_Q,Nat.sub_sub_self hi]

def Rows (d : V) : Prop :=
  ∃ s b l e : V[X], PrimitiveRows (c.P.scaleRoots d) s b l e ∧
    s.map ι=dil (ι d) 16 (c.S.map ι) ∧
    b.map ι=dil (ι d) 8 (c.B.map ι) ∧
    l.map ι=dil (ι d) 24 (c.L.map ι) ∧
    e.map ι=dil (ι d) 32 (c.E.map ι)

variable [CharP (ResidueField V) 13]

lemma rows (hd : d≠0) : Rows c d := by
  have h := (c.prog.map ι).full.dilate (show ι d≠0 from fun he => hd (Subtype.ext he))
  rw [dil_monic d (monic_P c) c.degP] at h
  exact h.integral V (unit_two V (p:=13) (by decide))

variable [CharZero K]

lemma scaled_reduce (hk : g c*(ι d)^7=ι k) :
    (c.P.scaleRoots d).map π=frob (π (c.z*d))
      (π k*(π (c.z*d))^12) ((c.Q.scaleRoots d).map π) := by
  rw [integral_output c hk,Polynomial.map_add,Polynomial.map_mul,block_map,block13,
    Polynomial.map_mul,map_C,H_mod,← mul_assoc,← map_mul,frob]

lemma frob_rows (hd : d≠0) (hk : g c*(ι d)^7=ι k) :
    FrobRows (π (c.z*d)) (π k*(π (c.z*d))^12) ((c.Q.scaleRoots d).map π) := by
  obtain ⟨s,b,l,e,h,_⟩ := rows c hd
  have hf := (h.map π).full
  rw [scaled_reduce c hk] at hf
  have hm := (monic_scaleRoots_iff d).mpr (monic_Q c)
  exact ⟨hm.map π,by rw [hm.natDegree_map,natDegree_scaleRoots,degree_Q],_,_,_,_,hf⟩

end MF01.LastGate.Balanced
