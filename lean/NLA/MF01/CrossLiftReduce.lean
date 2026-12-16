import NLA.MF01.CrossLiftInput

/-! Recover both square roots on the cubic face, including the
    exact vanishing of the reduced strict quotient L. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] [CharP F 13]

structure Face (z : F) (D S B L E : F[X]) : Prop where
  unit : z≠0
  monic : D.Monic
  degree : D.natDegree=3
  rows : FullRows ((X^26-C (z^26))*D^2) S B L E

namespace Face
variable {z : F} {D S B L E : F[X]} (h : Face z D S B L E)
include h

lemma sq_root : S=X^13*D := by
  let T := X^13*D
  have hm : T.Monic := (monic_X.pow 13).mul h.monic
  have hd : T.natDegree=16 := by
    rw [show T=_ from rfl,(monic_X.pow 13).natDegree_mul h.monic,natDegree_X_pow,h.degree]
  have ht := hm.coeff_natDegree
  rw [hd] at ht
  have ha : (S+T).natDegree=16 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_add_le_of_degree_le h.rows.degS hd.le)
      (by rw [coeff_add,h.rows.topS,ht,one_add_one_eq_two];exact two_unit13)
  have hw : (S^2-T^2).natDegree≤12 := by
    have he : S^2-T^2=(S^2-(X^26-C (z^26))*D^2)-C (z^26)*D^2 := by
      unfold T
      ring
    rw [he]
    exact (natDegree_sub_le _ _).trans (max_le h.rows.degG
      ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,h.degree];decide)))
  have hn : S+T≠0 := ne_zero_of_natDegree_gt (by omega : 0<(S+T).natDegree)
  change S=T
  by_contra hh
  rw [sq_sub_sq,natDegree_mul hn (sub_ne_zero.mpr hh)] at hw
  omega

lemma quotient : L=0 ∧ E=C (z^26)*D^2 := by
  have he := h.rows.quotient
  rw [h.sq_root,show (X^13*D)^2-(X^26-C (z^26))*D^2=C (z^26)*D^2 by ring] at he
  have hl : L=0 := by
    by_contra hn
    have hB : B.natDegree=8 := natDegree_eq_of_le_of_coeff_ne_zero h.rows.degB
      (by rw [h.rows.topB];exact one_ne_zero)
    have hd : (B*L).natDegree≤8 := by
      rw [eq_sub_of_add_eq he.symm]
      exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
        (by rw [natDegree_pow,h.degree];decide)) h.rows.degE)
    have hL : 0<L.natDegree := by
      by_contra! hm
      have hh := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hm)
      rw [h.rows.zeroL,map_zero] at hh
      exact hn hh
    rw [natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<B.natDegree)) hn,hB] at hd
    omega
  rw [hl,mul_zero,zero_add] at he
  exact ⟨hl,he.symm⟩

omit [CharP F 13] in
lemma rev_const : (reflect 3 D).coeff 0=1 := by
  rw [coeff_reflect,revAt_le (by decide : 0≤3),Nat.sub_zero,← h.degree,h.monic.coeff_natDegree]

lemma octic : X^10∣reflect 8 B-(reflect 3 D)^7 := by
  have hb := rev_sq h.rows.degB (by decide : 10≤8+8) h.rows.degJ
  rw [h.sq_root,reflect_mul _ _ (natDegree_X_pow 13).le h.degree.le,
    rev_power,one_mul] at hb
  apply unique_rev
  · rw [coeff_reflect,revAt_le (by decide : 0≤8)]
    exact h.rows.topB
  · have hh := h.rev_const
    rw [coeff_zero_eq_eval_zero] at hh ⊢
    rw [eval_pow,hh,one_pow]
  obtain ⟨Q,hq⟩ := hb
  obtain ⟨R,hr⟩ := unit_thirteen h.rev_const
  refine ⟨Q-X^3*R*reflect 3 D,?_⟩
  rw [← pow_mul,show 7*2=13+1 by decide,pow_succ]
  linear_combination hq-reflect 3 D*hr

lemma ninth : ((reflect 3 D)^7).coeff 9=0 := by
  have he := coeff_dvd_sub h.octic (by decide : 9<10)
  rw [coeff_eq_zero_of_natDegree_lt (natDegree_reflect_le.trans_lt
    (max_lt (by decide : 8<9) (h.rows.degB.trans_lt (by decide))))] at he
  exact he.symm

end Face

lemma Chart.face {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
    {r : LocalData V 13 13} {D : (ResidueField V)[X]} (h : Chart r D) :
    Face (residue V r.z) D (r.S.map (residue V)) (r.B.map (residue V))
      (r.L.map (residue V)) (r.E.map (residue V)) :=
  ⟨h.unit,h.monic,h.degree,h.rows⟩

end MF01.LastGate.CrossLift
