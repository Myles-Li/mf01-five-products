import NLA.MF01.TwinsCuts

/-! The complete remainder bound descends after removing a
multiple of the octic and cancelling a nonzero scalar. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {R : Type*} [CommRing R]

def Remainder (B A : R[X]) : Prop := ∃ I E : R[X], A=B*I+E ∧ E.natDegree≤6

lemma Remainder.remove {A B W : R[X]} (h : Remainder B A) (he : B∣A-W) :
    Remainder B W := by
  obtain ⟨I,E,hI,hE⟩ := h
  obtain ⟨T,hT⟩ := he
  exact ⟨I-T,E,by linear_combination hI-hT,hE⟩

lemma Remainder.reduce {F : Type*} [CommRing F] {A B : R[X]} (h : Remainder B A)
    (m : R →+* F) : Remainder (B.map m) (A.map m) := by
  obtain ⟨I,E,hI,hE⟩ := h
  exact ⟨I.map m,E.map m,by rw [hI,Polynomial.map_add,Polynomial.map_mul],
    natDegree_map_le.trans hE⟩

lemma Remainder.cancel [IsDomain R] {B A : R[X]} {p : R}
    (h : Remainder B (C p*A)) (hp : p≠0) (hd : B.natDegree≤8) (ht : B.coeff 8=1) :
    Remainder B A := by
  obtain ⟨I,E,hI,hE⟩ := h
  have hi : C p∣I := by
    apply high_dvd (n:=8) (A:=B) hd (by rw [ht];exact isUnit_one)
    intro i
    have he := congrArg (fun W : R[X] => W.coeff (8+i)) hI
    rw [coeff_C_mul,coeff_add,coeff_eq_zero_of_natDegree_lt
      (hE.trans_lt (by omega : 6<8+i)),add_zero] at he
    exact .inl ⟨_,he.symm⟩
  obtain ⟨J,hJ⟩ := hi
  have he : E=C p*(A-B*J) := by rw [hJ] at hI;linear_combination -hI
  rw [he,natDegree_C_mul hp] at hE
  exact ⟨J,A-B*J,by ring,hE⟩

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

namespace Chart
variable (z : Chart r)

lemma rem : Remainder c.B z.G := by
  apply Remainder.cancel (p:=z.t^10) _ (pow_ne_zero _ z.live) c.prog.degB c.prog.topB
  rw [← z.gap_eq,c.prog.quotient]
  refine ⟨c.L+C (c.E.coeff 8),rem8 c.B c.E,by unfold rem8;ring,?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [rem8,coeff_sub,coeff_C_mul]
  by_cases he : i=7
  · rw [he,c.prog.skewE,mul_comm,sub_self]
  by_cases he' : i=8
  · rw [he',c.prog.topB,mul_one,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (c.prog.degE.trans_lt (by omega : 8 < i)),
    coeff_eq_zero_of_natDegree_lt (c.prog.degB.trans_lt (by omega : 8 < i)),mul_zero,sub_zero]

lemma move {p h a : V} {Z : V[X]} (hp : p≠0) (ht : z.t=p*a)
    (hz : z.G-C h*(X^6*(X-1)^6)=C p*Z) : Remainder (X^4*(X-1)^4) (Z.map π) := by
  obtain ⟨N,hB,hN,_⟩ := z.firstB
  let W := Z-C h*C a*N*(X^2*(X-1)^2)
  have hd : c.B∣z.G-C p*W := by
    refine ⟨C h*(X^2*(X-1)^2),?_⟩
    rw [hB,ht,map_mul]
    unfold W;linear_combination hz
  have hR := ((z.rem.remove hd).cancel hp c.prog.degB c.prog.topB).reduce π
  rw [f.octic] at hR
  apply hR.remove
  obtain ⟨M,hM⟩ := hN
  simp only [W,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_one,hM]
  exact ⟨-((C h).map π)*((C a).map π)*M*X*(X-1),by ring⟩

end Chart
end MF01.LastGate.ContactLift.Ends.Twins
