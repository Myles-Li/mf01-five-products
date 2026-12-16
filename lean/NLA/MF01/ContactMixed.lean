import NLA.MF01.ContactLiftTail

/-! If a low first term is subtracted from the gap, the last
quadratic resultant still couples it to the next quotient. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
namespace Mixed
variable {R F K : Type*} [CommRing R] [CommRing F] [Field K]
variable {B J E Q L : R[X]}

noncomputable def minor (B P Q : R[X]) :=
  (rem8 B P).coeff 6*(rem8 B Q).coeff 5-(rem8 B P).coeff 5*(rem8 B Q).coeff 6

lemma minor_scale (r s : R) :
    minor B (C r*E) (C s*Q)=r*s*minor B E Q := by
  simp only [minor,rem8,coeff_sub,coeff_C_mul]
  ring

lemma minor_map (f : R →+* F) :
    f (minor B E Q)=minor (B.map f) (E.map f) (Q.map f) := by
  simp only [minor,rem8,coeff_sub,coeff_C_mul,coeff_map,map_sub,map_mul]

lemma identity {S : R[X]} (d k : R) :
    resultant2 (rows S B (C (d*k)*L) (C d*E) .sixth) (rows S B (C (d*k)*L) (C d*E) .fifth)=
    d^4*k^2*(k^2*minor B (B^2-S) (L^2)^2-
      4*minor B (B^2-S) E*minor B E (L^2)) := by
  simp only [resultant2,rows,project,mul_pow,← map_pow,minor,rem8,coeff_sub,coeff_C_mul]
  ring

variable {V : ValuationSubring K}
local notation "π" => residue V

lemma compare [CharP (ResidueField V) 13] {S B L E : V[X]} {d k : V}
    (hd : d≠0) (hk : k≠0) (hz : π k=0)
    (hr : resultant2 (rows S B (C (d*k)*L) (C d*E) .sixth)
      (rows S B (C (d*k)*L) (C d*E) .fifth)=0) :
    minor (B.map π) ((B.map π)^2-S.map π) (E.map π)*
      minor (B.map π) (E.map π) ((L.map π)^2)=0 := by
  rw [identity] at hr
  have h := (mul_eq_zero.mp hr).resolve_left (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hk))
  have hm := congrArg π h
  rw [map_sub,map_mul,map_pow,hz,zero_pow (by decide : 2≠0),zero_mul,zero_sub,
      map_zero,neg_eq_zero,map_mul,map_mul,map_ofNat,minor_map,minor_map,
      Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,mul_assoc] at hm
  have h4 : (4:ResidueField V)≠0 := by
    rw [show (4:ResidueField V)=2^2 by ring]
    exact pow_ne_zero _ two_unit13
  exact (mul_eq_zero.mp hm).resolve_left h4

lemma tail_sub (h : TailSpace B L E) (hQ : Q.natDegree≤6) :
    TailSpace B L (E-Q) := by
  refine ⟨h.degL,h.zeroL,h.skewL,(natDegree_sub_le _ _).trans
    (max_le h.degE (hQ.trans (by decide))),?_⟩
  rw [coeff_sub,coeff_sub,coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (by decide : 6<7)),
    coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (by decide : 6<8)),sub_zero,sub_zero,h.skewE]

lemma high_quotient {d : R} (hb : B.natDegree≤8) (ht : B.coeff 8=1)
    (h : TailSpace B L E) (hg : C d∣B*L+E) :
    C d∣L ∧ C d∣E := by
  have hl : C d∣L := by
    apply high_dvd (n:=8) (A:=B) hb (by rw [ht];exact isUnit_one)
    intro i
    by_cases hi : i=0
    · exact .inr (by rw [hi,h.zeroL];exact dvd_zero _)
    left
    have he := (C_dvd_iff_dvd_coeff _ _).mp hg (8+i)
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (show E.natDegree<8+i from
      h.degE.trans_lt (by omega)),add_zero] at he
    exact he
  exact ⟨hl,(dvd_add_right (dvd_mul_of_dvd_right hl B)).mp hg⟩

theorem after_sub [CharP (ResidueField V) 13] {a b : ℕ} (c : IntegralUnit V a b)
    {D A : V[X]} {d k : V}
    (hd : d≠0) (hk : k≠0) (hz : π k=0)
    (hD : D.natDegree≤6) (he : c.S^2-c.P=C d*D+C (d*k)*A) :
    ∃ L E : (ResidueField V)[X], TailSpace c.reduce.B L E ∧ A.map π=c.reduce.B*L+E ∧
      minor c.reduce.B (c.reduce.B^2-c.reduce.S) (D.map π)*
      minor c.reduce.B (D.map π) (L^2)=0 := by
  have hT : TailSpace c.B c.L c.E :=
    ⟨c.prog.degL,c.prog.zeroL,c.prog.skewL,c.prog.degE,c.prog.skewE⟩
  have ht := tail_sub hT ((natDegree_C_mul_le d _).trans hD)
  have hh : c.B*c.L+(c.E-C d*D)=C (d*k)*A := by
    rw [← add_sub_assoc,← c.prog.quotient,he,add_sub_cancel_left]
  obtain ⟨⟨L,hL⟩,⟨E,hE⟩⟩ := high_quotient c.prog.degB c.prog.topB ht
    (show C (d*k)∣_ from ⟨A,hh⟩)
  rw [hL,hE] at ht hh
  have hA : A=c.B*L+E := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (mul_ne_zero hd hk))
    rw [← hh]
    ring
  refine ⟨L.map π,E.map π,(ht.cancel (mul_ne_zero hd hk)).map π,
    by rw [hA,Polynomial.map_add,Polynomial.map_mul];rfl,?_⟩
  have hr := (necessary c.prog.full).2 .sixth .fifth
  have hE' : c.E=C d*(D+C k*E) := by
    rw [mul_add,← mul_assoc,← map_mul,← hE]
    ring
  rw [hL,hE'] at hr
  have h := compare hd hk hz hr
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hz,map_zero,zero_mul,add_zero] at h
  exact h

end Mixed
end MF01.LastGate.ContactLift
