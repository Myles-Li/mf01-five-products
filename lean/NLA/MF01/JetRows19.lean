import NLA.MF01.JetSeries19

/-! Reversed six-row identities, with a common denominator and explicit
    residual values. The four components of g are encoded in a single
    polynomial of degrees 17, 18 and 19 (the fourth-power condition is
    handled separately). -/
open Polynomial
namespace MF01.JetRadix

variable {R : Type*} [CommRing R]

structure Rows (d : R) (P S B L G : R[X]) (v w : R) : Prop where
  s0 : S.coeff 0=d
  b0 : B.coeff 0=d
  degS : S.natDegree ≤ 16
  degB : B.natDegree ≤ 8
  sq : ∀ i, i<26 → (S^2).coeff i =
    (P*C d+(G*C d+(B*L)*X^20)).coeff i
  fourth : ∀ i, i<10 → (B^2).coeff i=(S*C d).coeff i
  odd : L.coeff 1*(2*d)=B.coeff 1*L.coeff 0 + v*(2*d)
  last : L.coeff 5=w

lemma Rows.unit {d t : R} {P S B L G : R[X]} {v w : R}
    (h : Rows d P S B L G v w) (ht : t*d=1) :
    Rows 1 (P*C t) (S*C t) (B*C t) (L*C t) (G*C t) (v*t) (w*t) := by
  refine ⟨by rw [coeff_mul_C,h.s0,mul_comm,ht],by rw [coeff_mul_C,h.b0,mul_comm,ht],
    ?_,?_,?_,?_,?_,by rw [coeff_mul_C,h.last]⟩
  · exact natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact h.degS)
  · exact natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact h.degB)
  · intro i hi
    rw [mul_pow,← map_pow,coeff_mul_C,h.sq i hi,← coeff_mul_C]
    have hm : C t*C d=(1:R[X]) := by rw [← map_mul,ht,map_one]
    rw [map_one,map_pow]
    congr 1
    linear_combination ((P+G)*C t)*hm
  · intro i hi
    rw [mul_pow,← map_pow,coeff_mul_C,h.fourth i hi,coeff_mul_C,coeff_mul_C,coeff_mul_C]
    linear_combination S.coeff i*t*ht
  · rw [coeff_mul_C,coeff_mul_C,coeff_mul_C]
    linear_combination (t^2)*h.odd + 2*t*(v-L.coeff 1)*ht

end MF01.JetRadix
