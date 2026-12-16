import NLA.MF01.OuterJoin

/-! The second interpolation condition. The degree of the lower
square error is strictly smaller than that of the lifted divisor. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Outer
variable {V : ValuationSubring AlgClosureReal}
variable {R : Type*} [CommRing R] [CharP R 13] {φ : V →+* R}
variable {a w s : V} {c : IntegralUnit V 12 14} {D K Z : V[X]} {t : ResidueField V}
local notation "π" => residue V

noncomputable def secondGap (s w : V) (D K : V[X]) :=
  C (2^13*s^8)*K-X^6*correction s w*D

lemma rewrite_second (ha : a=2*s) (hs : c.S=major a w*D+C (a^13)*K) :
    c.S=minor s w^2*D+C (s^5)*secondGap s w D K := by
  rw [hs,major,ha,minor,secondGap]
  simp only [map_pow,map_mul,map_ofNat]
  have h := correct s w
  rw [map_pow] at h
  linear_combination -X^6*D*h

lemma read_second (hw : Window φ a w) (ha : a=2*s) :
    (secondGap s w D K).map φ= -(X^6*(C (11+7*φ w)*n4 (φ a))*D.map φ) := by
  have h0 : φ (2^13*s^8)=0 := by
    rw [map_mul,map_pow φ s,disappears (hw.half ha).1 8 (by decide),mul_zero]
  rw [secondGap,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,h0,map_zero,
    zero_mul,zero_sub,Polynomial.map_mul,Polynomial.map_mul,hw.corrected ha,
    Polynomial.map_pow,Polynomial.map_X]

variable [CharP (ResidueField V) 13]

lemma second_lift (hw : Window φ a w) (ha : a=2*s) (hs0 : s≠0) (hs1 : π s=0)
    (ht : t≠0) (ht' : 1+t≠0) (hb : c.reduce.B=Quarter.oct t)
    (hs : c.S=major a w*D+C (a^13)*K) :
    ∃ J Z : V[X], c.B^2-c.S=C (s^5)*J ∧ Z.map π=X+C t ∧
      c.B.map φ=(minor s w).map φ*Z.map φ ∧ D.map φ=(Z.map φ)^2 ∧
      X^3*r4 (φ a)∣C (inverse (φ w))*J.map φ-X^6*(Z.map φ)^2*n4 (φ a) := by
  have hm : (minor s w).Monic := (monic_X.pow 3).mul (monoSmall s w)
  have hp : (minor s w).map π=X^3*(X-1)^4 := by
    rw [minor,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,small_zero π hs1]
  obtain ⟨hn,hi⟩ := Pair.product_ne hm hp (by decide)
  have hb' : c.B.map π=(minor s w).map π*(X+C t) := by
    rw [hp];exact hb
  have hc : IsCoprime ((minor s w).map π) (X+C t) := by
    rw [hp];exact outside ht ht' 3 4
  have he := rewrite_second ha hs
  have hd := pow_ne_zero 5 hs0
  have hj : (c.B^2-c.S).natDegree<(minor s w).natDegree := by
    rw [hn];exact c.prog.degJ.trans_lt (by decide)
  obtain ⟨J,hJ⟩ := close_gap hd hm hi (by rw [← he];ring) hj hb' hc
    (W:=D) (A:=secondGap s w D K)
  have he' : c.B^2=minor s w^2*D+C (s^5)*(J+secondGap s w D K) := by
    linear_combination hJ+he
  have hφ : φ (s^5)=0 := by rw [map_pow,disappears (hw.half ha).1 5 (by decide)]
  obtain ⟨Z,L,-,hz,hb'',hD,hi'⟩ := lift_square hd hm hi hφ he' hb' hc
  refine ⟨J,Z,hJ,hz,hb'',hD,?_⟩
  rw [minor,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,hw.little ha,
    Polynomial.map_add,read_second hw ha,hD] at hi'
  have hn' := congrArg (C : R →+* R[X]) (inverse_ok hw.square)
  rw [map_mul,map_one] at hn'
  convert dvd_mul_of_dvd_right hi' (C (inverse (φ w))) using 1
  linear_combination X^6*(Z.map φ)^2*n4 (φ a)*hn'

end MF01.LastGate.ContactLift.Outer
