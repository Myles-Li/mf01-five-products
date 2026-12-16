import NLA.MF01.TwinsPureOdd

/-! At the sixth power of the inner scale the two high readings have
the same leading term, including when it vanishes. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

lemma pure_even_rows {R : Type*} [CommRing R] {P : R[X]}
    (hd : P.natDegree≤8) (ht : P.coeff 8=1) (h10 : (P^2).coeff 10=0) :
    2*(P.coeff 2+P.coeff 3*P.coeff 7+P.coeff 4*P.coeff 6)+(P.coeff 5)^2=0 ∧
    2*(P.coeff 0*P.coeff 6+P.coeff 1*P.coeff 5+P.coeff 2*P.coeff 4)+
      (P.coeff 3)^2=(P^2).coeff 6 := by
  have hz (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  simp only [sq P,conv_n] at h10 ⊢
  norm_num [-mul_eq_zero,Finset.sum_range_succ,ht,hz 9 (by decide),hz 10 (by decide)] at h10 ⊢
  constructor
  · linear_combination h10
  ring

variable [CharP (ResidueField V) 13]

lemma PureInput.high (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    AtOrder (s^6) ((z.P^2).coeff 6) (16*(π v)^2*d^3) ∧
    AtOrder (z.t*s^6) ((z.P^2).coeff 7) (16*(π v)^2*d^3) := by
  have hm : π m*π q=0 := by rw [← map_mul,← n.balance.other,map_pow,n.small];ring
  have hz : (π m)^2*(π q)^2=0 := by rw [← mul_pow,hm];ring
  have he : (s^3*m)^2=s^6*m^2 := by ring
  have he' : z.t*(s^3*m)^2=z.t*s^6*m^2 := by rw [he,mul_assoc]
  rw [n.balance.main,map_mul]
  constructor
  · convert n.data.left6.change he using 1
    rw [map_pow,a.input.even_zero.2.2.1]
    linear_combination -((P.map π)^2).coeff 6*hz
  convert n.data.left7.change he' using 1
  rw [map_pow,a.input.even_zero.2.2.1]
  linear_combination 3*((P.map π)^2).coeff 6*hz

lemma PureInput.even (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    AtOrder (s^6) (z.P.coeff 6) (2*(π v)^2*d) ∧
    AtOrder (s^6) (z.P.coeff 2) (7*(π v)^2*d^2) := by
  obtain ⟨e10,e6⟩ := pure_even_rows z.fitP.degree z.fitP.top (z.exactL 10 (by decide) (by decide))
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩,⟨u,hu,hu'⟩,⟨r,hr,hr'⟩⟩ := a.odd
  obtain ⟨k,hk,hk'⟩ := (a.high n).1
  have h4 := a.base.2.1
  obtain ⟨_,_,ha,hn⟩ := a.pivot
  have ht : z.t^2=s^6*v^2 := by rw [n.balance.cube];ring
  rw [hx,hy,hu] at e10
  rw [hk,hr,hx,hu] at e6
  let L := 2*u*y+x^2
  have he : 2*(z.P.coeff 2+z.P.coeff 4*z.P.coeff 6)+s^6*v^2*L=0 := by
    rw [← ht];unfold L;linear_combination e10
  have h6 : AtOrder (s^6) (z.P.coeff 6) (2*(π v)^2*d) := by
    refine AtOrder.scalar (a:=2*(z.P.coeff 0-(z.P.coeff 4)^2))
      (y:=k-v^2*(2*r*x+u^2-z.P.coeff 4*L)) ?_ ?_ ?_
    · rw [map_mul,map_ofNat,ha];exact mul_ne_zero two_unit13 hn
    · rw [show s^6*(k-v^2*(2*r*x+u^2-z.P.coeff 4*L))=
          s^6*k-z.t^2*(2*r*x+u^2-z.P.coeff 4*L) by rw [ht];ring]
      unfold L;linear_combination e6-z.P.coeff 4*e10
    rw [map_mul π 2 (z.P.coeff 0-(z.P.coeff 4)^2),ha]
    simp only [L,map_sub,map_mul,map_add,map_pow,map_ofNat,hk',h4,hx',hr',hu']
    linear_combination 12*(π v)^2*d^3*(Outer.thirteen (R:=ResidueField V))
  refine ⟨h6,?_⟩
  obtain ⟨c,hc,hc'⟩ := h6
  rw [hc] at he
  refine AtOrder.scalar (a:=2) (y:= -2*z.P.coeff 4*c-v^2*L) ?_ ?_ ?_
  · rw [map_ofNat];exact two_unit13
  · linear_combination he
  simp only [L,map_sub,map_neg,map_mul,map_add,map_pow,map_ofNat,hc',h4,hx',hu']
  linear_combination -6*(π v)^2*d^2*(Outer.thirteen (R:=ResidueField V))

end MF01.LastGate.ContactLift.Ends.Twins
