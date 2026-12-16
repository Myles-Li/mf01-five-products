import NLA.MF01.ContactQuarterOrders
import NLA.MF01.ContactQuarterWidth

/-! Outer parameters determine two ramification indices, 3 and 2.
All statements use divisibility in the original valuation ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter
open Local
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

structure Layer (c : IntegralUnit V 12 14) (a w r u : V) (A N : V[X]) : Prop where
  live : a≠0
  small : π a=0
  tiny : π w=0
  ram : (13:V)=a^3*r
  unit : π r≠0
  depth : ∃ v, w^2=a^3*v ∧ π v≠0
  later : ∃ m, w=a*m ∧ π m=0
  value : c.θ=a^13*u
  gap : c.S^2-c.P=C (a^13)*A
  factor : taylor (-1) (Local.block 7 a (a^2*w))∣c.P-C c.θ
  residue : low8 a (a^2*w)=C (a^13)*N
  cubic : π (N.coeff 3)≠0
  sixth : π (N.coeff 6)≠0

theorem Front.layer {c : IntegralUnit V 12 14} {t : ResidueField V}
    (h : Front c t) (ht : t≠0) (ht' : 1+t≠0) (hs : c.reduce.S=oct t^2) :
    ∃ a w r u A N, Layer c a w r u A N := by
  obtain ⟨d,u,a,b,A,L,hd,-,hθ,hg,hp,ha,hL,h3,h6⟩ := h.simultaneous ht ht' hs
  obtain ⟨hf,hm,hz⟩ := read8 a b
  rw [hL,coeff_C_mul] at hf hm hz
  obtain ⟨w,hw,hw0,⟨Z,hZ,hZ0⟩,r,hr,hr0⟩ := bound8 hd ha h3 hf.symm hm.symm hz.symm
  subst b
  have ha' : a≠0 := by
    intro h
    have hh := mul_ne_zero hd (show Z≠0 from fun h => hZ0 (by rw [h,map_zero]))
    exact hh (by rw [← hZ,h,zero_pow (by decide : 13≠0)])
  obtain ⟨z,hz⟩ := ((residue_ne_zero_iff_isUnit Z).mp hZ0).exists_right_inv
  have hd' : d=a^13*z := by rw [hZ,mul_assoc,hz,mul_one]
  have hz' : π z≠0 := fun h => one_ne_zero (by rw [← map_one (π),← hz,map_mul,h,mul_zero])
  have hf' : F8 a (a^2*w)=a^13*(z*L.coeff 7) := by rw [← hf,hd',mul_assoc]
  obtain ⟨v,hv,hv0⟩ := width ha' ha hw0 hf' hr (hr0 h6)
  refine ⟨a,w,r,z*u,C z*A,C z*L,ha',ha,hw0,hr,hr0 h6,⟨v,hv,hv0⟩,
    beyond ha' ha hv,?_,?_,?_,?_,?_,?_⟩
  · rw [hθ,hd',mul_assoc]
  · rw [hg,hd',map_mul,mul_assoc]
  · obtain ⟨Q,hQ⟩ := hp
    refine ⟨taylor (-1) Q,?_⟩
    rw [← taylor_mul,← hQ,taylor_taylor,neg_add_cancel,taylor_zero]
  · rw [hL,hd',map_mul,mul_assoc]
  · rw [coeff_C_mul,map_mul];exact mul_ne_zero hz' h3
  rw [coeff_C_mul,map_mul];exact mul_ne_zero hz' h6

end MF01.LastGate.ContactLift.Quarter
