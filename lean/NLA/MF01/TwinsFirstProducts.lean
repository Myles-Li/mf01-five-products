import NLA.MF01.TwinsFifthLaw

/-! First corrections for a factor viewed from the opposite endpoint.
Keep the two leading terms before applying the residue map. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V
variable {S B I Z A D P Q U W K M N : V[X]} {t x y h : V} {k : ℕ}


lemma shrink_first (ht : π t=0) (Q : V[X]) :
    ∃ N : V[X], Q.comp (C t*X)=C (Q.coeff 0)+C t*N ∧ N.map π=C (π (Q.coeff 1))*X := by
  obtain ⟨F,hF,_⟩ := Window.tail t Q
  refine ⟨C (Q.coeff 1)*X+C t*(X^2*F.comp (C t*X)),?_,?_⟩
  · rw [hF];simp only [map_mul,map_pow];ring
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_C,Polynomial.map_X,ht,map_zero,zero_mul,add_zero]

lemma shrink_unit (ht : π t=0) (hq : t∣Q.coeff 0-1) :
    ∃ (M : V[X]) (b : V), Q.comp (C t*X)=1+C t*M ∧
      M.map π=C (π b)+C (π (Q.coeff 1))*X := by
  obtain ⟨N,hN,hn⟩ := shrink_first ht Q
  obtain ⟨b,hb⟩ := hq
  refine ⟨C b+N,b,?_,?_⟩
  · rw [hN,sub_eq_iff_eq_add.mp hb,map_add,map_mul,map_one];ring
  rw [Polynomial.map_add,hn,Polynomial.map_C]

lemma first_top (ht : π t=0) (hp : Fits t 8 S P) (hq : t∣Q.coeff 0-1)
    (he : A-S*Q=C (t^10)*K) (h5 : π ((P^2).coeff 5)=0) :
    ∃ E N : V[X], A.comp (C t*X)=C (t^8)*E ∧
      E^2=P^2+C t*N ∧ π (N.coeff 5)=2*π (Q.coeff 1)*π ((P^2).coeff 4) := by
  obtain ⟨M,b,hM,hm⟩ := shrink_unit ht hq
  let T := P*M+C t*K.comp (C t*X)
  let E := P+C t*T
  refine ⟨E,(2*P+C t*T)*T,?_,?_,?_⟩
  · rw [sub_eq_iff_eq_add.mp he,add_comp,mul_comp,C_comp,mul_comp,fit_comp hp,hM]
    unfold E T;simp only [map_pow];ring
  · unfold E;ring
  have hu : T.map π=P.map π*(C (π b)+C (π (Q.coeff 1))*X) := by
    unfold T
    rw [Polynomial.map_add,Polynomial.map_mul,hm,Polynomial.map_mul,Polynomial.map_C,ht,
      map_zero,zero_mul,add_zero]
  have hv : ((2*P+C t*T)*T).map π=(P^2).map π*C (2*π b)+
      (P^2).map π*C (2*π (Q.coeff 1))*X := by
    simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_ofNat,ht,map_zero,hu,map_mul,map_ofNat];ring
  rw [← coeff_map,hv,coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_C,coeff_map,coeff_map,h5];ring

lemma first_bot (ht : π t=0) (hp : Fits t 4 S U) (hq : t∣Q.coeff 0-1)
    (he : B-S*Q=C (t^5)*K) :
    ∃ D M : V[X], B.comp (C t*X)=C (t^4)*D ∧ D=U+C t*M ∧ π (M.coeff 5)=π (Q.coeff 1) := by
  obtain ⟨N,b,hN,hn⟩ := shrink_unit ht hq
  let M := U*N+K.comp (C t*X)
  refine ⟨U+C t*M,M,?_,rfl,?_⟩
  · rw [sub_eq_iff_eq_add.mp he,add_comp,mul_comp,C_comp,mul_comp,fit_comp hp,hN]
    unfold M;simp only [map_pow];ring
  have hv : M.map π=U.map π*C (π b)+U.map π*C (π (Q.coeff 1))*X+C ((K.map π).eval 0) := by
    unfold M;rw [Polynomial.map_add,Polynomial.map_mul,hn,map_shrunk ht];ring
  rw [← coeff_map,hv,coeff_add,coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_C,coeff_map,coeff_map,
    hp.top,coeff_eq_zero_of_natDegree_lt (hp.degree.trans_lt (by decide : 4<5)),
    coeff_C,if_neg (by decide),map_zero,map_one];ring

end MF01.LastGate.ContactLift.Ends.Twins
