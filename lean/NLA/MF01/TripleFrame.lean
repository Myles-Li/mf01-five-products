import NLA.MF01.EndsTripleDeep
import NLA.MF01.ContactNextScale

/-! Use the actual pair of normalizations simultaneously, retaining
the trace and projection tests. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

structure Frame (c : IntegralUnit V 12 14) where
  d : V
  b : V
  u : V
  A : V[X]
  J : V[X]
  L : V[X]
  E : V[X]
  hd : d≠0
  hb : b≠0
  small : π b=0
  ratio : ∃ k, d=b*k ∧ π k=0
  value : c.θ=d*u
  gap : c.S^2-c.P=C d*A
  lower : c.B^2-c.S=C b*J
  ql : c.L=C d*L
  qe : c.E=C d*E
  live : A.map π≠0
  liveJ : J.map π≠0
  left : X^6∣A.map π
  right : (X-1)^4∣A.map π+C (π u)
  leftJ : X^3∣J.map π
  boundJ : (J.map π).natDegree≤6
  tail : Tail c.reduce.S c.reduce.B (A.map π) (L.map π) (E.map π)
  rem : rem8 c.reduce.B (E.map π)=C (π u)*(X^3*v (ResidueField V))
  off : ¬axis c.reduce.B ((L.map π)^2)
  direction : π u=0 ∨ (axis c.reduce.B (J.map π) ∧ ¬(X-1)^2∣J.map π)
  later : Later c b J E
  delayed : π u=0 → ∃ z : ResidueField V, z≠0 ∧ A.map π=C z*X^6*(X-1)^5*(X+4)
  octic : c.B.map π=X^3*(X-1)^5
  half : c.S.map π=X^6*(X-1)^10
  output : c.P.map π=X^12*(X-1)^20

lemma compare {b b' : V} {J J' : V[X]}
    (he : C b*J=C b'*J') (hn : J'.map π≠0) : b∣b' := by
  by_contra h
  obtain ⟨k,hk⟩ := ((PreValuationRing.iff_dvd_total.mp
    (inferInstance : PreValuationRing V)).total b b').resolve_left h
  have hb' : b'≠0 := by intro hz;exact h (by rw [hz];exact dvd_zero _)
  have hh : π k=0 := by
    by_contra hh
    obtain ⟨l,hl⟩ := ((residue_ne_zero_iff_isUnit k).mp hh).exists_right_inv
    exact h ⟨l,by rw [hk,mul_assoc,hl,mul_one]⟩
  rw [hk,map_mul,mul_assoc] at he
  have he' := mul_left_cancel₀ (C_ne_zero.mpr hb') he
  apply hn
  rw [← he',Polynomial.map_mul,Polynomial.map_C,hh,map_zero,zero_mul]

variable {c : IntegralUnit V 12 14}

theorem frame {t : ResidueField V} (h : Earliest c t) (ht : 1+t=0)
    (hs : c.reduce.S=Quarter.oct t^2) (hp : c.reduce.S^2=c.reduce.P)
    (hh : Refined c) : Nonempty (Frame c) := by
  obtain ⟨d,b,u,A,J,L,E,hd,hb,h0,hu,hg,hj,hl,he,hn,hJ,hx,hy,hjx,hdeg,hT,hr,hq,hc,hf,hz⟩ := hh
  obtain ⟨b',u',A',J',hb',-,-,hg',hj',-,hA',hJ',-⟩ := h.scale
  obtain ⟨k,-,hk,hkd⟩ := Pair.later hb' hd (hg'.symm.trans hg) hn hA'
  obtain ⟨l,hl'⟩ := compare (hj.symm.trans hj') hJ'
  have hratio : ∃ v, d=b*v ∧ π v=0 :=
    ⟨l*k,by rw [hkd,hl',mul_assoc],by rw [map_mul,hk,mul_zero]⟩
  have hB : c.B.map π=X^3*(X-1)^5 := by
    change c.reduce.B=_
    rw [h.octic,Quarter.oct,show t= -1 by linear_combination ht,map_neg,map_one];ring
  have hS : c.reduce.S=X^6*(X-1)^10 := by
    change c.reduce.B=X^3*(X-1)^5 at hB
    rw [hs,← h.octic,hB];ring
  have hP : c.reduce.P=X^12*(X-1)^20 := by rw [← hp,hS];ring
  exact ⟨⟨d,b,u,A,J,L,E,hd,hb,h0,hratio,hu,hg,hj,hl,he,hn,hJ,hx,hy,hjx,hdeg,hT,hr,hq,hc,
    hf,hz,hB,hS,hP⟩⟩

lemma Frame.tiny (f : Frame c) : π f.d=0 := by
  obtain ⟨k,hk,-⟩ := f.ratio
  rw [hk,map_mul,f.small,zero_mul]

end MF01.LastGate.ContactLift.Ends.Triple
