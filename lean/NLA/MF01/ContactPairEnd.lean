import NLA.MF01.StrictLevels
import NLA.MF01.ContactReadLayer
import NLA.MF01.ContactNextScale
import NLA.MF01.ContactPairObstruction

/-! Exclude the remaining two simple-root parameters by a second
normalization and the original projective resultant. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Pair
open Local
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

theorem exclude (c : IntegralUnit V 12 14) {t : ResidueField V}
    {D : (ResidueField V)[X]} (he : c.reduce.S=T (ResidueField V)*D)
    (hs : c.reduce.S^2=c.reduce.P)
    (hD : D=X*(X-1)*(X-C (t+1))) (ht : t^2-2*t+7=0) (h : ContactLift.Pure c t) : False := by
  obtain ⟨d,u,A,z,hd,hd0,hθ,hg,hu,hz,hA⟩ := h
  have hS : c.reduce.S=X^7*(X-1)^8*(X-C (t+1)) := by rw [he,T,hD];ring
  obtain ⟨a,w,p,b,v,q,hx,ha,hp,hp0,hy,hb,hq,-⟩ :=
    factors c hd hd0 hθ hg hu hz hA hS ht
  have hP : c.reduce.P=(X^7*(X-1)^8*(X-C (t+1)))^2 := by rw [← hs,hS]
  obtain ⟨W,H,hc⟩ := Pair.join c hP (by rw [hθ,map_mul,hd0,zero_mul])
    ha.small hb.small (w:=w) (v:=v) hx hy
  let Q := correction a b v d p q W
  have hQ : Q.map π=C z*base t :=
    correction_zero ha.small hb.small hd0 hp0 hc.image
  obtain ⟨δ,u',f,g,h,s,A',hn,h1,h2,h3,h4,h5,h6,h7⟩ :=
    next_scale (c.S^2-c.P-C d*Q) (F7 a (a^2*w)) (G7 a (a^2*w))
      (F8 b (b^2*v)) (d*p+d*q) c.ne
  obtain ⟨hn',hl,hr⟩ := read_layer hc ht hS ha hb hd hd0 hp hq
    hn h1 h2 h3 h4 h5 h6 h7
  have hc' : C d*(A-Q)=C δ*A' := by rw [mul_sub,← hg,h6]
  obtain ⟨k,hk,hk0,hδ⟩ := later hd hn hc' hn'
    (by rw [Polynomial.map_sub,hQ,hA,sub_self])
  have hg' : c.S^2-c.P=C d*Q+C (d*k)*A' := by
    rw [← hδ,← h6];ring
  exact obstruction c he hD ht hd hk hk0 hz (correction_degree hc.degree)
    hQ hg' hn' hl hr

end MF01.LastGate.ContactLift.Pair
