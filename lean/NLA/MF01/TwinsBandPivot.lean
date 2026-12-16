import NLA.MF01.TwinsCenterBand

/-! A unit times thirteen times the fifth power of the translation is
an integral combination of three odd entries of the centered square. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]
section
variable {F G : R[X]} {a : R}

noncomputable def bandPivot (F : R[X]) (a : R) := -1232*F.coeff 14+126720*a^2

lemma CenterBand.pivot (h : CenterBand F G a) :
    bandPivot F a*(13*a^5)=3*G.coeff 9-55*a^2*G.coeff 11+2145*a^4*G.coeff 13 := by
  rw [bandPivot,h.top,h.eleven,h.nine];ring

lemma CenterBand.transfer (h : CenterBand F G a) :
    G.coeff 7-F.coeff 7=a^2*(66*a^2*G.coeff 11-3432*a^4*G.coeff 13+
      (13*a^5)*(-2112*F.coeff 14+214016*a^2)) ∧
    G.coeff 5-(F.coeff 5-6*a*F.coeff 6)=a^2*(21*F.coeff 7+66*a^4*G.coeff 11-
      3861*a^6*G.coeff 13+(13*a^5)*a^2*(-2464*F.coeff 14+247296*a^2)) := by
  rw [h.top,h.eleven,h.seven,h.five];constructor <;> ring

lemma CenterBand.frobenius (h : CenterBand F G a) :
    G.coeff 3-(F.coeff 3-4*a*F.coeff 4+10*a^2*F.coeff 5-20*a^3*F.coeff 6+
      35*a^4*F.coeff 7)=a^6*(G.coeff 9-429*a^4*G.coeff 13+
        (13*a^5)*(-336*F.coeff 14+32197*a^2))-a^13 ∧
    G.coeff 1-(F.coeff 1-2*a*F.coeff 2+3*a^2*F.coeff 3-4*a^3*F.coeff 4+
      5*a^4*F.coeff 5-6*a^5*F.coeff 6+7*a^6*F.coeff 7)=
        a^10*(G.coeff 11-65*a^2*G.coeff 13)+a^13*(-560*F.coeff 14+55552*a^2) := by
  rw [h.top,h.eleven,h.nine,h.three,h.one];constructor <;> ring
end

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V
variable {F G : V[X]} {a s : V} {b : ResidueField V}

lemma CenterBand.estimate [CharP (ResidueField V) 13] (h : CenterBand F G a)
    (ha : π a=0) (hb : π (F.coeff 14)≠0)
    (h9 : AtOrder s (G.coeff 9) b) (h11 : s∣G.coeff 11) (h13 : s∣G.coeff 13) :
    AtOrder s (13*a^5) (b/π (F.coeff 14)) := by
  have hp := Outer.thirteen (R:=ResidueField V)
  have hu : π (bandPivot F a)=3*π (F.coeff 14) := by
    simp only [bandPivot,map_mul,map_add,map_neg,map_pow,map_ofNat,ha]
    linear_combination -95*π (F.coeff 14)*hp
  have hn := hu.trans_ne (mul_ne_zero three_live hb)
  obtain ⟨p,hp,hp'⟩ := h9
  obtain ⟨q,hq⟩ := h11
  obtain ⟨r,hr⟩ := h13
  apply AtOrder.scalar hn (y:=3*p-55*a^2*q+2145*a^4*r)
  · rw [h.pivot,hp,hq,hr];ring
  rw [hu]
  simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,ha,hp']
  field_simp
  ring

lemma CenterBand.orders (h : CenterBand F G a) (ha : π a=0)
    (h5 : s∣13*a^5) (h7 : s∣F.coeff 7) (h11 : s∣G.coeff 11) (h13 : s∣G.coeff 13) :
    AtOrder s (G.coeff 7-F.coeff 7) 0 ∧
    AtOrder s (G.coeff 5-(F.coeff 5-6*a*F.coeff 6)) 0 := by
  obtain ⟨p,hp⟩ := h5
  obtain ⟨q,hq⟩ := h7
  obtain ⟨u,hu⟩ := h11
  obtain ⟨v,hv⟩ := h13
  rw [h.transfer.1,h.transfer.2,hp,hq,hu,hv]
  refine ⟨⟨a^2*(66*a^2*u-3432*a^4*v+p*(-2112*F.coeff 14+214016*a^2)),by ring,?_⟩,
    ⟨a^2*(21*q+66*a^4*u-3861*a^6*v+p*a^2*(-2464*F.coeff 14+247296*a^2)),by ring,?_⟩⟩
  all_goals rw [map_mul,map_pow,ha,zero_pow (by decide : (2:ℕ)≠0),zero_mul]

end MF01.LastGate.ContactLift.Ends.Twins
