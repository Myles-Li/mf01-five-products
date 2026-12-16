import NLA.MF01.TwinsShiftMiddle

/-! First-order response of the left third coefficient at zero residual
center. There is no order assumption on a^13. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a s t k : V} {P U : V[X]} {x y v u : ResidueField V}
variable {m n : V} {d o : ResidueField V}
variable [CharP (ResidueField V) 13]

lemma ShiftPair.shifted_three (h : ShiftPair z a P U)
    (hl : HighCenter (z.P.map π) (z.U.map π) H 0 b) (e : Initial z H 0)
    (l : Chart.Layer z I Z w) (hs : ContactRows z.t m n z.P z.U I Z (-4) d)
    (hv : Values z.t I (z.P.map π) (z.U.map π) H m n) (hn : π n=0)
    (h5 : AtOrder z.t (P.coeff 5) x) (h3 : AtOrder z.t (P.coeff 3) y)
    (h1 : AtOrder z.t (P.coeff 1) v) (ho : AtOrder z.t (oddResponse z.P z.U) o) :
    AtOrder z.t (Z.coeff 2) (middleTwo (z.P.map π) (z.U.map π) H) ∧
    AtOrder z.t (4*(Z.coeff 3-a^13)) (8*(9*b^4*y+9*b^3*v)-2*H*x-
      2*(z.U.map π).coeff 2*o+middleDrift (z.P.map π) (z.U.map π) H (-4) (π (I.coeff 3))) := by
  obtain ⟨N,hN,r2,r3,r5,r6⟩ := hs.move
  have ev := hl.zero_read.even_low
  have hh := (hv.even_remainder ev hn).2.1
  refine ⟨⟨_,r2,by rw [map_add,map_mul,z.small,zero_mul,add_zero,hh]⟩,?_⟩
  have hD := hv.even_drift ev hn z.fitU.degree z.fitU.top e.left.sixth hN
  obtain ⟨h0,h2,_,_,_⟩ := h.axis_map hl
  obtain ⟨hA,_,k,hk⟩ := h.estimate hl h5 h3 h1
  obtain ⟨j,hj,_⟩ := hA
  obtain ⟨f,hf,hf'⟩ := h5
  obtain ⟨g,hg,hg'⟩ := h3
  obtain ⟨p,hp,hp'⟩ := h1
  obtain ⟨q,hq,hq'⟩ := ho
  obtain ⟨m₀,hm⟩ := l.left_four hv.constant hv.linear
  obtain ⟨s₀,h7,_⟩ := e.nextL
  have h9 := h.rows.2.2.1
  rw [hf,hg,hp] at h9
  let L := z.U.coeff 2
  let M := 2*(P.coeff 4*f+P.coeff 6*g+p)-429*a^4*k+
      j*(-336*(z.P^2).coeff 14+32197*a^2)
  refine ⟨8*(P.coeff 0*g+P.coeff 2*p)-2*I.coeff 2*f+(12*a^2-2*L)*q+
      16*a*m₀+(4*L-64*a^2)*(z.t*Z.coeff 5-N.coeff 5)+
      (224*a^3-24*a*L)*(z.t^2*Z.coeff 6-N.coeff 6)-140*a^4*s₀-
      4*a^6*M+4*N.coeff 3,?_,?_⟩
  · have he := h.middle m n (I.coeff 2)
    dsimp only at he
    rw [hf,hg,hp,hq,hm,h7,h9,hk,hj] at he
    unfold M
    linear_combination 4*r3+he+(4*L-64*a^2)*r5+(224*a^3-24*a*L)*r6
  simp only [L,map_add,map_mul,map_pow,map_sub,map_ofNat,h0,h2,hf',hg',hp',hq',h.small,
    hv.second,z.small,← hD,coeff_map]
  ring

end MF01.LastGate.ContactLift.Ends.Twins
