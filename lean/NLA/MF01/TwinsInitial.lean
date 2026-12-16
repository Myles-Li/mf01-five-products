import NLA.MF01.TwinsSide

/-! Two octics and two quartics in the residue field. The octics
cannot both be pure powers even though the two global errors
were included when selecting the common scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins

lemma Side.pure {F : Type*} [Field F] [CharP F 13] {P U : F[X]} {H j : F} {k : ℕ}
    (h : Side k P U H j) (hp : P=X^8) : U=X^4 ∧ H=0 ∧ j=0 := by
  have hm := monic_of_natDegree_le_of_coeff_eq_one 4 h.degU h.topU
  have hn := natDegree_eq_of_le_of_coeff_ne_zero h.degU (h.topU.trans_ne one_ne_zero)
  have hu : U=X^4 := by
    apply unique_part two_unit13 hm hn (monic_X.pow 4) (natDegree_X_pow 4)
    rw [← pow_mul,show (4:ℕ)*2=8 by decide,← hp]
    exact h.step.trans_lt (by decide)
  refine ⟨hu,?_,?_⟩
  · rw [← h.sixth,hp,← pow_mul,coeff_X_pow,if_neg (by decide)]
  rw [← h.third,hu,hp,← pow_mul,show (4:ℕ)*2=8 by decide,sub_self,coeff_zero]

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

structure Initial (z : Chart r) (H j : ResidueField V) : Prop where
  delayed : ∃ q, c.θ=z.t^10*q ∧ π q=0
  upper : C (π z.a)*f.A.map π=C H*(X^6*(X-1)^6)
  lower : C (π z.b)*f.J.map π=C j*(X^3*(X-1)^3)
  left : Side 12 (z.P.map π) (z.U.map π) H (-j)
  right : Side 14 (z.Q.map π) (z.W.map π) H j
  nextL : ∃ v, (z.P^2).coeff 7=z.t*v ∧ π v=H*10
  nextR : ∃ v, (z.Q^2).coeff 7=z.t*v ∧ π v=H*(-10)
  marked : z.P.map π≠X^8 ∨ z.Q.map π≠X^8

variable [CharP (ResidueField V) 13]

theorem initial (z : Chart r) : ∃ H j, Initial z H j := by
  obtain ⟨_,H,hH⟩ := z.shapeA
  obtain ⟨j,hj⟩ := z.shapeJ
  obtain ⟨hl,hr⟩ := z.high_read hH
  obtain ⟨hl',hr'⟩ := z.low_read hj
  obtain ⟨hP,h7⟩ := side_of (H:=H) (j:=-j) (l:=10) (by decide)
    z.fitP z.fitU z.stepL z.highL z.lowL
    (by rw [Polynomial.map_mul,Polynomial.map_C,hl,map_ofNat])
    (by rw [Polynomial.map_mul,Polynomial.map_C,hl'])
  obtain ⟨hQ,h7'⟩ := side_of (H:=H) (j:=j) (l:= -10) (by decide)
    z.fitQ z.fitW z.stepR z.highR z.lowR (by
      rw [map_taylor,map_one,Polynomial.map_mul,Polynomial.map_C,hr,
        taylor_mul,taylor_C,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_one,
        map_one,add_sub_cancel_right,map_sub,taylor_one,taylor_mul,map_sub,taylor_X,
        taylor_one,map_one,add_sub_cancel_right,map_neg]
      rw [show (10:(ResidueField V)[X])=C 10 by rw [map_ofNat],taylor_C];ring)
    (by rw [map_taylor,map_one,Polynomial.map_mul,Polynomial.map_C,hr',taylor_mul,
      taylor_C,taylor_pow,map_sub,taylor_X,taylor_one,map_one,add_sub_cancel_right])
  refine ⟨H,j,z.delayed,hH,hj,hP,hQ,h7,h7',?_⟩
  by_contra! hn
  obtain ⟨hU,_,_⟩ := hP.pure hn.1
  obtain ⟨hW,hH0,hj0⟩ := hQ.pure hn.2
  rw [hH0,map_zero,zero_mul] at hH
  rw [hj0,map_zero,zero_mul] at hj
  have ha := C_eq_zero.mp ((mul_eq_zero.mp hH).resolve_right f.live)
  have hb := C_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right f.liveJ)
  rcases z.seen with h|h|h|h|h|h
  · rw [h,map_one] at ha;exact one_ne_zero ha
  · rw [h,map_one] at hb;exact one_ne_zero hb
  · exact h hn.1
  · exact h hn.2
  · exact h hU
  exact h hW

def Scaled (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r) (H j : ResidueField V), Initial z H j

theorem scale (h : Earliest c 0)
    (hs : c.reduce.S=(X^4*(X-1)^4)^2) (hp : c.reduce.P=X^16*(X-1)^16) : Scaled c := by
  obtain ⟨f⟩ := frame h hs hp
  obtain ⟨g⟩ := blocks f
  obtain ⟨r⟩ := roots g
  obtain ⟨z⟩ := chart r
  exact ⟨f,g,r,z,initial z⟩

end MF01.LastGate.ContactLift.Ends.Twins
