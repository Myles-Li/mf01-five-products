import NLA.MF01.TwinsBorder

/-! The eighth coefficient of the interpolant cannot disappear
unless the endpoint value and the entire remainder have weight
at least three after the original weight ten is removed. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}


namespace Chart
variable (z : Chart r) {I E : V[X]} [CharP (ResidueField V) 13]

lemma third_scale (he : z.G=c.B*I+E) (hd : E.natDegree≤6) :
    ∃ (w : V) (Z : V[X]), z.v=z.t^3*w ∧ E=C (z.t^3)*Z := by
  obtain ⟨p,a,w,b₁,b₂,b₃,Z,hp,ht,hw,h1,h2,h3,hZ,hn⟩ :=
    Pair.next_scale E z.v 0 0 0 (pow_ne_zero 3 z.live)
  have ha : π a≠0 := by
    intro ha
    obtain ⟨hx,hy⟩ := z.fourth_cuts he hp hZ hw ht
    rw [ha,zero_mul,map_zero,zero_mul,sub_zero] at hx hy
    rw [hZ,natDegree_C_mul hp] at hd
    have hw0 := fourth_value (natDegree_map_le.trans hd) hx hy
    have hz : Z.map π=0 := by
      rw [hw0,map_zero,add_zero] at hy
      apply Outer.agree (n:=6) ((monic_X.pow 4).mul ((Triple.y_monic _).pow 4)) _
        (natDegree_map_le.trans hd) (by simp)
      · rw [sub_zero];exact coprime01.pow.mul_dvd hx hy
      rw [(monic_X.pow 4).natDegree_mul ((Triple.y_monic _).pow 4),natDegree_X_pow,deg_right]
      decide
    have kill (x : V) (hh : (0:V)=p*x) : π x=0 :=
      by rw [(mul_eq_zero.mp hh.symm).resolve_left hp,map_zero]
    simp [kill _ h1,kill _ h2,kill _ h3,hw0,hz,ha] at hn
  obtain ⟨b,hb⟩ := ((residue_ne_zero_iff_isUnit _).mp ha).exists_right_inv
  have hv : z.t^3*b=p := by rw [ht,mul_assoc,hb,mul_one]
  exact ⟨b*w,C b*Z,by rw [hw,← mul_assoc,hv],by rw [hZ,← mul_assoc,← map_mul,hv]⟩

structure Layer (z : Chart r) (I Z : V[X]) (w : V) : Prop where
  quotient : z.G=c.B*I+C (z.t^3)*Z
  degree : Z.natDegree≤6
  value : z.v=z.t^3*w
  endpoint : c.θ=z.t^13*w
  image : Z.map π=border z.rhoL z.rhoR (π w)
  row : z.rhoL+z.rhoR+20*π w=0

theorem layer : ∃ (I Z : V[X]) (w : V), Layer z I Z w := by
  obtain ⟨I,E,he,hd⟩ := z.rem
  obtain ⟨w,Z,hw,hz⟩ := z.third_scale he hd
  have ht := pow_ne_zero 3 z.live
  obtain ⟨hx,hy⟩ := z.fourth_cuts he ht hz hw (mul_one _).symm
  rw [map_one,one_mul] at hx hy
  rw [hz,natDegree_C_mul ht] at hd
  obtain ⟨hi,hr⟩ := border_shape (natDegree_map_le.trans hd) hx hy
  exact ⟨I,Z,w,by rw [he,hz],hd,hw,by rw [z.value,hw,← mul_assoc,← pow_add],hi,hr⟩

end Chart

end MF01.LastGate.ContactLift.Ends.Twins
