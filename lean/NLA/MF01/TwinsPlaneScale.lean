import NLA.MF01.TwinsMiddlePlane

/-! The quotient dominates the square of the scale when the left quadratic
survives. Independently, a small left cubic sharpens the quadratic basis. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

lemma Unequal.dominant (h : Unequal z H j I Z Q w) (hH : H=0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) (ht : z.leftTwo≠0) :
    z.h≠0 ∧ AtOrder z.h (z.t^2) 0 := by
  obtain ⟨s,v,m,p,q,P,U,n⟩ := h.inner hH h4
  have hp := (mul_eq_zero.mp n.cancel).resolve_right ht
  obtain ⟨hq,_,hn,_⟩ := n.choices.resolve_left (fun he => ht he.2.2)
  obtain ⟨α,ha,hα⟩ := n.data.top
  rw [hp,zero_pow (by decide : (2:ℕ)≠0),zero_mul,sub_zero] at hα
  have hu := (residue_ne_zero_iff_isUnit _).mp
    (hα.trans_ne (mul_ne_zero (pow_ne_zero _ hq) hn))
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  have he : z.t^2=z.h*(u*p^2) := by
    rw [n.balance.fifth.1,ha];linear_combination -(s^3*m)^2*p^2*hu
  exact ⟨fun hz => pow_ne_zero 2 z.live (by rw [he,hz,zero_mul]),
    u*p^2,he,by simp [hp]⟩

lemma Chart.small_third (hu : z.t∣z.U.coeff 3) : z.t^2∣c.B.coeff 3 := by
  obtain ⟨d,hd⟩ := hu
  have hb : c.B-r.lower.P*r.lower.Q=C (z.t^5)*(C z.b*r.lower.K) := by
    simp only [r.lower.product,z.lower,map_mul];ring
  obtain ⟨D,M,hD,hM,_⟩ := third_bot z.small z.fitU
    (opposite_zero z.fitW (by decide)) hb (by rw [hd,map_mul,z.small,zero_mul])
  have he := congrArg (fun F : V[X] => F.coeff 3) hD
  rw [comp_C_mul_X_coeff,coeff_C_mul,hM,coeff_add,coeff_C_mul,hd] at he
  refine ⟨d+M.coeff 3,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 3 z.live)
  linear_combination he

lemma quad_fourth_low {R : Type*} [CommRing R] (l m : R) :
    (quadBase l m^4).coeff 3=(4*l^3+12*l*m)*m := by
  obtain ⟨h2,h1,h0⟩ := quad_top l m
  have h3 := (quad_square l m).2
  rw [show (4:ℕ)=2+2 by decide,pow_add,conv_n]
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,h3]
  simp only [sq,conv_n]
  norm_num [Finset.sum_range_succ,h2,h1,h0]
  ring

lemma Basis.small_constant [CharP (ResidueField V) 13] {l m : V} {T : V[X]}
    (a : Basis z.t c.B l m T) (hu : z.t∣z.U.coeff 3) : z.t^2∣m := by
  obtain ⟨hl,hm⟩ := a.linear_zero (z:=z)
  obtain ⟨d,hd⟩ := Chart.small_third hu
  rw [a.octic,coeff_add,coeff_C_mul,quad_fourth_low] at hd
  have hn : π (4*l^3+12*l*m)≠0 := by
    rw [map_add,map_mul,map_mul,map_pow,hl,hm,mul_zero,add_zero,map_ofNat]
    rw [show (4:ResidueField V)=2^2 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ two_unit13) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨u,he⟩ := ((residue_ne_zero_iff_isUnit _).mp hn).exists_right_inv
  exact ⟨u*(d-T.coeff 3),by linear_combination u*hd-m*he⟩

end MF01.LastGate.ContactLift.Ends.Twins
