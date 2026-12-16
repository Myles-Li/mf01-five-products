import NLA.MF01.TwinsLiftedPair

/-! At the original endpoints the left correction is twelve times the
fourth coefficient, and the right correction vanishes. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x y u v : V}


variable [CharP (ResidueField V) 13]

lemma Measured.fifth_zeros (h : Measured z H j I Z Q w) (hH : H=0) :
    π ((z.P^2).coeff 5)=0 ∧ π ((z.Q^2).coeff 5)=0 ∧ I.map π=0 := by
  have hl := h.highL
  have hr := h.highR
  rw [Chart.l,hH,mul_zero] at hl
  rw [Chart.q,hH,mul_zero] at hr
  refine ⟨(mul_eq_zero.mp hl).resolve_left two_unit13,(mul_eq_zero.mp hr).resolve_left two_unit13,?_⟩
  obtain ⟨l,m,T,b,e,d,a⟩ := h.affine hH
  obtain ⟨β,hb,_⟩ := a.delay
  rw [a.shape,hb]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_mul π,map_pow π,a.small,
    z.small,zero_pow (by decide : (2:ℕ)≠0),zero_mul,map_zero,add_zero]

lemma Measured.read_left (h : Measured z H j I Z Q w) (hH : H=0)
    (e : Both z H I x y u v) :
    LiftedPair z.t y z.P z.U I (12*((z.P.map π)^2).coeff 4) := by
  obtain ⟨hy,_,_,hx⟩ := e.late h.toLate hH
  obtain ⟨hf,_,hi⟩ := h.fifth_zeros hH
  obtain ⟨A,N,hA,ha,hn⟩ := first_top z.small z.fitP
    (opposite_zero z.fitQ (by decide)) z.product hf
  have hb : c.B-r.lower.P*r.lower.Q=C (z.t^5)*(C z.b*r.lower.K) := by
    simp only [r.lower.product,z.lower,map_mul];ring
  obtain ⟨D,M,hD,hd,hm⟩ := first_bot z.small z.fitU
    (opposite_zero z.fitW (by decide)) hb
  have he : Window 12 z.t c.S c.B I Z A D := by
    refine ⟨z.live,hA,hD,?_⟩
    rw [← h.full.quotient,← z.gap_eq,sub_sub_cancel];exact c.left
  have hh := he.read_pair (by decide) z.small e.left.constant e.left.linear hy hi ha hd
    z.fitU.degree z.fitU.top
  have h8 : π (r.upper.Q.coeff 1)= -8 := by
    rw [← coeff_map,r.upper.redQ,show (X-1:(ResidueField V)[X])=X+C (-1)
      by simp [sub_eq_add_neg],coeff_X_add_C_pow];norm_num [Nat.choose]
  have h4 : π (r.lower.Q.coeff 1)= -4 := by
    rw [← coeff_map,r.lower.redQ,show (X-1:(ResidueField V)[X])=X+C (-1)
      by simp [sub_eq_add_neg],coeff_X_add_C_pow];norm_num [Nat.choose]
  rw [hm,hn,h8,h4,hx,← coeff_map,Polynomial.map_pow] at hh
  convert hh using 1;ring

lemma Measured.read_right (h : Measured z H j I Z Q w) (hH : H=0)
    (e : Both z H I x y u v) :
    LiftedPair z.t v z.Q z.W (taylor 1 I) 0 := by
  obtain ⟨_,hv,hu,_⟩ := e.late h.toLate hH
  obtain ⟨_,hf,hi⟩ := h.fifth_zeros hH
  have hs := congrArg (taylor (1:V)) z.product
  rw [map_sub,taylor_mul,mul_comm (taylor 1 r.upper.P),taylor_mul,taylor_C] at hs
  obtain ⟨A,N,hA,ha,hn⟩ := first_top z.small z.fitQ (opposite_one z.fitP) hs hf
  have hb : c.B-r.lower.P*r.lower.Q=C (z.t^5)*(C z.b*r.lower.K) := by
    simp only [r.lower.product,z.lower,map_mul];ring
  have hb' := congrArg (taylor (1:V)) hb
  rw [map_sub,taylor_mul,mul_comm (taylor 1 r.lower.P),taylor_mul,taylor_C] at hb'
  obtain ⟨D,M,hD,hd,_⟩ := first_bot z.small z.fitW (opposite_one z.fitU) hb'
  have he : Window 14 z.t (taylor 1 c.S) (taylor 1 c.B)
      (taylor 1 I) (taylor 1 Z+C w) A D := by
    refine ⟨z.live,hA,hD,?_⟩
    have ht : c.P-C c.θ=c.S^2-C (z.t^10)*(c.B*I+C (z.t^3)*(Z+C w)) := by
      rw [mul_add (C (z.t^3)),← add_assoc,← h.full.quotient,mul_add (C (z.t^10)),
        ← sub_sub,← z.gap_eq,sub_sub_cancel,h.full.endpoint]
      simp only [map_mul,map_pow];ring
    have hh := Local.shift.mp c.right
    rw [ht,map_sub,taylor_pow,taylor_mul,taylor_C,map_add,taylor_mul,taylor_mul,
      taylor_C,map_add,taylor_C] at hh
    exact hh
  have hh := he.read_pair (by decide) z.small e.right.constant e.right.linear hv
    (by rw [map_taylor,hi,map_zero]) ha hd z.fitW.degree z.fitW.top
  have hz : π ((z.Q^2).coeff 4)=0 := by rw [← coeff_map,Polynomial.map_pow,(h.cases hH).1]
  rw [hn,hu,mul_zero,hz,mul_zero,sub_zero] at hh
  exact hh

end MF01.LastGate.ContactLift.Ends.Twins
