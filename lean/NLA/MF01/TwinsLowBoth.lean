import NLA.MF01.TwinsLowWindow

/-! The first two right rows are enough. No bound or nonvanishing
assumption is made on the third row at one. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V} {x y u v : V}


variable [CharP (ResidueField V) 13]

lemma Silent.right_short (h : Silent z H j I Z Q w) (hH : H=0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) : shortThree z.t (taylor 1 Z) 0 := by
  obtain ⟨x,y,u,v,e⟩ := h.endpoints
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
  have hh := (he.low_read (by decide) z.small e.right.constant e.right.linear hv
    (by rw [map_taylor,hi,map_zero]) ha hd).1
  have hq := (h.even_form hH h4).2.1
  have hz : π ((z.Q^2).coeff 2)=0 := by
    rw [← coeff_map,Polynomial.map_pow,hq,← pow_mul,coeff_X_pow,if_neg (by decide)]
  rw [hu,mul_zero,hz,sub_zero] at hh
  unfold shortThree at hh
  norm_num only [coeff_add,coeff_C,if_false,add_zero] at hh
  exact hh

lemma SixInput.reading (a : SixInput z b) (h : Silent z H j I Z Q w) (hH : H=0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) (e : Both z H I x y u v) :
    shortThree z.t Z (2*b^7) ∧
      AtOrder z.t (Z.coeff 3-(z.P^2).coeff 3+z.U.coeff 3*x+
        z.U.coeff 2*y+z.U.coeff 1*I.coeff 2) (312*b^7) := by
  obtain ⟨hy,_,_,hx⟩ := e.late h.toLate hH
  obtain ⟨_,_,hi⟩ := h.fifth_zeros hH
  obtain ⟨k,hk,_⟩ := a.cubics.1
  have hf : π ((z.P^2).coeff 3)=0 := by rw [hk,map_mul,z.small,zero_mul]
  obtain ⟨A,N,hA,ha,hn⟩ := third_top z.small z.fitP
    (opposite_zero z.fitQ (by decide)) z.product hf
  have hb : c.B-r.lower.P*r.lower.Q=C (z.t^5)*(C z.b*r.lower.K) := by
    simp only [r.lower.product,z.lower,map_mul];ring
  obtain ⟨D,M,hD,hd,hm⟩ := third_bot z.small z.fitU
    (opposite_zero z.fitW (by decide)) hb (h.even_cubics hH h4).1
  have he : Window 12 z.t c.S c.B I Z A D := by
    refine ⟨z.live,hA,hD,?_⟩
    rw [← h.full.quotient,← z.gap_eq,sub_sub_cancel];exact c.left
  have hh := he.low_read (by decide) z.small e.left.constant e.left.linear hy hi ha hd
  have h8 : π (r.upper.Q.coeff 1)= -8 := by
    rw [← coeff_map,r.upper.redQ,show (X-1:(ResidueField V)[X])=X+C (-1)
      by simp [sub_eq_add_neg],coeff_X_add_C_pow];norm_num [Nat.choose]
  have hq : π (r.lower.Q.coeff 1)= -4 := by
    rw [← coeff_map,r.lower.redQ,show (X-1:(ResidueField V)[X])=X+C (-1)
      by simp [sub_eq_add_neg],coeff_X_add_C_pow];norm_num [Nat.choose]
  obtain ⟨_,_,h2,hu⟩ := a.input.cubic_six
  rw [← Polynomial.map_pow,coeff_map] at h2
  rw [coeff_map] at hu
  rw [hm,hn,h8,hq,hx,a.input.even_six.2.2.1,hu,h2] at hh
  convert hh using 2
  · linear_combination 8*b^7*(Outer.thirteen (R:=ResidueField V))
  ring

end MF01.LastGate.ContactLift.Ends.Twins
