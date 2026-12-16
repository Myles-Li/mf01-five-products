import NLA.MF01.TwinsSquareVariation

/-! First variations in both local coordinates. All formulas refer to the
original scaled factors, even when the two translations differ. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {x y u v : V}

structure FirstContact (z : Chart r) (I Z Q : V[X]) (w x y u v : V) : Prop where
  left : ∃ d, ContactRows z.t x y z.P z.U I Z (-4) d
  right : ContactRows z.t u v z.Q z.W (taylor 1 I) (taylor 1 Z+C w) 4 (π (z.U.coeff 3))
  square : AtOrder z.t ((taylor 1 Q).coeff 3-(2*v*(taylor 1 I).coeff 2-z.h^2*z.W.coeff 3))
    (thirdDrift (z.W.map π) (π z.h) (π u) 4 (π (z.U.coeff 3)) (π ((taylor 1 I).coeff 3)))

lemma Measured.first_contact (h : Measured z H 0 I Z Q w) (e : Both z H I x y u v) :
    FirstContact z I Z Q w x y u v := by
  have hb := h.lower
  rw [map_zero,zero_mul] at hb
  have he := C_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right f.liveJ)
  have hp := r.lower.sqP
  have hq := r.lower.sqQ
  have hk := r.lower.product
  simp only [z.lower] at hp hq hk
  have hl : ∃ d, ContactRows z.t x y z.P z.U I Z (-4) d := by
    obtain ⟨q,hq'⟩ := opposite_zero z.fitW (by decide)
    obtain ⟨A,D,hA,hD,ha⟩ := contact_variation z.small he z.fitP z.fitU hq' z.product hq hk
    have h4 : π (r.lower.Q.coeff 1)= -4 := by
      rw [← coeff_map,r.lower.redQ,show (X-1:(ResidueField V)[X])=X+C (-1)
        by simp [sub_eq_add_neg],coeff_X_add_C_pow];norm_num [Nat.choose]
    rw [h4] at ha
    have hh : Window 12 z.t c.S c.B I Z A D := by
      refine ⟨z.live,hA,hD,?_⟩
      rw [← h.full.quotient,← z.gap_eq,sub_sub_cancel];exact c.left
    exact ⟨_,ha.contact hh (by decide) z.small e.left.constant e.left.linear⟩
  have ht := congrArg (taylor (1:V)) z.product
  have hu := congrArg (taylor (1:V)) hp
  have hv := congrArg (taylor (1:V)) hk
  have hj := congrArg (taylor (1:V)) h.square
  simp only [map_sub,taylor_mul,taylor_C,taylor_pow] at ht hu hv hj
  rw [mul_comm (taylor 1 r.upper.P)] at ht
  rw [mul_comm (taylor 1 r.lower.P)] at hv
  obtain ⟨q,hq',hh⟩ := opposite_first z.small z.fitU
  obtain ⟨A,D,hA,hD,ha⟩ := contact_variation z.small he z.fitQ z.fitW hq' ht hu hv
  have h4 : π ((taylor 1 r.lower.P).coeff 1)=4 := by
    rw [← coeff_map,map_taylor,r.lower.redP,taylor_pow,taylor_X,coeff_X_add_C_pow]
    norm_num [Nat.choose]
  rw [h4,hh] at ha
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
  exact ⟨hl,ha.contact he (by decide) z.small e.right.constant e.right.linear,
    ha.square z.live e.right.constant e.right.linear hD hj⟩

end MF01.LastGate.ContactLift.Ends.Twins
