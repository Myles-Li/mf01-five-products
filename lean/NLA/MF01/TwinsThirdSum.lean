import NLA.MF01.TwinsLowerThree

/-! Both first-order cubic corrections, and the exact interpolation identity
which eliminates their potentially earlier common part. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}


lemma cubic_sum {R : Type*} [CommRing R] {J : R[X]} (hd : J.natDegree≤6) :
    J.coeff 3+(taylor 1 J).coeff 3=20*((taylor 1 J).coeff 0-J.coeff 0)-
      10*(J.coeff 1+(taylor 1 J).coeff 1)+4*((taylor 1 J).coeff 2-J.coeff 2) := by
  have he : J=pack 7 J.coeff := by
    ext i
    rw [coeff_pack]
    split
    · rfl
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  rw [congrArg (taylor 1) he]
  simp only [pack,Finset.sum_range_succ,Finset.sum_range_zero,map_add,map_zero,taylor_mul,
    taylor_C,taylor_pow,taylor_X,coeff_add,coeff_C_mul,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  ring

lemma Initial.cubic_shifts (h : Initial z H 0) :
    AtOrder z.t (z.J.coeff 3-(z.U^2-z.P).coeff 3) (-8*z.leftTwo) ∧
    AtOrder z.t ((taylor 1 z.J).coeff 3-(z.W^2-z.Q).coeff 3) (8*innerTwo z.Q z.W) := by
  have hb := h.lower
  rw [map_zero,zero_mul] at hb
  have he := C_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right f.liveJ)
  have hp := r.lower.sqP
  have hq := r.lower.sqQ
  have hk := r.lower.product
  simp only [z.lower] at hp hq hk
  constructor
  · have hl := lower_three z.live z.small he z.fitP z.fitU
      (opposite_zero z.fitQ (by decide)) z.product hq hk z.J_eq
      (by rw [h.left.third,neg_zero])
    have h8 : π (r.upper.Q.coeff 1)= -8 := by
      rw [← coeff_map,r.upper.redQ,show (X-1:(ResidueField V)[X])=X+C (-1)
        by simp [sub_eq_add_neg],coeff_X_add_C_pow];norm_num [Nat.choose]
    rw [h8] at hl
    exact hl
  have ht := congrArg (taylor (1:V)) z.product
  have hu := congrArg (taylor (1:V)) hp
  have hv := congrArg (taylor (1:V)) hk
  have hj := congrArg (taylor (1:V)) z.J_eq
  simp only [map_sub,taylor_mul,taylor_C,taylor_pow] at ht hu hv hj
  rw [mul_comm (taylor 1 r.upper.P)] at ht
  rw [mul_comm (taylor 1 r.lower.P)] at hv
  have hr := lower_three z.live z.small he z.fitQ z.fitW (opposite_one z.fitP)
    ht hu hv hj h.right.third
  have h8 : π ((taylor 1 r.upper.P).coeff 1)=8 := by
    rw [← coeff_map,map_taylor,r.upper.redP,taylor_pow,taylor_X,coeff_X_add_C_pow]
    norm_num [Nat.choose]
  rw [h8] at hr
  exact hr

lemma Chart.cubic_total (z : Chart r) :
    AtOrder z.t (z.J.coeff 3+(taylor 1 z.J).coeff 3) (4*(innerTwo z.Q z.W-z.leftTwo)) := by
  obtain ⟨L,R,h,hL,hR⟩ := z.lower_jets
  refine ⟨20*z.t^2*(R.coeff 0-L.coeff 0)-10*z.t*(L.coeff 1+R.coeff 1)+
    4*(R.coeff 2-L.coeff 2),?_,?_⟩
  · rw [cubic_sum z.degreeJ,h.left 0 (by decide),h.left 1 (by decide),h.left 2 (by decide),
      h.right 0 (by decide),h.right 1 (by decide),h.right 2 (by decide)]
    norm_num;ring
  simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,z.small,zero_pow (by decide : (2:ℕ)≠0),
    zero_mul,mul_zero,sub_zero,zero_add,← coeff_map,hL,hR,innerTwo,Chart.leftTwo]

theorem Initial.cubic_total (h : Initial z H 0) :
    AtOrder z.t ((z.U^2-z.P).coeff 3+(z.W^2-z.Q).coeff 3)
      (-4*(innerTwo z.Q z.W-z.leftTwo)) := by
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := h.cubic_shifts
  obtain ⟨v,hv,hv'⟩ := z.cubic_total
  refine ⟨v-a-b,by linear_combination hv-ha-hb,?_⟩
  rw [map_sub,map_sub,hv',ha',hb'];ring

end MF01.LastGate.ContactLift.Ends.Twins
