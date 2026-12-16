import NLA.MF01.TwinsThirdSum

/-! A one-sided reconstruction of the leading coefficient from the right
third jet and the six lower data. No division by two is required. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}


lemma leading_from_right {R : Type*} [CommRing R] {J : R[X]} (hd : J.natDegree≤6) :
    J.coeff 6=(taylor 1 J).coeff 3-10*((taylor 1 J).coeff 0-J.coeff 0)+
      4*J.coeff 1+6*(taylor 1 J).coeff 1+J.coeff 2-3*(taylor 1 J).coeff 2 := by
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

lemma EndJets.lead {J L R : V[X]} {t : V} (a : EndJets J t L R)
    (hd : J.natDegree≤6) (ht : π t=0) :
    AtOrder t (J.coeff 6-(taylor 1 J).coeff 3) (π (L.coeff 2)-3*π (R.coeff 2)) := by
  refine ⟨-10*t^2*(R.coeff 0-L.coeff 0)+4*t*L.coeff 1+6*t*R.coeff 1+
    L.coeff 2-3*R.coeff 2,?_,?_⟩
  · rw [leading_from_right hd,a.left 0 (by decide),a.left 1 (by decide),a.left 2 (by decide),
      a.right 0 (by decide),a.right 1 (by decide),a.right 2 (by decide)]
    norm_num;ring
  simp only [map_mul,map_add,map_sub,map_pow,map_neg,map_ofNat,ht];ring

lemma Initial.lead (h : Initial z H 0) :
    AtOrder z.t (z.J.coeff 6-(z.W^2-z.Q).coeff 3) (z.leftTwo+5*innerTwo z.Q z.W) := by
  obtain ⟨L,R,hr,hL,hR⟩ := z.lower_jets
  obtain ⟨v,hv,hv'⟩ := hr.lead z.degreeJ z.small
  obtain ⟨q,hq,hq'⟩ := h.cubic_shifts.2
  refine ⟨v+q,by linear_combination hv+hq,?_⟩
  rw [map_add,hv',hq',← coeff_map,← coeff_map,hL,hR,Chart.leftTwo,innerTwo];ring

variable [CharP (ResidueField V) 13]

lemma Chart.odd_right (z : Chart r) :
    z.Q.coeff 5= -z.Q.coeff 6*z.Q.coeff 7 ∧
    (z.Q^2).coeff 7=highSlope z.Q*z.Q.coeff 7 ∧
    (z.W^2-z.Q).coeff 3=lowSlope z.Q z.W*z.Q.coeff 7 := by
  have h13 := z.exactR 13 (by decide) (by decide)
  have hd := z.fitQ.degree
  have ht := z.fitQ.top
  have hz (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  rw [sq,conv_n] at h13
  norm_num [Finset.sum_range_succ,ht,hz 9 (by decide),hz 10 (by decide),hz 11 (by decide),
    hz 12 (by decide),hz 13 (by decide)] at h13
  have h5 : z.Q.coeff 5= -z.Q.coeff 6*z.Q.coeff 7 := by
    apply (unit_two V (by decide : 2<13)).mul_right_inj.mp
    linear_combination h13
  have h11 := z.exactR 11 (by decide) (by decide)
  have e7 := (odd_system hd ht (z.exactR 9 (by decide) (by decide)) h11).2
  have e3 := odd_lower (unit_two V (by decide : 2<13)) hd ht h11
    z.fitW.degree z.fitW.top z.stepR
  refine ⟨h5,?_,?_⟩
  · rw [e7,h5,highSlope];ring
  rw [e3,h5,lowSlope];ring

lemma Initial.axis_orders (h : Initial z H 0)
    (a : HighCenter (z.Q.map π) (z.W.map π) H 0 b) :
    AtOrder z.t (z.Q.coeff 7) (12*b) ∧
    AtOrder z.t ((z.W^2-z.Q).coeff 3) (10*b^3) ∧
    AtOrder z.t ((z.U^2-z.P).coeff 3) (4*z.leftTwo-12*b^3) ∧
    AtOrder z.t (z.J.coeff 6) (z.leftTwo-7*b^3) := by
  have ha : Read (z.Q.map π) (z.W.map π) (two 0 b) H 0 := by
    simpa [highCubic,four,two] using a.input
  obtain ⟨h7,h3⟩ := axis_slopes (P:=z.Q) (U:=z.W) ha.short_two
  obtain ⟨_,he,hf⟩ := z.odd_right
  obtain ⟨m,hm,hm'⟩ := h.nextR
  have hp := Outer.thirteen (R:=ResidueField V)
  have hq : AtOrder z.t (z.Q.coeff 7) (12*b) := by
    refine AtOrder.scalar ?_ (he.symm.trans hm) ?_
    · rw [h7,show (9:ResidueField V)=3^2 by norm_num]
      exact mul_ne_zero (pow_ne_zero _ three_live) (pow_ne_zero _ a.live)
    rw [h7,hm',a.upper]
    linear_combination -16*b^5*hp
  refine ⟨hq,?_⟩
  obtain ⟨v,hv,hv'⟩ := hq
  have hr : AtOrder z.t ((z.W^2-z.Q).coeff 3) (10*b^3) := by
    refine ⟨lowSlope z.Q z.W*v,by rw [hf,hv];ring,?_⟩
    rw [map_mul,h3,hv']
    linear_combination 2*b^3*hp
  refine ⟨hr,?_⟩
  obtain ⟨s,hs,hs'⟩ := hr
  obtain ⟨k,hk,hk'⟩ := h.cubic_total
  obtain ⟨l,hl,hl'⟩ := h.lead
  constructor
  · refine ⟨k-s,by linear_combination hk-hs,?_⟩
    rw [map_sub,hk',hs',innerTwo,a.lower]
    linear_combination -2*b^3*hp
  refine ⟨l+s,by linear_combination hl+hs,?_⟩
  rw [map_add,hl',hs',innerTwo,a.lower]
  linear_combination 4*b^3*hp

end MF01.LastGate.ContactLift.Ends.Twins
