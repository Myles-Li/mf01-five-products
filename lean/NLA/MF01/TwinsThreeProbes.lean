import NLA.MF01.TwinsProbeRows

/-! The base row of the two-row test has powers three, seven and
eleven. The translation in the second row has a known second jet. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a s t k : V} {P U : V[X]} {x y v u : ResidueField V}
variable [CharP (ResidueField V) 13]

omit [CharP (ResidueField V) 13] in
lemma HighCenter.square_value {F : Type*} [Field F] [CharP F 13]
    {X Y : F[X]} {b H : F} (a₀ : HighCenter X Y H 0 b) :
    squareReading H X Y=5*b^11 := by
  rw [squareReading,a₀.entry,a₀.upper]
  linear_combination 15*b^11*(Outer.thirteen (R:=F))

structure ThreeProbes (z : Chart r) (Z Q : V[X]) (b u : ResidueField V) : Prop where
  lower : ProbeRows z.t z.J (7*b^3) (7*u^3)
  middle : ProbeRows z.t Z (9*b^7) (9*u^7)
  square : ProbeRows z.t Q (5*b^11) (5*u^11)

theorem CubicScale.probe_rows (c₀ : CubicScale z b u a P U) (h : Measured z H 0 I Z Q w)
    (e : CubicCenters z H w 0 b 0 u) (hn : b≠u) : ThreeProbes z Z Q b u := by
  have hw := (e.matchEnds.resolve_left hn).2.2.2
  have hr := h.first_orders.axis u e.right
  obtain ⟨m,n,p,q,he⟩ := h.endpoints
  constructor
  · obtain ⟨L,R,hj,hL,hR⟩ := z.lower_jets
    have h6 := hr.leadJ
    rw [Chart.leftTwo,e.left.lower] at h6
    exact hj.probe_rows z.degreeJ z.small (by rw [← coeff_map,hL,e.left.lower])
      (by rw [← coeff_map,hR,e.right.lower]) h6
  · obtain ⟨L,R,hj⟩ := h.middle_jets
    obtain ⟨h2,_⟩ := c₀.left_value h he e.left e.right
    obtain ⟨r2,r3⟩ := (h.first_contact he).axis_middle h he e.right
    norm_num only [coeff_add,coeff_C,if_false,add_zero] at r2 r3
    exact hj.probe_rows h.full.degree z.small hw h2 r2
      (hj.last h.full.degree z.small hw h2 r2 r3)
  obtain ⟨L,R,hj,hL,hR⟩ := h.square_jets he
  obtain ⟨hl,hu⟩ := h.square_two he hL hR
  have h6 := hr.leadQ
  rw [e.left.square_value] at hl h6
  rw [e.right.square_value] at hu h6
  exact hj.probe_rows h.square_degree z.small hl hu h6

lemma CubicScale.skew_scale {l : V} (c₀ : CubicScale z b u a P U)
    (h : Initial z H 0) (hr : HighCenter (z.Q.map π) (z.W.map π) H 0 u)
    (hl : c.B.coeff 7=4*l) :
    AtOrder (z.t^2) (4*(l+1+(-z.t*a))) (6*u) := by
  obtain ⟨k,hk,hk'⟩ := (h.axis_orders hr).1
  have hm := coeff_eq_zero_of_natDegree_lt (z.stepR.trans_lt (by decide : 3<7))
  rw [coeff_sub,sq,(leading_pair z.fitW.degree z.fitW.degree).2,z.fitW.top,hk] at hm
  have he := z.seventh_exact
  rw [hl,c₀.pair.shiftU] at he
  apply AtOrder.scalar (a:=2) (y:=k+2*z.t^3*(z.b*r.lower.K.coeff 7))
  · rw [map_ofNat];exact two_unit13
  · linear_combination 2*he+z.t*hm
  simp only [map_add,map_mul,map_pow,map_ofNat,hk',z.small];ring

end MF01.LastGate.ContactLift.Ends.Twins
