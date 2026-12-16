import NLA.MF01.TwinsShiftScale

/-! A necessary relation between ramification and the true translation
of the left octic. Distinct parameters force 13 to precede the zoom. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a s t k : V} {P U : V[X]} {x y v u : ResidueField V}

structure CubicScale (z : Chart r) (b u : ResidueField V) (a : V) (P U : V[X]) : Prop where
  pair : ShiftPair z a P U
  matrix : ∃ x y v, AtOrder z.t (P.coeff 5) x ∧ AtOrder z.t (P.coeff 3) y ∧
    AtOrder z.t (P.coeff 1) v ∧ ShiftMatrix b u 1 x y v
  reading : AtOrder z.t (13*a^5) (2*(u^3+b^2*u-2*b^3))
  equality : 2*(u^3+b^2*u-2*b^3)=0 ↔ b=u
  distinct : b≠u → a≠0 ∧ (13:V)∣z.t ∧ ¬z.t∣(13:V)

variable [CharP (ResidueField V) 13]

lemma Measured.cubic_scale (h : Measured z H 0 I Z Q w) (hn : H≠0)
    (hl : HighCenter (z.P.map π) (z.U.map π) H 0 b)
    (hr : HighCenter (z.Q.map π) (z.W.map π) H 0 u) :
    ∃ a P U, CubicScale z b u a P U := by
  obtain ⟨a,P,U,ha⟩ := z.shift_pair hl
  have lo := h.left_orders hn hr (by ring) (.inl (by rw [Chart.rhoL,hl.third];norm_num))
  obtain ⟨he,hc⟩ := ha.char_read h.toInitial hl hr lo
  refine ⟨a,P,U,ha,ha.scale h.toInitial hl lo,he,hc,?_⟩
  intro hd
  have hz := mt hc.mp hd
  have ht : ¬z.t∣(13:V) := by
    rintro ⟨q,hq⟩
    apply hz
    exact he.unique ⟨q*a^5,by rw [hq,mul_assoc],
      by rw [map_mul,map_pow,ha.small,zero_pow (by decide : (5:ℕ)≠0),mul_zero]⟩ z.live
  have hm := (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total
      z.t (13:V)
  refine ⟨?_,hm.resolve_left ht,ht⟩
  intro h0
  apply hz
  exact he.unique ⟨0,by rw [h0];ring,map_zero _⟩ z.live

def ShiftedCubicsPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Recovered z H j I Z Q w ∧
      (H=0 → LaterInput z j ∧ ∃ u v l k y, Displacements z j Z w u v l k y) ∧
      (H≠0 → j=0 ∧ FirstOrders z H Q ∧ ∃ a b d u, CubicCenters z H w a b d u ∧
        (a=0 → d=0 → ∃ l P U, CubicScale z b u l P U))

theorem shifted_cubics_pairs (h : RecoveredPairs c) : ShiftedCubicsPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,hs⟩ := only_cubics_pairs h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,?_⟩
  intro hn
  obtain ⟨rfl,ho,a,b,d,u,hc⟩ := hs hn
  refine ⟨rfl,ho,a,b,d,u,hc,?_⟩
  rintro rfl rfl
  exact hh.cubic_scale hn hc.left hc.right

end MF01.LastGate.ContactLift.Ends.Twins
