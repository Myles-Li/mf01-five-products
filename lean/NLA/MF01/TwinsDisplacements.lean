import NLA.MF01.TwinsLateGeometry

/-! The same two displacement parameters control the residual cubic,
the endpoint difference, and the incidence of the square branches. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

structure Displacements (z : Chart r) (j : ResidueField V) (Z : V[X]) (w : V)
    (u v l k y : ResidueField V) : Prop where
  left : LateRoot (z.P.map π) (z.U.map π) (-j) u v l
  right : LateRoot (z.Q.map π) (z.W.map π) j k 0 y
  thin : k*y=0
  image : Z.map π=border (l^13) (y^13) (π w)
  row : l^13+y^13+20*π w=0
  equal : π w=0 ↔ l+y=0
  pure : j=0 ↔ k=0 ∧ y=0
  quiet : j=0 → QuietShape u v l
  matched : π w=0 → (l=0 ∧ y=0) ∨
    (l≠0 ∧ v=0 ∧ k=0 ∧ y= -l ∧ (l-u)^5=l^5)

theorem LaterInput.displacements [CharP (ResidueField V) 13]
    (h : Recovered z H j I Z Q w) (hh : H=0) (a : LaterInput z j) :
    ∃ u v l k y, Displacements z j Z w u v l k y := by
  obtain ⟨u,v,l,k,y,hl,hr,hk,hz,he⟩ := a.both h hh
  have hw := displacement_zero he
  refine ⟨u,v,l,k,y,hl,hr,hk,hz,he,hw,hr.right_zero hk,?_,?_⟩
  · intro hj
    subst H
    subst j
    have hp := h.marked.resolve_right (not_ne_iff.mpr (h.right.quiet rfl rfl))
    have ht := h.left
    rw [neg_zero] at hl ht
    exact hl.quiet_shape ht hp
  intro heq
  have hs := hw.mp heq
  by_cases h0 : l=0
  · exact .inl ⟨h0,by rwa [h0,zero_add] at hs⟩
  exact .inr ⟨h0,equal_shift hl hr hk hs h0⟩

def HighRight (z : Chart r) (H : ResidueField V) : Prop :=
  (∃ y, y≠0 ∧ ShortTwo (z.Q.map π) (z.W.map π) 0 y ∧
    innerTwo z.Q z.W=7*y^3 ∧ H=10*y^5 ∧ z.rhoR=0) ∨
  (∃ x, x≠0 ∧ ShortTwo (z.Q.map π) (z.W.map π) x (6*x^2) ∧
    innerTwo z.Q z.W=6*x^6 ∧ H=x^10 ∧ z.rhoR=9*x^13)

theorem Catalog.high_right [CharP (ResidueField V) 13]
    (h : Catalog z H j) (hh : H≠0) : HighRight z H := by
  obtain ⟨_,⟨x,y,hr,_⟩,_⟩ := h.early hh
  have hs := h.right
  have hm := monic_of_natDegree_le_of_coeff_eq_one 4 hs.degU hs.topU
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hs.degU (hs.topU.trans_ne one_ne_zero)
  have h7 := hs.vanish 7 le_rfl (by decide)
  obtain ⟨_,hy,he⟩ := hr.factors.high_case hh
  rcases he with rfl|rfl
  · obtain ⟨hb,hn,hρ⟩ := hr.short_two.axis_values hm hd h7
    exact .inl ⟨y,hy,hr.short_two,hb,hs.sixth.symm.trans hn,hρ⟩
  obtain ⟨hb,hn,hρ⟩ := hr.short_two.inclined_values hm hd h7
  exact .inr ⟨x,fun hx => hy (by rw [hx];ring),hr.short_two,hb,hs.sixth.symm.trans hn,hρ⟩

def DisplacedPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Recovered z H j I Z Q w ∧
      (H=0 → LaterInput z j ∧ ∃ u v l k y, Displacements z j Z w u v l k y) ∧
      (H≠0 → HighRight z H)

theorem displaced_pairs [CharP (ResidueField V) 13] (h : RecoveredPairs c) :
    DisplacedPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl⟩ := twelfth_pairs h
  exact ⟨f,g,r,z,H,j,I,Z,Q,w,hh,fun ha =>
    ⟨hl ha,(hl ha).displacements hh ha⟩,hh.high_right⟩

end MF01.LastGate.ContactLift.Ends.Twins
