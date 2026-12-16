import NLA.MF01.TwinsShiftThirteen

/-! Distinct quadratic parameters fix the ramification completely. The
statement keeps the leading units in addition to the orders. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a s t k : V} {P U : V[X]} {x y v u : ResidueField V}

lemma eighth_scale (ht : t≠0) (hc : AtOrder t (13*a^5) x)
    (hd : AtOrder t (a^13) y) (hx : x≠0) :
    AtOrder (13:V) (a^8) (y/x) ∧ AtOrder ((13:V)^13) (t^8) (y^5/x^13) := by
  obtain ⟨m,hm,hm'⟩ := hc
  obtain ⟨n,hn,hn'⟩ := hd
  have hu := hm'.trans_ne hx
  constructor
  · refine AtOrder.scalar hu (y:=n) ?_ ?_
    · apply mul_left_cancel₀ ht
      rw [← mul_assoc,← hm];linear_combination 13*hn
    rw [hm',hn',mul_div_cancel₀ _ hx]
  refine AtOrder.scalar (a:=m^13) (y:=n^5) (by rw [map_pow];exact pow_ne_zero _ hu) ?_ ?_
  · apply mul_left_cancel₀ (pow_ne_zero 5 ht)
    calc
      _ = (t*m)^13 := by ring
      _ = (13:V)^13*(a^13)^5 := by rw [← hm];ring
      _ = _ := by rw [hn];ring
  rw [map_pow,map_pow,hm',hn',mul_div_cancel₀ _ (pow_ne_zero _ hx)]

structure EighthScale (z : Chart r) (a : V) (b u : ResidueField V) : Prop where
  fifth : b^5=u^5
  nonzero : 2*(u^3+b^2*u-2*b^3)≠0
  live : b^4*u*(u-b)*(3*u+8*b)≠0
  middle : AtOrder z.t (a^13) (b^4*u*(u-b)*(3*u+8*b))
  shift : AtOrder (13:V) (a^8) ((b^4*u*(u-b)*(3*u+8*b))/(2*(u^3+b^2*u-2*b^3)))
  zoom : AtOrder ((13:V)^13) (z.t^8) ((b^4*u*(u-b)*(3*u+8*b))^5/(2*(u^3+b^2*u-2*b^3))^13)

variable [CharP (ResidueField V) 13]

lemma CubicScale.eighth (c₀ : CubicScale z b u a P U) (h : Measured z H 0 I Z Q w)
    (e : CubicCenters z H w 0 b 0 u) (hn : b≠u) : EighthScale z a b u := by
  have hf := fifth_equal (e.left.upper.symm.trans e.right.upper)
  have hx := mt c₀.equality.mp hn
  have hy := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 e.left.live)
      e.right.live) (sub_ne_zero.mpr (Ne.symm hn))) (fifth_not_six e.left.live hf)
  obtain ⟨p,hp,hp'⟩ := (e.matchEnds.resolve_left hn).2.2.2
  obtain ⟨q,hq,hq'⟩ := c₀.endpoint h e.left e.right
  have ha : AtOrder z.t (a^13) (b^4*u*(u-b)*(3*u+8*b)) := by
    refine ⟨q-20*p,by linear_combination hq-20*hp,?_⟩
    rw [map_sub,map_mul,hp',mul_zero,sub_zero,hq']
  obtain ⟨h1,h2⟩ := eighth_scale z.live c₀.reading ha hx
  exact ⟨hf,hx,hy,ha,h1,h2⟩

def EighthPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Recovered z H j I Z Q w ∧
      (H=0 → LaterInput z j ∧ ∃ u v l k y, Displacements z j Z w u v l k y) ∧
      (H≠0 → j=0 ∧ FirstOrders z H Q ∧ ∃ a b d u, CubicCenters z H w a b d u ∧
        (a=0 → d=0 → ∃ l P U, CubicScale z b u l P U ∧
          AtOrder z.t (l^13+20*w) (b^4*u*(u-b)*(3*u+8*b)) ∧ (b≠u → EighthScale z l b u)))

theorem eighth_pairs (h : RecoveredPairs c) : EighthPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,hs⟩ := shifted_cubics_pairs h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,?_⟩
  intro hn
  obtain ⟨rfl,ho,a,b,d,u,hc,ha⟩ := hs hn
  refine ⟨rfl,ho,a,b,d,u,hc,?_⟩
  rintro rfl rfl
  obtain ⟨l,P,U,he⟩ := ha rfl rfl
  exact ⟨l,P,U,he,he.endpoint hh.toMeasured hc.left hc.right,he.eighth hh.toMeasured hc⟩

end MF01.LastGate.ContactLift.Ends.Twins
