import NLA.MF01.TwinsThreeProbes

/-! An exact two-row obstruction on the distinct-parameter branch. -/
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

def ProbeTest (z : Chart r) (Z Q : V[X]) (a : V) (b u : ResidueField V) : Prop :=
  ThreeProbes z Z Q b u ∧ ∃ l : V, c.B.coeff 7=4*l ∧
    AtOrder (z.t^2) (4*(l+1+(-z.t*a))) (6*u) ∧
    ∃ p q, (p≠0 ∨ q≠0) ∧
      (⟨firstProbe z.J,firstProbe Z,firstProbe Q⟩ : Quad V).atPair p q=0 ∧
      (⟨movingProbe (-z.t*a) l z.J,movingProbe (-z.t*a) l Z,
        movingProbe (-z.t*a) l Q⟩ : Quad V).atPair p q=0

theorem CubicScale.probe_test (c₀ : CubicScale z b u a P U) (h : Measured z H 0 I Z Q w)
    (e : CubicCenters z H w 0 b 0 u) (hn : b≠u) : ProbeTest z Z Q a b u := by
  obtain ⟨l,m,T,hs⟩ := z.basis
  exact ⟨c₀.probe_rows h e hn,l,hs.exact7,c₀.skew_scale h.toInitial e.right hs.exact7,
    h.common.probe _ hs.exact7 z.degreeJ h.full.degree h.square_degree⟩

def ProbePairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Recovered z H j I Z Q w ∧
      (H=0 → LaterInput z j ∧ ∃ u v l k y, Displacements z j Z w u v l k y) ∧
      (H≠0 → j=0 ∧ FirstOrders z H Q ∧ ∃ a b d u, CubicCenters z H w a b d u ∧
        (a=0 → d=0 → ∃ l P U, CubicScale z b u l P U ∧
          AtOrder z.t (l^13+20*w) (b^4*u*(u-b)*(3*u+8*b)) ∧
          (b≠u → EighthScale z l b u ∧ ProbeTest z Z Q l b u)))

theorem probe_pairs (h : RecoveredPairs c) : ProbePairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,hs⟩ := eighth_pairs h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,?_⟩
  intro hn
  obtain ⟨rfl,ho,a,b,d,u,hc,ha⟩ := hs hn
  refine ⟨rfl,ho,a,b,d,u,hc,?_⟩
  rintro rfl rfl
  obtain ⟨l,P,U,he,hv,hq⟩ := ha rfl rfl
  exact ⟨l,P,U,he,hv,fun ne => ⟨hq ne,he.probe_test hh.toMeasured hc ne⟩⟩

end MF01.LastGate.ContactLift.Ends.Twins
