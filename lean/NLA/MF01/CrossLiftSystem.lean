import NLA.MF01.CrossLiftDivision
import NLA.MF01.CrossLiftPascal

/-! The first-layer necessary system in the nonzero-constant chart,
    derived from characteristic zero without assuming a discrete valuation. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F]

noncomputable def columns (z : F) (D : F[X]) (α β : F) :=
  C α*D^11-C β*(pascal z*D^2)

structure Necessary (z : F) (D B : F[X]) (α β : F) (T J : F[X]) : Prop where
  nonzero : α≠0 ∨ β≠0
  tests : Tests B (columns z D α β) T J
  parallel : ∀ i : Row, project B (T^2) i=project B (D^2) i*project B (T^2) .sixth

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R Y : V[X]}
  {γ s t u η a b : V}
local notation "π" => residue V

omit [CharP (ResidueField V) 13] in
lemma tests_mod {Z B T J : V[X]} {P : (ResidueField V)[X]} (ht : Tests B Z T J)
    (hz : Z=B*T+J) (hp : X^13∣Z.map π-P) :
    Tests (B.map π) P (T.map π) (J.map π) := by
  refine ⟨?_,natDegree_map_le.trans ht.degT,by rw [coeff_map,ht.zero,map_zero],?_,
    natDegree_map_le.trans ht.degJ,?_⟩
  · rw [hz,Polynomial.map_add,Polynomial.map_mul] at hp
    exact dvd_sub_comm.mp hp
  · have he := congrArg π ht.skewT
    rw [map_mul,map_mul,map_ofNat] at he
    rw [coeff_map,coeff_map,coeff_map,he]
  have he := congrArg π ht.skewJ
  rw [map_mul] at he
  rw [coeff_map,coeff_map,coeff_map,he]

namespace Levels
variable (h : Levels r D H U K R Y γ s t u η a b)
include h

theorem system :
    ∃ T J : V[X], r.L=C η*T ∧ r.E-C (r.z^26)*r.Q=C η*J ∧
      Necessary (π r.z) D (r.B.map π) (π a/(4*(D.coeff 0)^13)) (π b) (T.map π) (J.map π) ∧
      ∃ w : V, ∀ i : Row, q r T i=2*w*e r i-η^2*w^2*j r i := by
  obtain ⟨Z,hZ,hp⟩ := h.scaled_gap
  obtain ⟨T,J,hL,hE,hz,ht⟩ := scaled_quotient h.en hZ
  have hi := h.chart.independent h.nonzero
  refine ⟨T,J,hL,hE,⟨h.visible,tests_mod ht hz ?_,
    h.chart.parallel hi hL h.es h.en⟩,h.chart.lifted_parallel hi hL h.es h.en⟩
  obtain ⟨Q,hQ⟩ := pascal_mod h.pascal
  obtain ⟨P,hP⟩ := hp
  refine ⟨P-C (π b)*Q*D^2,?_⟩
  unfold columns
  linear_combination hP-C (π b)*D^2*hQ

end Levels

theorem Chart.first_layer (h : Chart r D) (hc : D.coeff 0≠0) :
    ∃ α β T J, Necessary (π r.z) D (r.B.map π) α β T J := by
  obtain ⟨H,U,K,R,γ,hh⟩ := h.split
  obtain ⟨Y,s,t,u,η,a,b,hs⟩ := hh.levels hc
  obtain ⟨T,J,-,-,he,-⟩ := hs.system
  exact ⟨_,_,_,_,he⟩

end MF01.LastGate.CrossLift
