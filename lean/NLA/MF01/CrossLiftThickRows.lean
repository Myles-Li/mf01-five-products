import NLA.MF01.CrossLiftBandRead

/-! Five terminal constraints, over a ring where γ² vanishes but
    γ need not vanish. No specialization to residue-field points yet. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift

variable {F : Type*} [CommRing F]

noncomputable def gap (z g f : F) (A M : F[X]) :=
  A^2-C f*(entire z*M+C g*tail z)

noncomputable def packet (z g f : F) (A M B : F[X]) :=
  read B.coeff (gap z g f A M).coeff

structure ThickRows (z g f : F) (H A M B : F[X]) : Prop where
  unit : IsUnit z
  scale : IsUnit f
  small : g^2=0
  degH : H.natDegree≤3
  topH : H.coeff 3=1
  degA : A.natDegree≤12
  degM : M.natDegree≤6
  degB : B.natDegree≤8
  topB : B.coeff 8=1
  high : ∀ i, M.coeff i=(H^2).coeff i+2*g*(H*A).coeff (i+13)
  mid : ∀ i, i<13 → 2*(H*A).coeff i=(C 1).coeff i+
    g*(f*(entire z*M).coeff (i+13)-(A^2).coeff (i+13))
  root : ∀ i, 6 < i → (B^2).coeff i=(X^13*H+C g*A).coeff i
  first : (packet z g f A M B).first=0
  second : (packet z g f A M B).second=0
  terminal : quad B.coeff M.coeff (packet z g f A M B)=(0,0)

lemma Tests.map {P B T J : F[X]} {G : Type*} [CommRing G] (h : Tests B P T J)
    (φ : F →+* G) : Tests (B.map φ) (P.map φ) (T.map φ) (J.map φ) := by
  refine ⟨?_,natDegree_map_le.trans h.degT,by rw [coeff_map,h.zero,map_zero],?_,
    natDegree_map_le.trans h.degJ,?_⟩
  · have hh := Polynomial.map_dvd φ h.low
    rwa [Polynomial.map_pow,map_X,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul] at hh
  · rw [coeff_map,coeff_map,coeff_map,← map_ofNat φ 2,← map_mul,← map_mul,h.skewT]
  rw [coeff_map,coeff_map,coeff_map,← map_mul,h.skewJ]

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R Y : V[X]}
  {γ s t u η a b f : V}
local notation "ρ" => Thick.red V

namespace Levels
variable (h : Levels r D H U K R Y γ s t u η a b)
include h

lemma thick_packet (hk : Correction r K R γ)
    (hf : IsUnit f) (hp : 13=γ^2*f) :
    ∃ T : (Thick V)[X],
      packet (ρ r.z) (ρ γ) (ρ f) (Y.map ρ) (r.Q.map ρ) (r.B.map ρ)=Band.terms T ∧
      quad (r.B.map ρ).coeff (r.Q.map ρ).coeff (Band.terms T)=(0,0) := by
  obtain ⟨T,J,Z,hl,he,-,ht,hz⟩ := h.at_square hp
  have hc : X^13∣Z.map ρ-((Y.map ρ)^2-C (ρ f)*K.map ρ) := by
    have hh := Polynomial.map_dvd ρ hz
    rwa [Polynomial.map_pow,map_X,Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_mul,map_C] at hh
  have hm := ht.map ρ
  refine ⟨T.map ρ,?_,Band.quad_terms _ hm.zero hm.degT
    (natDegree_map_le.trans (Balanced.degree_Q r).le) (h.parallel_thick hf hp hl he)⟩
  have hB : (r.B.map ρ).coeff 8=1 := by rw [coeff_map,r.prog.topB,map_one]
  unfold packet
  rw [← Band.packet hm (natDegree_map_le.trans r.prog.degB) hB]
  apply Band.agree
  intro i hi hi'
  have hd := X_pow_dvd_iff.mp hc i (by omega)
  rw [coeff_sub,sub_eq_zero,coeff_sub,coeff_C_mul,hk.low i hi hi' h.pascal] at hd
  rw [gap,coeff_sub,coeff_C_mul,hd]

end Levels
end MF01.LastGate.CrossLift
