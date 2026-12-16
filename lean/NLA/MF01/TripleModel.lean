import NLA.MF01.TripleChoice

/-! A finite-degree model of the normalized right cluster. Retain
the valuation-ring data for singular directions. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {F : Type*} [Field F]

structure Model (P Q W : F[X]) (d : F) : Prop where
  degP : P.natDegree=10
  topP : P.coeff 10=1
  degQ : Q.natDegree=5
  topQ : Q.coeff 5=1
  nontrivial : P≠X^10
  minW : 4≤W.natDegree
  maxW : W.natDegree≤5
  gap : X^14∣P^2-C d*W
  differential : X^13∣wr P W
  lower : (Q^2-P).natDegree≤3
  either : W.coeff 4=Q.coeff 4*W.coeff 5 ∨ (Q^2-P).natDegree≤1

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

theorem Layer.model (h : Layer z) :
    Model (z.P.map π) (z.Q.map π) (h.W.map π) (π h.δ) := by
  have hp : (z.P.map π).coeff 10=1 := by rw [coeff_map,z.first.top,map_one]
  have hq : (z.Q.map π).coeff 5=1 := by rw [coeff_map,z.second.top,map_one]
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans z.first.degree)
    (hp.trans_ne one_ne_zero)
  have he := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans z.second.degree)
    (hq.trans_ne one_ne_zero)
  have ha := h.choice
  rw [Chart.step,Polynomial.map_sub,Polynomial.map_pow] at ha
  have hc := z.contact
  rw [h.factor] at hc
  refine ⟨hd,hp,he,hq,?_,h.atLeast,h.atMost,?_,?_,ha.1,ha.2⟩
  · intro hx
    have hl := ha.1
    rw [hx,show (10:ℕ)=5*2 by decide,pow_mul] at hl
    apply z.marked.resolve_left (not_not.mpr hx)
    exact unique_part two_unit13 (monic_of_natDegree_le_of_coeff_eq_one 5 he.le hq) he
      (monic_X.pow 5) (natDegree_X_pow 5) (hl.trans_lt (by decide))
  · simpa only [Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_C] using Polynomial.map_dvd π hc
  simpa only [Polynomial.map_pow,Polynomial.map_X,map_wr] using
    Polynomial.map_dvd π (divide_wr (n:=13) h.nonzero monic_X hc)

def Localized (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Block f) (r : Roots g) (z : Chart r) (h : Layer z),
    Model (z.P.map π) (z.Q.map π) (h.W.map π) (π h.δ)

theorem localize {t : ResidueField V} (h : Earliest c t) (ht : 1+t=0)
    (hs : c.reduce.S=Quarter.oct t^2) (hp : c.reduce.S^2=c.reduce.P)
    (hh : Refined c) : Localized c := by
  obtain ⟨f⟩ := frame h ht hs hp hh
  obtain ⟨g⟩ := block f
  obtain ⟨r⟩ := roots g
  obtain ⟨z⟩ := chart r
  obtain ⟨a⟩ := layer z
  exact ⟨f,g,r,z,a,a.model⟩

end MF01.LastGate.ContactLift.Ends.Triple
