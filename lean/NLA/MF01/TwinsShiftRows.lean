import NLA.MF01.TwinsShiftPair

/-! With the seventh coefficient zero, the odd square coefficients are
linear in just three variables. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a s t k : V} {P U : V[X]} {x y v u : ResidueField V}

lemma ShiftPair.rows (h : ShiftPair z a P U) :
    (P^2).coeff 5=2*(P.coeff 0*P.coeff 5+P.coeff 2*P.coeff 3+P.coeff 4*P.coeff 1) ∧
    (P^2).coeff 7=2*(P.coeff 2*P.coeff 5+P.coeff 4*P.coeff 3+P.coeff 6*P.coeff 1) ∧
    (P^2).coeff 9=2*(P.coeff 4*P.coeff 5+P.coeff 6*P.coeff 3+P.coeff 1) ∧
    (P^2).coeff 11=2*(P.coeff 6*P.coeff 5+P.coeff 3) ∧
    (P^2).coeff 13=2*P.coeff 5 := by
  have hz (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt hi)
  simp only [sq P,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,h.top,h.zero,
    hz 9 (by decide),hz 10 (by decide),hz 11 (by decide),hz 12 (by decide),hz 13 (by decide)]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

lemma ShiftPair.lower_rows (h : ShiftPair z a P U) :
    2*U.coeff 1=P.coeff 5 ∧ (z.U^2-z.P).coeff 3=U.coeff 2*P.coeff 5-P.coeff 3 := by
  have h5 := coeff_eq_zero_of_natDegree_lt (h.step.trans_lt (by decide : 3<5))
  have hz := coeff_eq_zero_of_natDegree_lt (h.du.trans_lt (by decide : 4<5))
  rw [← h.cubic]
  simp only [coeff_sub,sq U,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,
    hz,h.zu,h.tu] at h5 ⊢
  exact ⟨by linear_combination h5,by linear_combination U.coeff 2*h5⟩

variable [CharP (ResidueField V) 13]

lemma HighCenter.axis_fourteen (hr : HighCenter (z.P.map π) (z.U.map π) H 0 b) :
    π ((z.P^2).coeff 14)=b := by
  have hz (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt
    ((natDegree_map_le.trans z.fitP.degree : (z.P.map π).natDegree≤8).trans_lt hi)
  rw [← coeff_map,Polynomial.map_pow,sq,conv_n]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,
    hz 9 (by decide),hz 10 (by decide),hz 11 (by decide),hz 12 (by decide),hz 13 (by decide),
    hz 14 (by decide),hr.roots.p8,hr.roots.p7,hr.roots.p6]
  linear_combination b*(Outer.thirteen (R:=ResidueField V))

lemma ShiftPair.axis_map (h : ShiftPair z a P U)
    (hr : HighCenter (z.P.map π) (z.U.map π) H 0 b) :
    π (P.coeff 0)=9*b^4 ∧ π (P.coeff 2)=9*b^3 ∧ π (P.coeff 4)=8*b^2 ∧
    π (P.coeff 6)=7*b ∧ π (U.coeff 2)=10*b := by
  have ha : Read (z.P.map π) (z.U.map π) (two 0 b) H 0 := by
    simpa [highCubic,four,two] using hr.input
  obtain ⟨h0,_,h2,_,h4,_,h6,_,_,_,hu,_⟩ := ha.short_two.axis
  simp only [← coeff_map,h.maps.1,h.maps.2,h0,h2,h4,h6,hu,and_self]

end MF01.LastGate.ContactLift.Ends.Twins
