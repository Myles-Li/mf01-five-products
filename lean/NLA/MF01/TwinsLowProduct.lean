import NLA.MF01.TwinsOpposite

/-! Read the opposite quartic times the full quotient at the two endpoints. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}
variable {a β η : V}


lemma Single.product_left (s : Single z j I w x L) :
    π ((r.lower.Q*L).coeff 0)=3*x^12 ∧ π ((r.lower.Q*L).coeff 1)= -31*x^12 := by
  rw [← coeff_map,← coeff_map,Polynomial.map_mul,r.lower.redQ,s.data.leading,s.leftFourth,
    show (X-1:(ResidueField V)[X])=X+C (-1) by simp [sub_eq_add_neg]]
  simp only [conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,coeff_add,
    coeff_sub,coeff_X_pow,coeff_X,coeff_one,coeff_C,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  all_goals ring

variable [CharP (ResidueField V) 13]

lemma Single.product_right (s : Single z j I w x L) (h : OneTest z H j I Z Q w)
    (d : RamifiedData z x a β η) (hj : j≠0) :
    (∃ k : V, (taylor 1 r.lower.P*taylor 1 L).coeff 0=z.t*k ∧ π k=7*x^13) ∧
    π ((taylor 1 r.lower.P*taylor 1 L).coeff 1)=0 := by
  obtain ⟨u,v,hu,hv,hu',_⟩ := s.right_terms h.toLastTest d hj
  have hp : π ((taylor 1 r.lower.P).coeff 0)=1 := by
    rw [← coeff_map,map_taylor,map_one,r.lower.redP,taylor_pow,taylor_X,coeff_zero_eq_eval_zero]
    simp
  constructor
  · refine ⟨(taylor 1 r.lower.P).coeff 0*u,?_,?_⟩
    · rw [conv_n]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,hu];ring
    rw [map_mul,hp,hu',one_mul]
  rw [conv_n]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,hu,hv,
    map_zero,map_add,map_mul,z.small,zero_mul,mul_zero,add_zero]

end MF01.LastGate.ContactLift.Ends.Twins
