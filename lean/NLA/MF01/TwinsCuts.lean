import NLA.MF01.TwinsSlice

/-! Cut at order six on both sides in the original coordinates.
The constants in these two conditions remain linked. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

namespace Chart
variable (z : Chart r)

noncomputable def G := C z.a*f.A
noncomputable def v := z.a*f.u

lemma gap_eq : c.S^2-c.P=C (z.t^10)*z.G := by
  rw [f.upper,z.upper,map_mul,G];ring

lemma value : c.θ=z.t^10*z.v := by rw [f.value,z.upper,v];ring

lemma product : c.S-r.upper.P*r.upper.Q=C (z.t^10)*(C z.a*r.upper.K) := by
  have he := r.upper.product
  simp only [z.upper,map_mul] at he
  rw [he];ring

lemma cutL : ∃ M : V[X], X^6∣z.G-C z.t*M ∧
    X^6∣M.map π-C (π ((z.P^2).coeff 5))*X^5 := by
  apply fifth_cut z.live z.small z.fitP _ z.product
  · rw [← z.gap_eq,sub_sub_cancel]
    exact (pow_dvd_pow _ (by decide : 6≤12)).trans c.left
  rw [r.upper.redQ,eval_pow,eval_sub,eval_X,eval_one];ring

lemma cutR : ∃ M : V[X], (X-1)^6∣z.G+C z.v-C z.t*M ∧
    (X-1)^6∣M.map π-C (π ((z.Q^2).coeff 5))*(X-1)^5 := by
  have hs := congrArg (taylor (1:V)) z.product
  rw [map_sub,taylor_mul,mul_comm (taylor 1 r.upper.P),taylor_mul,taylor_C] at hs
  have hv : ((taylor 1 r.upper.P).map π).eval 0=1 := by
    rw [map_taylor,map_one,r.upper.redP,taylor_pow,taylor_X,map_one]
    simp
  have hu : (X-1)^6∣c.S^2-C (z.t^10)*(z.G+C z.v) := by
    rw [mul_add,← sub_sub,← z.gap_eq,sub_sub_cancel,← map_mul,← z.value]
    exact (pow_dvd_pow _ (by decide : 6≤14)).trans c.right
  have hu' := Local.shift.mp hu
  rw [map_sub,taylor_mul,taylor_C,taylor_pow] at hu'
  obtain ⟨N,hN,hN0⟩ := fifth_cut z.live z.small z.fitQ hv hs hu'
  refine ⟨taylor (-1) N,Local.shift.mpr ?_,Local.shift.mpr ?_⟩
  · rw [map_sub,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero]
    exact hN
  rw [map_sub,taylor_mul,taylor_C,taylor_pow,map_sub,taylor_X,taylor_one,map_one,
    add_sub_cancel_right,map_taylor,map_neg,map_one,taylor_taylor,add_neg_cancel,taylor_zero]
  exact hN0

end Chart
end MF01.LastGate.ContactLift.Ends.Twins
