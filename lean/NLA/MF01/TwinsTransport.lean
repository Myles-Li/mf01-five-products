import NLA.MF01.TwinsTransfer

/-! At both marked points, take the remainder at the actual quartic.
Only after this step do we specialize to the residue field. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}


namespace Chart
variable (z : Chart r) {I E : V[X]}

noncomputable def rhoL := rho (z.P.map π) (z.U.map π)
noncomputable def rhoR := rho (z.Q.map π) (z.W.map π)
noncomputable def liftL := thirdLift z.t z.P z.U
noncomputable def liftR := taylor (-1:V) (thirdLift z.t z.Q z.W)

lemma liftL_map : z.liftL.map π=C z.rhoL*X^3 :=
  third_map z.small z.fitU z.P

lemma liftR_map : z.liftR.map π=C z.rhoR*(X-1)^3 := by
  rw [liftR,map_taylor,map_neg,map_one,third_map z.small z.fitW,taylor_mul,taylor_C,
    taylor_pow,taylor_X,map_neg,map_one,← sub_eq_add_neg,rhoR]

lemma localL : (C z.a*r.upper.T)%ₘr.lower.P=C (z.t^3)*z.liftL :=
  z.highL.actual (by decide) ((natDegree_C_mul_le _ _).trans_lt r.upper.degT)
    r.lower.monicP r.lower.degP z.fitU

lemma localR : (C z.a*r.upper.D)%ₘr.lower.Q=C (z.t^3)*z.liftR := by
  have ht : (taylor 1 r.lower.Q).Monic :=
    by rw [Monic,leadingCoeff_taylor];exact r.lower.monicQ
  have hd : (taylor 1 r.lower.Q).natDegree=4 := by rw [natDegree_taylor,r.lower.degQ]
  have hh := z.highR.actual (by decide)
    (by rw [natDegree_taylor];exact (natDegree_C_mul_le _ _).trans_lt r.upper.degD) ht hd z.fitW
  have hu := modByMonic_add_div (taylor 1 (C z.a*r.upper.D)) (taylor 1 r.lower.Q)
  have he := congrArg (taylor (-1:V)) hu
  rw [hh,map_add,taylor_mul,taylor_C,taylor_mul,taylor_taylor,neg_add_cancel,taylor_zero,
    taylor_taylor,neg_add_cancel,taylor_zero] at he
  have hn : r.lower.Q≠1 := by
    intro h;have hq := r.lower.degQ;rw [h,natDegree_one] at hq;contradiction
  have h1 : taylor 1 r.lower.Q≠1 := by intro h;rw [h,natDegree_one] at hd;contradiction
  apply Outer.agree (n:=3) r.lower.monicQ (by rw [r.lower.degQ];decide)
  · have hm := natDegree_modByMonic_lt (C z.a*r.upper.D) r.lower.monicQ hn
    rw [r.lower.degQ] at hm;exact Nat.le_of_lt_succ hm
  · apply (natDegree_C_mul_le _ _).trans
    rw [liftR,natDegree_taylor,← natDegree_C_mul (pow_ne_zero 3 z.live),← hh]
    have hm := natDegree_modByMonic_lt (taylor 1 (C z.a*r.upper.D)) ht h1
    rw [hd] at hm;exact Nat.le_of_lt_succ hm
  rw [modByMonic_eq_sub_mul_div,liftR]
  exact ⟨taylor (-1:V) ((taylor 1 (C z.a*r.upper.D))/ₘ(taylor 1 r.lower.Q))-
    (C z.a*r.upper.D)/ₘr.lower.Q,by linear_combination -he⟩

end Chart

end MF01.LastGate.ContactLift.Ends.Twins
