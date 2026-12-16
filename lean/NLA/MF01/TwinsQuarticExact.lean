import NLA.MF01.TwinsFirstBoth

/-! Exact endpoint identities for a quartic. They give the two quadratic
coefficients up to multiples of t and the sum of the scaled slopes. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


lemma quartic_extra {J : R[X]} (hd : J.natDegree≤4) :
    (taylor 1 J).coeff 3=J.coeff 3+4*J.coeff 4 ∧
    J.coeff 2-J.coeff 4=3*((taylor 1 J).coeff 0-J.coeff 0)-2*J.coeff 1-
      (taylor 1 J).coeff 1 ∧
    (taylor 1 J).coeff 2-J.coeff 4=J.coeff 1+2*(taylor 1 J).coeff 1-
      3*((taylor 1 J).coeff 0-J.coeff 0) := by
  have he : J=pack 5 J.coeff := by
    ext i
    rw [coeff_pack]
    split
    · rfl
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  rw [congrArg (taylor 1) he]
  simp only [pack,Finset.sum_range_succ,Finset.sum_range_zero,map_add,map_zero,taylor_mul,
    taylor_C,taylor_pow,taylor_X,coeff_add,coeff_C_mul,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  repeat' constructor
  all_goals ring

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x y u v : V}

lemma Chart.seventh_exact (z : Chart r) :
    c.B.coeff 7= -4+z.t*(z.U.coeff 3+z.W.coeff 3)+z.t^5*(z.b*r.lower.K.coeff 7) := by
  have hl := z.fitU.coeff 3
  have hr := z.fitW.coeff 3
  have hp : r.lower.P.coeff 4=1 := by
    have he := r.lower.monicP.coeff_natDegree
    rwa [r.lower.degP] at he
  have hq : r.lower.Q.coeff 4=1 := by
    have he := r.lower.monicQ.coeff_natDegree
    rwa [r.lower.degQ] at he
  rw [(quartic_extra r.lower.degQ.le).1,hq,show 4-3=(1:ℕ) by decide,pow_one] at hr
  rw [show 4-3=(1:ℕ) by decide,pow_one] at hl
  have he := congrArg (fun D : V[X] => D.coeff 7) r.lower.product
  rw [coeff_sub,(leading_pair r.lower.degP.le r.lower.degQ.le).2,hp,hq,hl,coeff_C_mul] at he
  simp only [z.lower] at he
  linear_combination he+hr

lemma Chart.Layer.exact_slopes (h : Chart.Layer z I Z w) (e : Both z H I x y u v) :
    ∃ a b d : V, I.coeff 2=z.h+z.t*a ∧ (taylor 1 I).coeff 2=z.h+z.t*b ∧
      2*(y+v)=4*z.t*(u-x)+(z.U.coeff 3+z.W.coeff 3)*z.h+z.t^4*d := by
  obtain ⟨_,h1,h2⟩ := quartic_extra h.cap
  have he := quartic_slope_sum h.cap
  rw [h.head.1,e.left.constant,e.left.linear,e.right.constant,e.right.linear] at h1 h2 he
  have hk := h.head.2
  rw [z.seventh_exact] at hk
  refine ⟨3*z.t*(u-x)-2*y-v,y+2*v-3*z.t*(u-x),z.b*r.lower.K.coeff 7*z.h,
    by linear_combination h1,by linear_combination h2,?_⟩
  apply mul_left_cancel₀ z.live
  linear_combination 2*he+hk

end MF01.LastGate.ContactLift.Ends.Twins
