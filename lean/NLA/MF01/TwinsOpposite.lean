import NLA.MF01.TwinsMiddleRows

/-! First corrections of the opposite block at each endpoint. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}
variable {a β η : V}


lemma factor_zero {F P T Y A : V[X]} {b t d : V}
    (ht : π t=0) (hd : d=b*t^10) (hs : P^2-F=C d*T)
    (hp : P=Y^8+C t*A) (hy : (Y.eval 0)^8=1) :
    ∃ e : V, F.coeff 0=1+t*e ∧ π e=2*π (A.coeff 0) := by
  have he := congrArg (Polynomial.eval (0:V)) hs
  rw [hp,eval_sub,eval_pow,eval_add,eval_pow,hy,eval_mul,eval_C,eval_mul,eval_C,hd] at he
  refine ⟨2*A.eval 0+t*(A.eval 0)^2-b*t^9*T.eval 0,?_,?_⟩
  · rw [coeff_zero_eq_eval_zero];linear_combination -he
  rw [coeff_zero_eq_eval_zero]
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,ht]
  ring

lemma CubicData.opposite [CharP (ResidueField V) 13] (h : CubicData z x a) :
    (∃ e : V, g.R.coeff 0=1+z.t*e ∧ π e= -x) ∧
    (∃ e : V, (taylor 1 g.L).coeff 0=1+z.t*e ∧ π e=0) := by
  constructor
  · obtain ⟨Q,hQ,hQ0⟩ := fit_cut (n:=7) (P:=taylor 1 r.upper.Q) z.small
      (by rw [Monic,leadingCoeff_taylor];exact r.upper.monicQ)
      (by rw [natDegree_taylor,r.upper.degQ]) z.fitQ
    obtain ⟨A,hA,hA0⟩ := undo hQ hQ0
    obtain ⟨e,he,he'⟩ := factor_zero z.small z.upper r.upper.sqQ hA
      (by rw [eval_sub,eval_one,eval_X];ring)
    refine ⟨e,he,?_⟩
    rw [he',← coeff_map,hA0,h.q7,coeff_zero_eq_eval_zero,eval_mul,eval_C,eval_pow,
      eval_sub,eval_X,eval_one]
    linear_combination -x*(Outer.thirteen (R:=ResidueField V))
  obtain ⟨P,hP,hP0⟩ := fit_cut (n:=7) z.small r.upper.monicP r.upper.degP z.fitP
  have hs := congrArg (taylor (1:V)) r.upper.sqP
  rw [map_sub,taylor_pow,taylor_mul,taylor_C] at hs
  have hu := congrArg (taylor (1:V)) hP
  rw [map_add,taylor_pow,taylor_mul,taylor_C] at hu
  obtain ⟨e,he,he'⟩ := factor_zero z.small z.upper hs hu (by simp)
  refine ⟨e,he,?_⟩
  rw [he',← coeff_map,map_taylor,hP0,h.p7,map_zero,zero_mul,map_zero,coeff_zero,mul_zero]

lemma opposite_linear (g : Blocks f) :
    π (g.R.coeff 1)= -16 ∧ π ((taylor 1 g.L).coeff 1)=16 := by
  rw [← coeff_map,← coeff_map,map_taylor,g.redL,g.redR,taylor_pow,taylor_X,
    show (X-1:(ResidueField V)[X])=X+C (-1) by simp [sub_eq_add_neg],
    coeff_X_add_C_pow,coeff_X_add_C_pow]
  norm_num [Nat.choose]

end MF01.LastGate.ContactLift.Ends.Twins
