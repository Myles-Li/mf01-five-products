import NLA.MF01.TwinsEqualValue

/-! The opposite factor in the cubic reading has degree sixteen.
Its linear term is -16. This makes the left cubic correction zero. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}
variable {m p q : V}
variable {b : ResidueField V} {L : V[X]}


lemma EqualFifth.left_product (a : EqualFifth z I s P U b L) :
    π ((r.lower.Q*L).coeff 0)=11*b^6 ∧ π ((r.lower.Q*L).coeff 1)= -66*b^6 := by
  rw [← coeff_map,← coeff_map,Polynomial.map_mul,r.lower.redQ,a.leading,
    show (X-1:(ResidueField V)[X])=X+C (-1) by simp [sub_eq_add_neg]]
  simp only [conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,coeff_add,
    coeff_X_pow,coeff_C,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  all_goals ring

lemma EqualFifth.read_left [CharP (ResidueField V) 13]
    (a : EqualFifth z I s P U b L) (h : Chart.Layer z I Z w) :
    ThreeRows z.t Z (2*b^7) 0 0 := by
  obtain ⟨p,q,k,h1,h2,h3⟩ := (h.low_rows a.divide).1
  obtain ⟨⟨v,hv,hv'⟩,⟨u,hu,hu'⟩⟩ := a.cubics
  obtain ⟨hn,hn'⟩ := a.left_product
  have h0 : π (g.R.coeff 0)=1 := by
    rw [← coeff_map,g.redR,coeff_zero_eq_eval_zero,eval_pow,eval_sub,eval_X,eval_one];ring
  obtain ⟨_,_,he,hq⟩ := a.input.cubic_six
  rw [← Polynomial.map_pow,coeff_map] at he
  rw [coeff_map] at hq
  let c := (z.P^2).coeff 2*g.R.coeff 0-z.U.coeff 2*(r.lower.Q*L).coeff 0+z.t*q
  let d := v*g.R.coeff 0-u*(r.lower.Q*L).coeff 0+
    ((z.P^2).coeff 2*g.R.coeff 1-z.U.coeff 2*(r.lower.Q*L).coeff 1)+z.t*k
  refine ⟨p,c,d,h1,?_,?_,?_,?_⟩
  · rw [h2];unfold c;ring
  · simp only [c,map_add,map_sub,map_mul,z.small,he,hq,hn,h0]
    linear_combination -8*b^7*(Outer.thirteen (R:=ResidueField V))
  · rw [h3,hu,hv];unfold d;ring
  simp only [d,map_add,map_mul,map_sub,hv',hu',z.small,hn,hn',h0,he,hq,(opposite_linear g).1]
  linear_combination 35*b^7*(Outer.thirteen (R:=ResidueField V))

end MF01.LastGate.ContactLift.Ends.Twins
