import NLA.MF01.TwinsFifthBalance

/-! Below the cubic boundary one recovers the same quadratic classification,
with the pure case ruled out by the second normalization. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}
variable {m p q : V}


def InnerTypes {F : Type*} [Field F] (P U : F[X]) : Prop :=
  ∃ a b H j, Side 14 P U H j ∧ Read P U (two a b) H j ∧ Factors a b H j ∧
    ((H≠0 ∧ j=0 ∧ b≠0 ∧ (a=0 ∨ b=6*a^2)) ∨
     (j≠0 ∧ H=0 ∧ a≠0 ∧ (b=0 ∨ b= -3*a^2)))

lemma InnerRight.types [CharP (ResidueField V) 13] (a : InnerRight z s P U)
    (h7 : ((P.map π)^2).coeff 7=0) : InnerTypes (P.map π) (U.map π) := by
  let H := ((P.map π)^2).coeff 6
  let j := ((U.map π)^2-P.map π).coeff 3
  have hs : Side 14 (P.map π) (U.map π) H j := by
    refine ⟨natDegree_map_le.trans a.octic.degree,by rw [coeff_map,a.octic.top,map_one],
      natDegree_map_le.trans a.quartic.degree,by rw [coeff_map,a.quartic.top,map_one],
      ?_,rfl,rfl,?_⟩
    · rw [← Polynomial.map_pow,← Polynomial.map_sub]
      exact natDegree_map_le.trans a.step
    intro i hi hj
    by_cases he : i=7
    · exact he.symm ▸ h7
    rw [← Polynomial.map_pow,coeff_map,a.vanish i (by omega) hj,map_zero]
  obtain ⟨x,y,hr⟩ := hs.right
  have hf := hr.factors
  refine ⟨x,y,H,j,hs,hr,hf,?_⟩
  by_cases hH : H=0
  · have hj : j≠0 := fun hz => a.seen (hs.quiet hH hz)
    exact .inr ⟨hj,hf.low_case hj⟩
  exact .inl ⟨hH,hf.high_case hH⟩

structure Rezoom (z : Chart r) (I : V[X]) (s v m p q : V) (P U : V[X]) : Prop
    extends InnerRight z s P U where
  balance : FifthBalance z.t s v m p q
  data : Response z I ((s^3*m)^2) ((π p)^2*((z.P.map π)^2).coeff 4)
    ((π q)^2*((P.map π)^2).coeff 6)
  value : ((P.map π)^2).coeff 7= -2*(π v)^3*((z.P.map π)^2).coeff 4
  cases : (π v=0 ∧ InnerTypes (P.map π) (U.map π)) ∨
    (π v≠0 ∧ ((P.map π)^2).coeff 7≠0 ∧ π q=0)

theorem Flexible.rezoom [CharP (ResidueField V) 13]
    (h : Flexible z I) (h4 : ((z.P.map π)^2).coeff 4≠0) (hq : z.Q.map π=X^8) :
    ∃ s v m p q P U, Rezoom z I s v m p q P U := by
  obtain ⟨s,P,U,a⟩ := h.inner h4 hq
  obtain ⟨v,hv⟩ := a.cube_bound h h4
  obtain ⟨m,p,q,e⟩ := fifth_balance hv
  have he := a.seventh h e
  refine ⟨s,v,m,p,q,P,U,a,e,a.response h e,he,?_⟩
  by_cases hv' : π v=0
  · exact .inl ⟨hv',a.types (by rw [he,hv'];ring)⟩
  refine .inr ⟨hv',he.trans_ne (mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr two_unit13) (pow_ne_zero _ hv')) h4),?_⟩
  apply mul_left_cancel₀ hv'
  rw [mul_zero,← map_mul,show v*q=s^2*p by rw [e.main,e.other];ring,map_mul,
    map_pow,a.small,zero_pow (by decide : (2:ℕ)≠0),zero_mul]

end MF01.LastGate.ContactLift.Ends.Twins
