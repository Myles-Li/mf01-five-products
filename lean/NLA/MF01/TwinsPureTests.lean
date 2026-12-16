import NLA.MF01.TwinsScaledConic

/-! Scalar form of the three-column tests for the surviving quartic. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

section
variable {F : Type*} [Field F]

def triple (x y z : F) : Row → F
  | .sixth => x
  | .fifth => y
  | .skew => z

omit [Field F] in
lemma triple_eq {A : Row → F} {x y z : F} (hx : A .sixth=x) (hy : A .fifth=y)
    (hz : A .skew=z) : A=triple x y z := by
  funext i
  cases i
  · exact hx
  · exact hy
  exact hz

def pureTests (p a b c e h l : F) : Prop :=
  minors p (triple b (-16*a-2*b) (106*a+4*b)) (triple (6*c+7*e) (5*c+4*e) (11*c+3*e))
    (triple (2*h) (-8*h) (32*h-4*l))

lemma last_rows {B R : F[X]} {k a l : F} (hb : B=X^4*(X-1)^4)
    (hr : R=(C (2*k*a)*X^2+C l)*(X-1)^4) :
    project B R=triple (2*(k*a)) (-8*(k*a)) (32*(k*a)-4*l) := by
  have hd : R.natDegree≤6 := by rw [hr];compute_degree
  have he : rem8 B R=R := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),map_zero,
      zero_mul,sub_zero]
  have h7 : B.coeff 7= -4 := by rw [hb];exact left_binomial.1
  have he' : R=C (2*k*a)*((X-1)^4*X^2)+C l*(X-1)^4 := by rw [hr];ring
  have h6 : project B R .sixth=2*(k*a) ∧ project B R .fifth= -8*(k*a) ∧ project B R .skew=32*(k*a)-4*l := by
    simp only [project,he,h7]
    rw [he']
    simp only [coeff_add,coeff_C_mul,coeff_mul_X_pow _ 2 4,coeff_mul_X_pow _ 2 3,
      coeff_mul_X_pow _ 2 2,coeff_mul_X_pow _ 2 1,
      show (X-1:F[X])=X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow]
    refine ⟨?_,?_,?_⟩ <;> norm_num [Nat.choose] <;> ring
  exact triple_eq h6.1 h6.2.1 h6.2.2
end

theorem OuterPair.tests [CharP (ResidueField V) 13]
    (o : OuterPair z I Q s v m p q P U d) (h : Depth z H j I Z Q w) :
    pureTests (π p) ((π v)^2*d^2) (innerTwo P U) (π m*(π p)^3*d^4)
      ((π q)^2*rho (P.map π) (U.map π))
      (((π q)^2*innerSix P-(π p)^2*(8*d^3))*(8*d^3)) ((π p)^2*(8*d^3)^2) := by
  obtain ⟨D,hD,hd⟩ := o.first
  obtain ⟨E,hE,h6,h5,h3⟩ := o.middle h.full
  obtain ⟨K,hK,hk⟩ := o.last
  have n := o.narrow
  have hm : m≠0 := fun hz => z.live (by rw [n.balance.fifth.1,hz,mul_zero,zero_mul])
  have he := scaled_columns (mul_ne_zero z.live (pow_ne_zero _ n.live))
    (mul_ne_zero (pow_ne_zero _ n.live) (pow_ne_zero _ hm))
    (mul_ne_zero z.live (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n.live) hm)))
    n.balance.scales.2.2.2 h.common hD hE hK
  obtain ⟨ha,hb,hc⟩ := pure_rows f.octic ((π v)^2*d^2) (innerTwo P U)
  rw [hd,triple_eq ha hb hc,triple_eq h6 h5 h3,last_rows f.octic hk] at he
  exact he

end MF01.LastGate.ContactLift.Ends.Twins
