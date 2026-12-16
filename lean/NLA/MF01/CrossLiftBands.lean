import NLA.MF01.CrossLiftSquare

/-! Exact coefficient bands before passage to V/(13).
    We keep the original primitive polynomial, including its odd part. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R Y : V[X]}
  {γ s t u η a b f : V}
local notation "π" => residue V

def Correction (r : LocalData V 13 13) (K R : V[X]) (γ : V) : Prop :=
  ∃ (k : V) (A : V[X]), γ=k*r.z^12 ∧ K=R*r.Q+C k*A ∧
    Balanced.H r.z=C (r.z^12)*X^13+C 13*A

lemma Chart.exact_split (h : Chart r D) :
    ∃ H U K R γ, Split r D H U K R γ ∧ Correction r K R γ := by
  obtain ⟨H,U,_,_,_,hh⟩ := h.split
  obtain ⟨k,hk,h0,-,hp⟩ := h.integral_parameter
  obtain ⟨R,hR,hR'⟩ := block_corr r.z
  obtain ⟨J,hJ⟩ := primitive_corr r.z
  refine ⟨H,U,R*r.Q+C k*J,R,k*r.z^12,⟨h,mul_ne_zero hk (pow_ne_zero _ r.hz),
    by rw [map_mul,h0,zero_mul],hh.root,hh.degree,hh.high,hh.low,?_,?_,hR,hR'⟩,
    ⟨k,J,rfl,rfl,hJ⟩⟩
  · rw [hp,← Balanced.block_eq,hR,hJ,map_mul]
    ring
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,h.square,map_C,h0,map_zero,
    zero_mul,add_zero]

namespace Levels
variable (h : Levels r D H U K R Y γ s t u η a b)
include h

omit [CharP (ResidueField V) 13] in
lemma high_band (i : ℕ) :
    r.Q.coeff i=(H^2).coeff i+2*(H*U).coeff (i+13)-13*K.coeff (i+26) := by
  have he := coeff_eq_zero_of_natDegree_lt (r.prog.degG.trans_lt (by omega : 12 < i+26))
  have hu : (U^2).natDegree≤24 := by rw [natDegree_pow];have := h.degree;omega
  rw [h.identity,coeff_add,coeff_add,coeff_add,coeff_X_pow_mul,
    show i+26=i+13+13 by omega,coeff_X_pow_mul,coeff_sub,coeff_sub,coeff_C_mul,coeff_C,
    if_neg (by omega),coeff_sub,coeff_C_mul,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (hu.trans_lt (by omega : 24 < i+13+13)),
    coeff_eq_zero_of_natDegree_lt ((Balanced.degree_Q r).trans_lt (by omega : 6 < i+13+13))] at he
  linear_combination -he

omit [CharP (ResidueField V) 13] in
lemma middle_band (hs : γ=s) (hp : 13=γ^2*f) (i : ℕ) (hi : i<13) :
    2*(H*Y).coeff i=(C (1:V)).coeff i+
      γ*(f*K.coeff (i+13)-(Y^2).coeff (i+13)) := by
  have hu : U=C γ*Y := hs.symm ▸ h.rescale
  have he := h.divide h.param (mul_one γ).symm
    (by rw [hp,sq,mul_assoc] : 13=γ*(γ*f)) hu i hi
  linear_combination he

omit [CharP (ResidueField V) 13] in
lemma top_cubic : H.natDegree≤3 ∧ H.coeff 3=1 ∧ H.coeff 2=r.S.coeff 15 := by
  have he (i : ℕ) : H.coeff i=r.S.coeff (i+13) := by
    rw [h.root,coeff_add,coeff_X_pow_mul,
      coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by omega : 12 < i+13)),add_zero]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_,(he 3).trans r.prog.topS,he 2⟩
  intro i hi
  rw [he]
  exact coeff_eq_zero_of_natDegree_lt (r.prog.degS.trans_lt (by omega))

end Levels
end MF01.LastGate.CrossLift
