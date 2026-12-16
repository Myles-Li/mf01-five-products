import NLA.MF01.CrossLiftWronskian

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R F I T J : V[X]}
  {γ η e lam : V}
local notation "π" => residue V

namespace Axis
variable (h : Axis r D H U K R F I T J γ η e lam)
include h

lemma small_level : π η=0 := by
  rcases h.active with he|hj
  · have hp := congrArg π h.level
    rw [map_ofNat,zero13,map_mul] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_right he
  have hp := congrArg (fun Q : V[X] => Q.map π) h.scaled
  rw [Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,h.small,map_zero,zero_mul] at hp
  exact C_injective (((mul_eq_zero.mp hp.symm).resolve_right hj).trans (map_zero C).symm)

omit [CharP (ResidueField V) 13] in
lemma degJ : J.natDegree≤12 := by
  have hd : (C γ*U).natDegree≤12 := (natDegree_C_mul_le _ _).trans h.degree
  rwa [h.scaled,natDegree_C_mul h.en] at hd

lemma mid_J (i : ℕ) (hi : 0 < i) (hi' : i<13) :
    (D*J.map π).coeff i=0 := by
  have hv : 2*(H*J).coeff i+(U*J).coeff (i+13)=γ*e*K.coeff (i+13) := by
    apply mul_left_cancel₀ h.en
    have he := h.middle i hi'
    rw [coeff_C,if_neg (by omega),zero_add,h.level] at he
    have h1 := congrArg (fun P : V[X] => (H*P).coeff i) h.scaled
    have h2 := congrArg (fun P : V[X] => (U*P).coeff (i+13)) h.scaled
    rw [mul_left_comm,mul_left_comm H,coeff_C_mul,coeff_C_mul] at h1
    rw [mul_left_comm,mul_left_comm U,coeff_C_mul,coeff_C_mul,← sq] at h2
    linear_combination γ*he-2*h1-h2
  have hh := congrArg π hv
  rw [map_add,map_mul,map_mul π (γ*e),map_mul π γ,h.small,zero_mul,zero_mul,map_ofNat,
    ← coeff_map,← coeff_map,Polynomial.map_mul,Polynomial.map_mul,h.high,h.low,zero_mul,
    coeff_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left two_unit13

lemma J_eq : J.map π=C ((J.map π).coeff 12)*X^12 := by
  have hh (i : ℕ) (hi : i<12) : (J.map π).coeff i=0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have he := h.mid_J (i+1) (by omega) (by omega)
      rw [mul_comm,Band.conv,Finset.sum_range_succ,Finset.sum_range_succ,
        Finset.sum_eq_zero (fun j hj => by
          have := Finset.mem_range.mp hj
          rw [ih j this (by omega),zero_mul]),zero_add,Nat.sub_self,h.c0,mul_zero,add_zero,
          show i+1-i=1 by omega] at he
      exact (mul_eq_zero.mp he).resolve_right h.bn
  ext i
  rw [coeff_C_mul_X_pow]
  rcases lt_trichotomy i 12 with hi|hi|hi
  · rw [if_neg hi.ne,hh i hi]
  · rw [if_pos hi,hi]
  rw [if_neg hi.ne',coeff_eq_zero_of_natDegree_lt
    (natDegree_map_le.trans_lt (h.degJ.trans_lt hi))]

lemma visible : π e≠0 ∨ (J.map π).coeff 12≠0 := by
  refine h.active.imp_right ?_
  intro hn hz
  exact hn (by rw [h.J_eq,hz,map_zero,zero_mul])

end Axis
end MF01.LastGate.CrossLift
