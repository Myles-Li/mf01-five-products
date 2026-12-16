import NLA.MF01.SevenSolve
import NLA.MF01.ContactLiftTrace

/-! The exceptional square has no lift. Its cubic has no endpoint
roots, so the subleading coefficient must be -8. -/
open Polynomial IsLocalRing
namespace MF01.Seven
open LastGate LastGate.ContactLift
variable {F K : Type*} [Field F] [CharP F 13] [Field K] {V : ValuationSubring K}
variable {w : F} {P S B L E : F[X]}

omit [CharP F 13] in
lemma reverse_cubic (w : F) :
    reflect 3 (cubicRoot w)=X^3+C (7+7*w)*X^2+C (9+5*w)*X+C (2+11*w) := by
  rw [cubicRoot,reflect_add,reflect_add,reflect_add,reflect_one,
    reflect_C_mul_X_pow 3 2,reflect_C_mul_X_pow 3 3,← pow_one (X:F[X]),reflect_C_mul_X_pow]
  norm_num [show revAt 3 1=2 by rfl,show revAt 3 2=1 by rfl,show revAt 3 3=0 by rfl]

lemma root_coprime (hw : w^2+3*w+1=0) :
    IsCoprime (T F) (reflect 3 (cubicRoot w)) := by
  have h0 : IsCoprime X (reflect 3 (cubicRoot w)) := by
    rw [irreducible_X.coprime_iff_not_dvd,X_dvd_iff,coeff_zero_eq_eval_zero,reverse_cubic]
    simp only [eval_add,eval_pow,eval_X,eval_mul,eval_C,zero_pow (by decide : 3≠0),
      zero_pow (by decide : 2≠0),mul_zero,zero_add]
    intro he
    have h1 : w=1 := by
      linear_combination 6*he-(5*w+1)*(zero13 (F:=F))
    rw [h1] at hw
    exact (two_unit13 (F:=F)) (by linear_combination 3*hw-(zero13 (F:=F)))
  have h1 : IsCoprime (X-1) (reflect 3 (cubicRoot w)) := by
    rw [← map_one C,(irreducible_X_sub_C _).coprime_iff_not_dvd,dvd_iff_isRoot,IsRoot,
      reverse_cubic]
    simpa [cubicRoot] using root_value hw
  exact (h0.pow_left (m:=6)).mul_left h1.pow_left

lemma root_shape (hp : Six P S B L E)
    (he : reflect 32 P=((1-X)^7*cubicRoot w)^2) :
    S=T F*reflect 3 (cubicRoot w) := by
  have hn : (cubicRoot w).natDegree≤3 := by unfold cubicRoot;compute_degree
  have hv : (reflect 3 (cubicRoot w)).natDegree≤3 :=
    natDegree_reflect_le.trans (max_le le_rfl hn)
  have he' : reflect 16 (T F*reflect 3 (cubicRoot w))=(1-X)^7*cubicRoot w := by
    rw [reflect_mul _ _ degreeT.le hv,reflect_reflect,T,
      reflect_mul _ _ (natDegree_X_pow_le 6) (deg_right 7).le,rev_power,rev_right,one_mul]
  have hdeg : (T F*reflect 3 (cubicRoot w)).natDegree≤16 :=
    natDegree_mul_le_of_le degreeT.le hv
  have hh := rev_sq hp.degS (by decide : 17≤16+16) (P:=P) (hp.degG.trans (by decide))
  rw [show 16+16=32 by rfl,he] at hh
  have hs : (reflect 16 S).coeff 0=1 := by
    rw [coeff_reflect,revAt_le (by decide : 0≤16),Nat.sub_zero,hp.topS]
  have ht : ((1-X)^7*cubicRoot w).coeff 0=1 := by
    simp [coeff_zero_eq_eval_zero,cubicRoot]
  have h := unique_rev hs ht hh
  rw [← he'] at h
  ext i
  by_cases hi : i≤16
  · have hc := coeff_dvd_sub h (show 16-i<17 by omega)
    rwa [coeff_reflect,coeff_reflect,revAt_le (Nat.sub_le 16 i),Nat.sub_sub_self hi] at hc
  rw [coeff_eq_zero_of_natDegree_lt (hp.degS.trans_lt (lt_of_not_ge hi)),
    coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (lt_of_not_ge hi))]

lemma input_linear (he : reflect 32 P=((1-X)^7*cubicRoot w)^2) :
    P.coeff 31=w := by
  have hc : ((1-X)^7*cubicRoot w).coeff 0=1 := by
    simp [coeff_zero_eq_eval_zero,cubicRoot]
  have hn : ((1-X)^7*cubicRoot w).coeff 1=7*w := by
    rw [← const_d,coeff_zero_eq_eval_zero]
    simp [cubicRoot,derivative_pow]
  have h := congrArg (fun f : F[X] => f.coeff 1) he
  change (reflect 32 P).coeff 1=(_^2 : F[X]).coeff 1 at h
  rw [coeff_reflect,revAt_le (by decide : 1≤32),sq,next_product,hn,hc,
    show 32-1=31 by rfl] at h
  linear_combination h+w*(zero13 (F:=F))

theorem no_lift [CharP (ResidueField V) 13] (c : IntegralUnit V 12 14)
    {w : ResidueField V} (hw : w^2+3*w+1=0)
    (he : reflect 32 (c.P.map (residue V))=((1-X)^7*cubicRoot w)^2) : False := by
  have hs := root_shape (c.prog.toSix.map (residue V)) he
  have ht := ContactLift.trace c hs (root_coprime hw)
  rw [input_linear he] at ht
  rw [ht] at hw
  apply two_unit13 (F:=ResidueField V)
  linear_combination hw-3*(zero13 (F:=ResidueField V))

end MF01.Seven
