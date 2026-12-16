import NLA.MF01.TwinsReadLow

/-! Read off both the value and the derivative of a polynomial
from one congruence, without inverting the scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {t w : V} {B L Z N M A F R : V[X]}

lemma read_jet (ht : π t=0)
    (hb : B=X^4*(X+1)^4+C t*N)
    (hh : X^6∣B*L+C t*(Z+C w)-M*F-C (t^3)*R) (ha : X^6∣M-C t*A) :
    ∃ r s : V, L.coeff 0=t*r ∧ L.coeff 1=t*s ∧
      let U := (A.map π)*(F.map π)-(N.map π)*(L.map π)-Z.map π
      π r=U.coeff 4 ∧ π s+4*π r=U.coeff 5 := by
  let W := A*F-N*L-Z-C w+C (t^2)*R
  have he : X^6∣X^4*((X+1)^4*L)-C t*W := by
    rw [hb] at hh
    convert dvd_add hh (dvd_mul_of_dvd_left ha F) using 1
    unfold W;simp only [map_pow];ring
  have h4 := X_pow_dvd_iff.mp he 4 (by decide)
  have h5 := X_pow_dvd_iff.mp he 5 (by decide)
  rw [coeff_sub,coeff_X_pow_mul _ 4 0,coeff_C_mul,sub_eq_zero,
    coeff_zero_eq_eval_zero,eval_mul,eval_pow,eval_add,eval_X,eval_one,zero_add,one_pow,
    one_mul,← coeff_zero_eq_eval_zero] at h4
  have hz : ((X+1:V[X])^4).coeff 0=1 := by simp [coeff_zero_eq_eval_zero]
  have ho : ((X+1:V[X])^4).coeff 1=4 := by
    rw [show (X+1:V[X])=X+C 1 by rw [map_one],coeff_X_add_C_pow]
    norm_num [Nat.choose]
  rw [coeff_sub,coeff_X_pow_mul _ 4 1,coeff_C_mul,sub_eq_zero,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((X+1)^4:V[X]).coeff i*L.coeff j)] at h5
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,hz,ho,one_mul,
    zero_add] at h5
  refine ⟨W.coeff 4,W.coeff 5-4*W.coeff 4,h4,by linear_combination h5-4*h4,?_⟩
  have hw : W.map π=A.map π*F.map π-N.map π*L.map π-Z.map π-C (π w) := by
    unfold W
    simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
      show π (t^2)=0 by rw [map_pow,ht,zero_pow (by decide : (2:ℕ)≠0)],map_zero,zero_mul,add_zero]
  simp only [map_sub,map_mul,map_ofNat,← coeff_map,hw,coeff_sub,coeff_C]
  norm_num

end MF01.LastGate.ContactLift.Ends.Twins
