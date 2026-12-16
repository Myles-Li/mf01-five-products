import NLA.MF01.TwinsOctic

/-! The degree-five Taylor coefficient of the upper error is
read before reducing modulo the maximal ideal. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

lemma slice {P R : V[X]} {t : V} {m : ℕ} (ht : π t=0)
    (h : ∀ i, P.coeff i=R.coeff i*t^(m+5-i)) :
    ∃ D : V[X], X^6∣P-C (t^m)*D ∧ D.map π=C (π (R.coeff 5))*X^5 := by
  refine ⟨pack 6 (fun i => R.coeff i*t^(5-i)),?_,?_⟩
  · apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,coeff_C_mul,coeff_pack,if_pos hi,h,show m+5-i=m+(5-i) by omega,pow_add]
    ring
  ext i
  rw [coeff_map,coeff_pack,coeff_C_mul_X_pow]
  by_cases hi : i<6
  · rw [if_pos hi]
    by_cases he : i=5
    · rw [if_pos he,he,Nat.sub_self,pow_zero,mul_one]
    rw [if_neg he,map_mul,map_pow,ht,zero_pow (by omega : 5-i≠0),mul_zero]
  rw [if_neg hi,if_neg (by omega),map_zero]

lemma fifth_cut {A S P Q R K : V[X]} {t : V} (ht : t≠0) (ht0 : π t=0)
    (hf : Fits t 8 P R) (hq : (Q.map π).eval 0=1)
    (hS : S-P*Q=C (t^10)*K) (hA : X^6∣S^2-C (t^10)*A) :
    ∃ M : V[X], X^6∣A-C t*M ∧ X^6∣M.map π-C (π ((R^2).coeff 5))*X^5 := by
  obtain ⟨E,hE,_⟩ := slice (m:=3) ht0 hf.coeff
  obtain ⟨D,hD,hD0⟩ := slice (m:=11) ht0 hf.sq_coeff
  let M := D*Q^2+C (t^2)*2*E*Q*K+C (t^9)*K^2
  refine ⟨M,?_,?_⟩
  · apply cancel_scalar (pow_ne_zero 10 ht) (monic_X.pow 6)
    have hs := dvd_mul_of_dvd_left hD (Q^2)
    have hp := dvd_mul_of_dvd_left hE (2*C (t^10)*Q*K)
    rw [sub_eq_iff_eq_add.mp hS] at hA
    convert dvd_sub (dvd_add hs hp) hA using 1
    simp only [M,map_pow]
    ring
  have hd : X∣(Q.map π)^2-1 := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_pow,hq,eval_one,one_pow,sub_self]
  obtain ⟨B,hB⟩ := hd
  have hm : M.map π=C (π ((R^2).coeff 5))*X^5*(Q.map π)^2 := by
    simp only [M,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,hD0,
      map_pow,ht0,zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (9:ℕ)≠0),
      map_zero,zero_mul,add_zero]
  rw [hm]
  exact ⟨C (π ((R^2).coeff 5))*B,by linear_combination C (π ((R^2).coeff 5))*X^5*hB⟩

end MF01.LastGate.ContactLift.Ends.Twins
