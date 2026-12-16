import NLA.MF01.TwinsSplit

/-! A first correction at the physical scale. Its leading monomial
is fixed before translating back to the original variable. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

lemma cut {n : ℕ} {P : V[X]} {t : V} (ht : π t=0) (d : ℕ → V)
    (h : ∀ i≤n, P.coeff i=d i*t^(n+1-i)) :
    ∃ Q : V[X], X^(n+1)∣P-C t*Q ∧ Q.map π=C (π (d n))*X^n ∧ Q.natDegree≤n := by
  refine ⟨pack (n+1) (fun i => d i*t^(n-i)),?_,?_,?_⟩
  · apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,coeff_C_mul,coeff_pack,if_pos hi,h i (by omega),
      show n+1-i=n-i+1 by omega,pow_succ]
    ring
  · ext i
    rw [coeff_map,coeff_pack,coeff_C_mul_X_pow]
    by_cases hi : i<n+1
    · rw [if_pos hi]
      by_cases he : i=n
      · rw [if_pos he,he,Nat.sub_self,pow_zero,mul_one]
      rw [if_neg he,map_mul,map_pow,ht,zero_pow (by omega : n-i≠0),mul_zero]
    rw [if_neg hi,if_neg (by omega),map_zero]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi;rw [coeff_pack,if_neg (by omega)]

lemma fit_cut {n : ℕ} {P Q : V[X]} {t : V}
    (ht : π t=0) (hp : P.Monic) (hd : P.natDegree=n+1) (hf : Fits t (n+1) P Q) :
    ∃ R : V[X], P=X^(n+1)+C t*R ∧ R.map π=C (π (Q.coeff n))*X^n := by
  obtain ⟨R,he,hr,hn⟩ := cut (P:=P) (n:=n) ht Q.coeff (fun i _ => hf.coeff i)
  refine ⟨R,?_,hr⟩
  apply Polynomial.ext
  intro i
  rw [coeff_add,coeff_X_pow]
  by_cases hi : i<n+1
  · rw [if_neg hi.ne,zero_add]
    have hh := X_pow_dvd_iff.mp he _ hi
    rwa [coeff_sub,sub_eq_zero] at hh
  rw [coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le t R).trans_lt
    (hn.trans_lt (by omega : n < i))),add_zero]
  by_cases he' : i=n+1
  · rw [if_pos he',he',← hd];exact hp.coeff_natDegree
  rw [if_neg he',coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]

lemma undo {P Q : V[X]} {t : V} {n m : ℕ} {a : ResidueField V}
    (h : taylor 1 P=X^n+C t*Q) (hr : Q.map π=C a*X^m) :
    ∃ R : V[X], P=(X-1)^n+C t*R ∧ R.map π=C a*(X-1)^m := by
  refine ⟨taylor (-1) Q,?_,?_⟩
  · have he := congrArg (taylor (-1:V)) h
    rw [taylor_taylor,neg_add_cancel,taylor_zero,map_add,taylor_pow,taylor_X,map_neg,
      map_one,taylor_mul,taylor_C,← sub_eq_add_neg] at he
    exact he
  rw [map_taylor,map_neg,map_one,hr,taylor_mul,taylor_C,taylor_pow,taylor_X,
    map_neg,map_one,← sub_eq_add_neg]

end MF01.LastGate.ContactLift.Ends.Twins
