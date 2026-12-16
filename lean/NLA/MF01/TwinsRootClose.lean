import NLA.MF01.TwinsBinomial

/-! Recover the first correction of the right cubic without
choosing a sign of the right quadratic parameter. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {P U N : V[X]} {t a β u v y d η : V} {x : ResidueField V}
variable [CharP (ResidueField V) 13]

lemma Signal.octic_close (s : Signal t P x a (t*β) U N u v y d η)
    (hp : P.natDegree≤8) (ht : P.coeff 8=1) :
    C (t^2)∣P-rightRoot a (t*β) := by
  let A := C (a^13)*(X^3+C a*X^2+C (t*β)*X)
  have hd : A.natDegree≤3 := by unfold A;compute_degree
  obtain ⟨hm,hn⟩ := rightRoot_bound a (t*β)
  apply high_dvd (A:=P+rightRoot a (t*β)) ((natDegree_add_le _ _).trans (max_le hp hm))
  · rw [coeff_add,ht,hn,one_add_one_eq_two];exact unit_two V (by decide : 2<13)
  have hh := rightRoot_sq (a:=a) (β:=β) s.thirteen
  rw [C_dvd_iff_dvd_coeff] at hh
  intro i
  left
  rw [show (P+rightRoot a (t*β))*(P-rightRoot a (t*β))=
      U-A-(rightRoot a (t*β)^2-X^14*quadBase a (t*β)-A) by linear_combination s.exact_sq,
    coeff_sub,coeff_sub,coeff_eq_zero_of_natDegree_lt (s.degree.trans_lt (by omega : 7<8+i)),
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 3<8+i)),sub_zero,zero_sub]
  exact dvd_neg.mpr (hh _)

lemma Signal.cubic_close (s : Signal t P x a (t*β) U N u v y d η)
    (hp : P.natDegree≤8) (ht : P.coeff 8=1) :
    ∃ k, (P^2).coeff 3=a^13+t^2*k := by
  have hh := dvd_add (dvd_mul_of_dvd_left (s.octic_close hp ht) (P+rightRoot a (t*β)))
    (rightRoot_sq (a:=a) (β:=β) s.thirteen)
  let A := C (a^13)*(X^3+C a*X^2+C (t*β)*X)
  have hu : C (t^2)∣P^2-X^14*quadBase a (t*β)-A := by
    convert hh using 1;unfold A;ring
  rw [C_dvd_iff_dvd_coeff] at hu
  have he := hu 3
  have h0 : A.coeff 3=a^13 := by
    unfold A;rw [coeff_C_mul,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul];norm_num [coeff_X_pow,coeff_X]
  rw [coeff_sub,coeff_sub,
    X_pow_dvd_iff.mp (dvd_mul_right (X^14) (quadBase a (t*β))) 3 (by decide),sub_zero,h0] at he
  obtain ⟨k,hk⟩ := he
  exact ⟨k,by linear_combination hk⟩

end MF01.LastGate.ContactLift.Ends.Twins
