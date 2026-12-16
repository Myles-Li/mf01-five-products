import NLA.MF01.TwinsSlope

/-! Integral centers for the two octics and their quartic roots.
Keeping the residual multiples of thirteen makes the later comparisons
valid in the original valuation ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


noncomputable def baseP (a : R) : R[X] :=
  pack 9 (fun i => match i with
    | 0 => a^8
    | 2 => -a^6
    | 3 => 2*a^5
    | 4 => a^4
    | 5 => 2*a^3
    | 6 => -a^2
    | 8 => 1
    | _ => 0)

noncomputable def baseU (a : R) : R[X] :=
  pack 5 (fun i => match i with
    | 0 => 2*a^4
    | 1 => a^3
    | 2 => 6*a^2
    | 4 => 1
    | _ => 0)

noncomputable def baseW (a : R) : R[X] :=
  pack 5 (fun i => match i with
    | 0 => 2*a^4
    | 1 => 3*a^3
    | 2 => 6*a^2
    | 3 => 10*a
    | _ => 1)

lemma pack_deg {n : ℕ} (f : ℕ → R) : (pack (n+1) f).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi;rw [coeff_pack,if_neg (by omega)]

lemma baseP_bound (a : R) : (baseP a).natDegree≤8 ∧ (baseP a).coeff 8=1 :=
  ⟨pack_deg _,by norm_num [baseP,coeff_pack]⟩

lemma baseU_bound (a : R) : (baseU a).natDegree≤4 ∧ (baseU a).coeff 4=1 :=
  ⟨pack_deg _,by norm_num [baseU,coeff_pack]⟩

lemma baseW_bound (a : R) : (baseW a).natDegree≤4 ∧ (baseW a).coeff 4=1 :=
  ⟨pack_deg _,by norm_num [baseW,coeff_pack]⟩

lemma conv_n (p q : R[X]) (i : ℕ) : (p*q).coeff i=
    ∑ j ∈ Finset.range (i+1), p.coeff j*q.coeff (i-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => p.coeff j*q.coeff k)]

lemma baseU_rows (a : R) :
    (baseU a^2-baseP a).coeff 3=10*a^5 ∧
    (baseU a^2-baseP a).coeff 4=39*a^4 ∧
    (baseU a^2-baseP a).coeff 5=0 ∧
    (baseU a^2-baseP a).coeff 6=13*a^2 ∧
    (baseU a^2-baseP a).coeff 7=0 := by
  simp only [sq,coeff_sub,conv_n]
  norm_num [Finset.sum_range_succ,baseU,baseP,coeff_pack]
  repeat' constructor
  all_goals ring

set_option maxHeartbeats 500000 in
lemma baseP_rows (a : R) :
    (baseP a^2).coeff 3=4*a^13 ∧
    (baseP a^2).coeff 5=0 ∧ (baseP a^2).coeff 6=0 ∧ (baseP a^2).coeff 7=0 ∧
    (baseP a^2).coeff 8=13*a^8 ∧ (baseP a^2).coeff 9=0 ∧
    (baseP a^2).coeff 10=0 ∧ (baseP a^2).coeff 11=0 := by
  simp only [sq,conv_n]
  norm_num [Finset.sum_range_succ,baseP,coeff_pack]
  repeat' constructor
  all_goals ring

end MF01.LastGate.ContactLift.Ends.Twins
