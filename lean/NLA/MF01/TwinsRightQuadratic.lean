import NLA.MF01.TwinsDefect

/-! Reconstruct the exact quadratic on the right. The differential
identity applies over the original valuation ring before taking
any residues. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {t : V} {P T : V[X]}

lemma Compare.quadratic (h : Compare t 16 6 14 (P^2) T)
    (hd : P.natDegree≤8) (ht : P.coeff 8=1) (hn : T.natDegree<8) :
    P^2=X^14*quadBase ((P^2).coeff 15) ((P^2).coeff 14)+short P := by
  have he : (P^2).natDegree≤16 := by rw [natDegree_pow];omega
  have hm : (P^2).coeff 16=1 := by
    rw [sq,(leading_pair hd hd).1,ht,mul_one]
  obtain ⟨h2,h1,h0⟩ := quad_top ((P^2).coeff 15) ((P^2).coeff 14)
  ext i
  rw [coeff_add,short,coeff_pack]
  by_cases hi : i<14
  · rw [X_pow_dvd_iff.mp (dvd_mul_right (X^14) (quadBase ((P^2).coeff 15) ((P^2).coeff 14))) i hi,zero_add]
    by_cases hj : i<8
    · rw [if_pos hj]
    rw [if_neg hj,h.zero i (by omega) hi (hn.trans_le (by omega))]
  rw [if_neg (by omega),add_zero]
  by_cases hx : 16 < i
  · rw [coeff_eq_zero_of_natDegree_lt (he.trans_lt hx),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by unfold quadBase;compute_degree) hx)]
  interval_cases i
  · rw [coeff_X_pow_mul _ 14 0,h0]
  · rw [coeff_X_pow_mul _ 14 1,h1]
  rw [coeff_X_pow_mul _ 14 2,h2,hm]

lemma Compare.transfer_five (h : Compare t 16 6 14 (P^2) T)
    (hd : P.natDegree≤8) (ht : P.coeff 8=1) (hn : T.natDegree<8)
    (h11 : IsUnit (11:V)) {M : V[X]} (he : T=C (t^2)*M) :
    π (M.coeff 5)=0 := by
  have h6 : t^2∣(short P).coeff 6 := by
    have hu := h.early 6 le_rfl
    rw [he,coeff_C_mul,Nat.sub_self,pow_zero,mul_one] at hu
    rw [short,coeff_pack,if_pos (by decide),← hu]
    exact dvd_mul_right _ _
  have h7 : t^2∣(short P).coeff 7 := by
    rw [short,coeff_pack,if_pos (by decide),h.late 7 (by decide) (by decide),he,coeff_C_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hu : (short P).natDegree≤7 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi;rw [short,coeff_pack,if_neg (by omega)]
  obtain ⟨u,hh⟩ := defect_fifth hd ht (h.quadratic hd ht hn) hu h6 h7 h11
  rw [short,coeff_pack,if_pos (by decide)] at hh
  have hx := h.early 5 (by decide)
  rw [he,coeff_C_mul,hh,mul_assoc] at hx
  rw [mul_left_cancel₀ (pow_ne_zero _ h.live) hx,map_mul,map_pow,h.small]
  norm_num

end MF01.LastGate.ContactLift.Ends.Twins
