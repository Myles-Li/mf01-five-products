import NLA.MF01.LastRemainder

/-! When the orders sum to 27, compute the exceptional coefficient
*before* reduction. Differentiation in characteristic 13 alone would
lose it. The two high-order groups then have the same remainder. -/
open Polynomial IsLocalRing
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

lemma short_coeff (z : F) (ha : 1≤a) (hb : 14≤b) (hs : a+b=27) :
    (block z (a-1) (b-1)).coeff 12= -z^13 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have he : block z (a-1) (b-1) =
      block z (a-1) (b-14)*(X^13-C (z^13)) := by
    rw [block,block,show b-1=b-14+13 by omega,pow_add,sub_pow_char (p:=13),
      map_pow,mul_assoc]
  have ht := (block_monic z (a-1) (b-14)).coeff_natDegree
  rw [block_deg,show a-1+(b-14)=12 by omega] at ht
  rw [he,mul_sub,coeff_sub,coeff_mul_X_pow',if_neg (by decide),coeff_mul_C,ht,
    one_mul,zero_sub]

lemma sparse {R : F[X]} (h : R.natDegree≤26) (hd : derivative R=0)
    {i : ℕ} (hi : i≠0) (hj : i≠13) (hk : i≠26) : R.coeff i=0 := by
  by_cases hl : 26 < i
  · exact coeff_eq_zero_of_natDegree_lt (h.trans_lt hl)
  have hn : (i:F)≠0 := fun h0 => by
    have he := (CharP.cast_eq_zero_iff F 13 i).mp h0
    omega
  have he := congrArg (fun f : F[X] => f.coeff (i-1)) hd
  simp only [coeff_derivative,coeff_zero,← Nat.cast_succ,
    Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ i)] at he
  exact (mul_eq_zero.mp he).resolve_right hn

variable {K : Type*} [Field K] [CharZero K] {V : ValuationSubring K}
namespace LocalData
variable (c : LocalData V a b)

omit [CharZero K] in
lemma values (ha : 1≤a) (hb : 1≤b) : c.U.eval (-c.z) = -c.t ∧ c.U.eval c.z=c.t := by
  have hL := eval_eq_zero_of_dvd_of_eval_eq_zero c.rem_left
    (show eval (-c.z) ((X+C c.z)^a : V[X])=0 by simp [zero_pow (by omega : a≠0)])
  have hR := eval_eq_zero_of_dvd_of_eval_eq_zero c.rem_right
    (show eval c.z ((X-C c.z)^b : V[X])=0 by simp [zero_pow (by omega : b≠0)])
  rw [eval_add,eval_C,add_eq_zero_iff_eq_neg] at hL
  rw [eval_sub,eval_C,sub_eq_zero] at hR
  exact ⟨hL,hR⟩

lemma lead_ne (ha : 1≤a) (hb : 1≤b) : c.U.coeff (a+b-1)≠0 := by
  intro h
  have he := c.derivative_eq ha hb
  rw [h,zero_mul,map_zero,mul_zero] at he
  have hv := c.values ha hb
  rw [eq_C_of_derivative_eq_zero he,eval_C,eval_C] at hv
  exact mul_ne_zero (by norm_num : (2:V)≠0) c.ht (by linear_combination hv.1-hv.2)

lemma mid_coeff (ha : 1≤a) (hb : 1≤b) (hs : a+b=27) :
    c.U.coeff 13=(block c.z (a-1) (b-1)).coeff 12*(2*c.U.coeff 26) := by
  have h := congrArg (fun f : V[X] => f.coeff 12) (c.derivative_eq ha hb)
  simp only [coeff_derivative,coeff_mul_C,hs] at h
  norm_num at h
  apply mul_right_cancel₀ (by norm_num : (13:V)≠0)
  linear_combination h

variable [CharP (ResidueField V) 13]
local notation "π" => residue V

lemma remainder13 (ha : 1≤a) (hb : 14≤b) (hs : a+b=27) :
    c.U.map π = C (π (c.U.coeff 26))*X^26+
      C (-(π c.z)^13*(2*π (c.U.coeff 26)))*X^13+C (π (c.U.coeff 0)) := by
  have h13 : (13:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero _ 13
  have h26 : (26:ResidueField V)=0 := by linear_combination 2*h13
  have hd : derivative (c.U.map π)=0 := by
    rw [derivative_map,c.derivative_eq ha (by omega),hs,Polynomial.map_mul,
      Polynomial.map_C,map_mul,map_natCast]
    rw [show ((27-1:ℕ):ResidueField V)=0 from h26,mul_zero,map_zero,mul_zero]
  have hu : (c.U.map π).natDegree≤26 :=
    natDegree_map_le.trans (Nat.le_of_lt_succ (by
      have he := c.degU (by omega)
      omega))
  have hm := congrArg π (c.mid_coeff ha (by omega) hs)
  rw [map_mul,map_mul,map_ofNat,← coeff_map π 12,block_map,short_coeff _ ha hb hs] at hm
  ext i
  rw [coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C]
  by_cases h0 : i=0
  · subst i;norm_num [coeff_map]
  by_cases hi : i=13
  · subst i;norm_num [coeff_map,hm]
  by_cases hj : i=26
  · subst i;norm_num [coeff_map]
  rw [sparse hu hd h0 hi hj,if_neg hj,if_neg hi,if_neg h0,zero_add,zero_add]

end LocalData
end MF01.LastGate
