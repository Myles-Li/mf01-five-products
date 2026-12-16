import NLA.MF01.DepressedZeroRelations

/-! Sparse and even inputs cannot have θ nonzero in the zero-gap chart. -/
open Polynomial
namespace MF01.LastGate.Depressed.Zero
variable {F : Type*} [Field F] {T Y A G : F[X]} {θ lam : F}
variable (h : Data T Y A G θ lam)
local notation "b" => T.coeff 2
local notation "c" => T.coeff 3
local notation "d" => T.coeff 4
local notation "e" => T.coeff 5
local notation "f" => T.coeff 6
include h

lemma shape :
    T=1+C b*X^2+C c*X^3+C d*X^4+C e*X^5+C f*X^6 := by
  ext i
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_one]
  by_cases hi : i≤6
  · interval_cases i <;> norm_num [h.u,h.next]
  rw [coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt (by omega : 6 < i)),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)]
  ring

variable [CharP F 13] (ht : θ≠0)
include ht

lemma hit (hx : (T^7).coeff 19=0) (hy : lam*(T^7).coeff 6=0) : False := by
  have he := h.c19
  rw [hx,hy,zero_sub,eq_comm,neg_eq_zero] at he
  exact div_ne_zero ht two_unit13 he

lemma sparse {m : ℕ} (hm : 0<m) (h6 : ¬m∣6) (h19 : ¬m∣19) {z : F}
    (hz : T=1+C z*X^m) : False := by
  have he : T^7=Polynomial.expand F m ((1+C z*X)^7) := by
    rw [map_pow,map_add,map_one,map_mul,expand_C,expand_X,hz]
  apply hit h ht
  · rw [he,coeff_expand hm,if_neg h19]
  rw [he,coeff_expand hm,if_neg h6,mul_zero]

lemma b_nonzero (r : Relations b c d e f 1 0) : b≠0 := by
  intro hb
  rw [hb] at r
  obtain ⟨hc,hf,hd⟩ := at_zero r
  have he := shape h
  rw [hb,hc,hf,map_zero,zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero] at he
  rcases mul_eq_zero.mp hd with hd|hd
  · rw [hd,map_zero,zero_mul,add_zero] at he
    exact sparse h ht (by decide : 0<5) (by decide) (by decide) he
  rw [hd,map_zero,zero_mul,add_zero] at he
  exact sparse h ht (by decide : 0<4) (by decide) (by decide) he

lemma c_nonzero (r : Relations b c d e f 1 0) (hb : b≠0) : c≠0 := by
  intro hc
  obtain ⟨hf,he⟩ := lines r
  rw [hc,mul_zero,mul_zero,zero_mul,sub_zero] at he
  have he0 := (mul_eq_zero.mp he).resolve_left hb
  have hx : T^7=Polynomial.expand F 2 ((1+C b*X+C d*X^2+C f*X^3)^7) := by
    rw [map_pow,map_add,map_add,map_add,map_one,map_mul,map_mul,map_mul,expand_C,
      expand_C,expand_C,map_pow,map_pow,expand_X,← pow_mul,← pow_mul]
    congr 1
    simpa only [hc,he0,map_zero,zero_mul,add_zero] using shape h
  have h17 := h.c17
  rw [show (T^7).coeff 17=0 by
    rw [hx,coeff_expand (by decide : 0<2),if_neg (by decide)]] at h17
  apply hit h ht
  · rw [hx,coeff_expand (by decide : 0<2),if_neg (by decide)]
  have hu : Centered T := ⟨h.u,h.next,h.deg⟩
  obtain ⟨-,-,-,-,h4,-,h6,-⟩ := hu.pow_low (by decide : 4≤7)
  have h64 : (T^7).coeff 6=8*b*(T^7).coeff 4 := by
    rw [h4,h6,hf,hc]
    norm_num [Nat.choose]
    linear_combination -7*b^3*(zero13 (F:=F))
  rw [h64,mul_left_comm,← h17,mul_zero]

end MF01.LastGate.Depressed.Zero
