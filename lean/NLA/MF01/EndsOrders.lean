import NLA.MF01.EndsDifferential

/-! At 16+16 the seventh coefficient forces the resonant term
to vanish. At 12+20 the resonance only starts at index seven. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends
variable {F : Type*} [Field F] [CharP F 13] {A : F[X]} {u : F}

lemma pair_left (h : X^15∣wr (X^8*(X-1)^8) A) :
    ∃ z : F, X^8∣A-C z*X^3*(X-1)^16 := by
  have hn (k : ℕ) (hk : k≤15-8) (h3 : k≠3) : 2*((8:ℕ):F)≠(k:F) := by
    intro he
    have hz : ((2*8-k:ℕ):F)=0 := by
      rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,he,sub_self]
    have := (CharP.cast_eq_zero_iff _ 13 _).mp hz
    omega
  have he := resonance (A:=A) (s:=8) (d:=15) (x:=0) (r:=3) (U:=(X-1)^8)
    (by simp) (by rw [map_zero,sub_zero];exact h) (by decide)
    ((index_eq (s:=8) (k:=3) (by decide) (by decide) (by decide)).mpr rfl) hn
  rwa [map_zero,sub_zero,← pow_mul] at he

lemma triple_right (h : (X-1)^18∣wr (X^6*(X-1)^10) A) :
    (X-1)^7∣A := by
  have hh : (X-C (1:F))^18∣wr ((X-C 1)^10*X^6) A := by
    rw [map_one,mul_comm];exact h
  rw [← map_one (C : F →+* F[X])]
  apply ascend (x:=1) (by simp) hh (i:=0) (by simp) (by decide) (by decide)
  intro k _ hk h0
  have := (index_eq (s:=10) (k:=k) (by decide) (by decide) (by omega)).mp h0
  omega

lemma pair_zero (ha : A.natDegree≤12) (h : X^15∣wr (X^8*(X-1)^8) A)
    (hy : (X-1)^8∣A+C u) : u=0 ∧ A=0 := by
  obtain ⟨z,hz⟩ := pair_left h
  obtain ⟨Q,hQ⟩ := hy
  have hn : Q.natDegree≤4 := by
    by_cases h0 : Q=0
    · simp [h0]
    have hd := natDegree_add_le_of_degree_le ha (show (C u).natDegree≤12 by simp)
    rw [hQ,natDegree_mul (pow_ne_zero 8 one_ne_X) h0,deg_right] at hd
    omega
  have hx : X^8∣Q+C u*(X-1)^5-C z*X^3*(X-1)^8 := by
    apply (show IsCoprime ((X:F[X])^8) ((X-1)^8) from coprime01.pow).dvd_of_dvd_mul_left
    have hu : X^8∣C u*(X-1)^13+C u := by
      rw [frob13,show C u*(X^13-1)+C u=C u*X^13 by ring]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _
    convert dvd_add hz hu using 1
    linear_combination -hQ
  have hv := X_pow_dvd_iff.mp hx 7 (by decide)
  have h7 : ((X-1:F[X])^8).coeff 4=70 := by
    rw [show (X-1:F[X])=X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow]
    norm_num [Nat.choose]
  rw [coeff_sub,coeff_add,coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 4<7)),
    coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [deg_right];decide : ((X-1:F[X])^5).natDegree<7),
    mul_zero,zero_add,zero_sub,neg_eq_zero,mul_assoc,coeff_C_mul,
    coeff_X_pow_mul _ 3 4,h7] at hv
  have hu : (70:F)≠0 := by
    exact_mod_cast (show ((70:ℕ):F)≠0 from fun h => (by decide : ¬13∣70)
      ((CharP.cast_eq_zero_iff F 13 70).mp h))
  rw [(mul_eq_zero.mp hv).resolve_right hu,map_zero,zero_mul,zero_mul,sub_zero] at hz
  exact Quarter.contacts_zero ha ((pow_dvd_pow X (by decide : 6≤8)).trans hz) ⟨Q,hQ⟩

end MF01.LastGate.ContactLift.Ends
