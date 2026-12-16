import NLA.MF01.BalancedPrimitive

/-! Recover the independent Hermite coordinate in the fraction field,
    and its two integral products. The contact value fixes the
    integration constant exactly, not only in the residue field. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.Balanced

variable {K : Type*} [Field K] [CharZero K] {V : ValuationSubring K}
variable (c : LocalData V 13 13)
local notation "π" => residue V
local notation "ι" => V.subtype

noncomputable def A := c.U.coeff 25*25
noncomputable def B := c.U.coeff 13-71*A c*c.z^12
noncomputable def g := ι (A c)/13

lemma nzA : A c≠0 := mul_ne_zero (c.lead_ne (by decide) (by decide)) (by norm_num)
lemma nzg : g c≠0 := div_ne_zero (fun he => nzA c (Subtype.ext he)) (by norm_num)
lemma gA : 13*g c=ι (A c) := by rw [g,mul_div_cancel₀ _ (by norm_num : (13:K)≠0)]

lemma derivative_U : derivative c.U=block c.z 12 12*C (A c) :=
  c.derivative_eq (by decide) (by decide)

lemma U_zero : c.U.coeff 0=0 := by
  have he := congrArg (Polynomial.eval c.z) (odd_of_deriv (derivative_U c))
  obtain ⟨hl,hr⟩ := c.values (by decide) (by decide)
  rw [eval_add,eval_comp,eval_neg,eval_X,hl,hr,eval_C,neg_add_cancel] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)

lemma relation : A c*c.z^12=13*B c := by
  have h := congrArg (fun p : V[X] => p.coeff 12) (derivative_U c)
  simp only [coeff_derivative,coeff_mul_C,middle] at h
  norm_num only [Nat.cast_ofNat,Nat.reduceAdd] at h
  unfold B
  linear_combination -h

lemma gB : g c*(ι c.z)^12=ι (B c) := by
  apply mul_left_cancel₀ (show (13:K)≠0 by norm_num)
  rw [← mul_assoc,gA,← map_pow,← map_mul,relation,map_mul,map_ofNat]

lemma nzB : B c≠0 := by
  intro h
  have he := relation c
  rw [h,mul_zero] at he
  exact mul_ne_zero (nzA c) (pow_ne_zero 12 c.hz) he

lemma g_integral : g c ∈ V ↔ (13:V) ∣ A c := by
  constructor
  · intro hg
    refine ⟨⟨g c,hg⟩,?_⟩
    apply Subtype.ext
    change ι (A c)=ι (13*_)
    rw [map_mul,map_ofNat,← gA]
    rfl
  rintro ⟨u,hu⟩
  have he : g c=ι u := by
    apply mul_left_cancel₀ (show (13:K)≠0 by norm_num)
    rw [gA,hu,map_mul,map_ofNat]
  rw [he]
  exact u.property

variable [CharP (ResidueField V) 13]

lemma scaled_U : C (13:V)*c.U=C (A c)*H c.z := by
  apply primitive_unique
  · rw [coeff_C_mul,U_zero,mul_zero]
  · rw [coeff_C_mul,H_zero,mul_zero]
  rw [derivative_C_mul,derivative_C_mul,derivative_U,H_deriv]
  ring

lemma exact_U : c.U.map ι=C (g c)*(H c.z).map ι := by
  apply mul_left_cancel₀ (show C (13:K)≠0 from C_ne_zero.mpr (by norm_num))
  have he := congrArg (Polynomial.map ι) (scaled_U c)
  rw [Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,map_ofNat] at he
  rw [he,← mul_assoc,← map_mul,gA]

lemma exact_P :
    c.P.map ι=block (ι c.z) 13 13*(c.Q.map ι)+C (g c)*(H c.z).map ι := by
  rw [c.split_output,Polynomial.map_add,Polynomial.map_mul,block_map,exact_U,add_comm]

lemma mod_B : π (B c)=π (c.U.coeff 13) := by
  have hz := congrArg π (relation c)
  rw [map_mul π 13,map_ofNat,char13,zero_mul] at hz
  rw [B,mul_assoc,map_sub,map_mul,hz,mul_zero,sub_zero]

omit [CharZero K] in
lemma mod_A : π (A c)=0 ↔ π (c.U.coeff 25)=0 := by
  have hn : (25:ResidueField V)≠0 := by
    exact_mod_cast (show ((25:ℕ):ResidueField V)≠0 from fun he =>
      (by decide : ¬13∣25) ((CharP.cast_eq_zero_iff _ 13 _).mp he))
  rw [A,map_mul,map_ofNat,mul_eq_zero,or_iff_left hn]

end MF01.LastGate.Balanced
