import NLA.MF01.JetTable19

/-! Recover the genuinely translated endpoint factor and the fixed
    correction polynomial from the compact table input. -/
open Polynomial
namespace MF01.JetRadix
open Axial
variable {R : Type*} [CommRing R] (z a b : R)

def Negligible (d : ℕ) : Prop :=
  ∀ i j k : ℕ, d < i+j+9*k → z^i*a^j*b^k=0

lemma Negligible.kills {d : ℕ} (h : Negligible z a b d) :
    Kills z a b false d := by
  intro n u hn hu
  rw [val,h _ _ _ (by have ht := hu.1;unfold weight at ht;omega),zero_mul]

def EvenNegligible (d : ℕ) : Prop :=
  (∀ i j : ℕ, d < i+j → 0<j → z^i*a^j=0) ∧ 19*z^(d+1)=0

lemma EvenNegligible.kills {d : ℕ} (h : EvenNegligible z a d) :
    Kills z a 0 true d := by
  intro n u hn hu
  have ht := hu.1
  unfold weight at ht
  unfold val
  by_cases hb : u.1.b=0
  · rw [hb,pow_zero,mul_one]
    by_cases ha : u.1.a=0
    · rw [ha,pow_zero,mul_one]
      obtain ⟨w,hw⟩ := hu.2 rfl (by omega) ha hb
      rw [hw,Int.cast_mul,Int.cast_ofNat]
      calc
        _ = (19*z^(d+1))*z^(u.1.z-(d+1))*(w:R) := by
          rw [mul_assoc (19:R),← pow_add,Nat.add_sub_of_le (by omega)]
          ring
        _ = 0 := by rw [h.2,zero_mul,zero_mul]
    rw [h.1 _ _ (by omega) (by omega),zero_mul]
  rw [zero_pow hb,mul_zero,zero_mul]

lemma endpoint_entry (d i : ℕ) (hi : i ≤ d) :
    apply z a b (endpoint d) i =
      (C (-(2*z))*X)^i*C ((↑((19:ℕ).choose i)):R) := by
  have ht : i<d+1 := by omega
  simp only [apply,endpoint,List.getD,List.getElem?_map,List.getElem?_range ht,
    Option.map_some,Option.getD_some,JetRadix.eval,JetRadix.val]
  simp [← C_mul_X_pow_eq_monomial]
  ring

lemma input_endpoint (d : ℕ) (hd : 19 ≤ d) :
    sum z a b d (endpoint d) = (1+C (-(2*z))*X)^19 := by
  rw [add_comm,add_pow,JetRadix.sum]
  have h : ∑ i ∈ Finset.range (d+1), apply z a b (endpoint d) i =
      ∑ i ∈ Finset.range 20, apply z a b (endpoint d) i := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hi'
    rw [Finset.mem_range] at hi hi'
    rw [endpoint_entry _ _ _ _ _ (by omega),Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero,map_zero,mul_zero]
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [endpoint_entry _ _ _ _ _ (by omega),one_pow,mul_one,map_natCast]

noncomputable def extraTerm (i : ℕ) : R[X] :=
  if i=0 then 0 else C (z^(i-1)*a*(fixed.getD (i-1) 0:R))*X^(i+4)

noncomputable def fixedPoly : R[X] :=
  ∑ j ∈ Finset.range 19, C (z^j*a*(fixed.getD j 0:R))*X^(j+5)

lemma extra_entry (d i : ℕ) (hi : i ≤ d) :
    apply z a b (correction d true) i =
      extraTerm z a i + if i=9 then C b * X^13 else 0 := by
  have ht : i<d+1 := by omega
  simp only [apply,correction,List.getD,List.getElem?_map,List.getElem?_range ht,
    Option.map_some,Option.getD_some,eval_append,extraTerm,Bool.true_and,decide_eq_true_eq]
  split_ifs <;> simp [JetRadix.eval,JetRadix.val,← C_mul_X_pow_eq_monomial]

lemma input_extra (d : ℕ) (hd : 19 ≤ d) :
    sum z a b d (correction d true)=fixedPoly z a+C b*X^13 := by
  rw [JetRadix.sum]
  have h : ∑ i ∈ Finset.range (d+1), apply z a b (correction d true) i =
      ∑ i ∈ Finset.range (d+1), (extraTerm z a i + if i=9 then C b * X^13 else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    exact extra_entry z a b d i (by omega)
  rw [h,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (show 9 ∈ Finset.range (d+1) by
    rw [Finset.mem_range];omega)]
  congr 1
  rw [Finset.sum_range_succ',extraTerm,if_pos rfl,add_zero,fixedPoly]
  have he : ∀ i, extraTerm z a (i+1)=C (z^i*a*(fixed.getD i 0:R))*X^(i+5) := by
    intro i
    rw [extraTerm,if_neg (by omega),Nat.add_sub_cancel]
  simp only [he]
  symm
  apply Finset.sum_subset (Finset.range_mono hd)
  intro i _ hi
  rw [Finset.mem_range] at hi
  rw [List.getD,List.getElem?_eq_none (show fixed.length ≤ i by
    rw [show fixed.length=19 by decide];omega)]
  simp

noncomputable def original (M : R[X]) :=
  (1+C (-(2*z))*X)^19*M + (fixedPoly z a + C b*X^13)

theorem System.normalized {p : System} {d rad : ℕ} {t : R}
    (hd : 19 ≤ d) (h0 : p.base=endpoint d) (he : p.extra=correction d true)
    (ht : t*(p.data.d:R)=1)
    (hv : Negligible z a b d) (hs : p.support false d)
    (hh : ∀ i : Fin (d+1), p.testAt rad i.val=true) :
    Rows 1 (original z a b (sum z a b d p.data.m*C t))
      (sum z a b d p.data.s*C t) (sum z a b d p.data.b*C t)
      (sum z a b d p.data.l*C t) (sum z a b d p.data.r17*X^p.index*C t)
      ((sum z a b d p.data.r21).coeff 0*t) ((sum z a b d p.data.r25).coeff 0*t) := by
  have h := (p.rows z a b (hv.kills z a b) hs hh).unit ht
  rw [h0,he,input_endpoint z a b d hd,input_extra z a b d hd] at h
  have hu : C (p.data.d:R)*C t=1 := by rw [← map_mul,mul_comm,ht,map_one]
  rw [add_mul,mul_assoc,mul_assoc (_+_),hu,mul_one] at h
  exact h

end MF01.JetRadix
