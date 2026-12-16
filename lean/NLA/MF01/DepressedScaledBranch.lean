import NLA.MF01.DepressedScaledTests

/-! At b=0 the cubic in c and d splits. The two nontrivial lines can
    be checked together by reducing k²+4k+1 to zero. -/
open Polynomial
namespace MF01.LastGate.Depressed.Scaled
open Relations
variable {F : Type*} [Field F] [CharP F 13] {c d k l t : F} {Y : F[X]}

lemma split_zero (h : quadD 0 c d=0) :
    c=0 ∨ ∃ k : F, c=k*d ∧ k^2+4*k+1=0 := by
  unfold quadD delta numE numF at h
  have he : c*(c+6*d)*(c-2*d)=0 := by
    linear_combination 3*h+(4*c^3+c^2*d)*(zero13 (F:=F))
  rcases mul_eq_zero.mp he with h1|h2
  · rcases mul_eq_zero.mp h1 with hc|hk
    · exact .inl hc
    exact .inr ⟨-6,by linear_combination hk,by linear_combination zero13 (F:=F)⟩
  exact .inr ⟨2,sub_eq_zero.mp h2,by linear_combination zero13 (F:=F)⟩

lemma trivial_line (h : scaledTests 0 0 d l t) : False := by
  obtain ⟨⟨ht,-,-,-,-,h19,-⟩,-,-⟩ := h
  have hs : input3 (0:F) 0 d=1+C d*X^4 := by simp [input3,numE,numF]
  have he : input3 (0:F) 0 d ^ 7=Polynomial.expand F 4 ((1+C d*X)^7) := by
    rw [map_pow,map_add,map_one,map_mul,expand_C,expand_X,hs]
  rw [he,coeff_expand (by decide : 0<4),coeff_expand (by decide : 0<4),
    if_neg (by decide),if_neg (by decide),mul_zero,zero_sub,eq_comm,neg_eq_zero] at h19
  exact div_ne_zero ht two_unit13 h19

lemma on_line (hk : k^2+4*k+1=0) (d : F) :
    input3 0 (k*d) d=1+C (k*d)*X^3+C d*X^4+C (-2*d^2)*X^5+C ((2-k)*d^2)*X^6 := by
  have hn : delta (0:F) 1≠0 := by
    rw [delta,mul_zero,sub_zero,one_pow,mul_one]
    exact neg_ne_zero.mpr Zero.nz6
  have he : numE 0 (k*d) d 1/delta 0 1= -2*d^2 := by
    apply (div_eq_iff hn).mpr
    unfold numE delta
    linear_combination d^2*hk-d^2*(zero13 (F:=F))
  have hf : numF 0 (k*d) d 1/delta 0 1=(2-k)*d^2 := by
    apply (div_eq_iff hn).mpr
    unfold numF delta
    linear_combination -d^2*hk+d^2*(zero13 (F:=F))
  rw [input3,he,hf,map_zero,zero_mul,add_zero]

structure Branch (Y : F[X]) (d k : F) : Prop where
  line : k^2+4*k+1=0
  start : Y.coeff 0=1
  y1 : Y.coeff 1=0
  y2 : Y.coeff 2=0
  s3 : (Y^2).coeff 3=k*d
  s4 : (Y^2).coeff 4=d
  s5 : (Y^2).coeff 5= -2*d^2
  s6 : (Y^2).coeff 6=(2-k)*d^2
  rest : ∀ i : ℕ, 6 < i → i ≤ 20 → (Y^2).coeff i=0

lemma initial (hk : k^2+4*k+1=0) (d : F) : Branch (input3 0 (k*d) d ^ 7) d k := by
  let T := input3 0 (k*d) d
  have hh : X^3∣T-1 := by
    rw [X_pow_dvd_iff]
    intro i hi
    interval_cases i <;> simp only [T,on_line hk,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_one] <;> norm_num
  have hv := sub_dvd_pow_sub_pow T 1 7
  rw [one_pow] at hv
  have h0 := coeff_dvd_sub hh (by decide : 0<3)
  have h1 := coeff_dvd_sub hh (by decide : 1<3)
  rw [coeff_one_zero] at h0
  rw [coeff_one,if_neg (by decide)] at h1
  obtain ⟨R,hr⟩ := frob_start h0
  rw [h1,zero_pow (by decide),map_zero,zero_mul,add_zero] at hr
  have hp : X^26∣(T^7)^2-T := by
    refine ⟨R*T,?_⟩
    rw [← pow_mul,show 7*2=13+1 by decide,pow_succ,hr]
    ring
  have hs (i : ℕ) (hi : i<26) := coeff_dvd_sub hp hi
  change Branch (T^7) d k
  refine ⟨hk,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [coeff_one_zero] using coeff_dvd_sub (hh.trans hv) (by decide : 0<3)
  · simpa [coeff_one] using coeff_dvd_sub (hh.trans hv) (by decide : 1<3)
  · simpa [coeff_one] using coeff_dvd_sub (hh.trans hv) (by decide : 2<3)
  · rw [hs 3 (by decide)]
    simp only [T,on_line hk,coeff_add,coeff_C_mul_X_pow,coeff_one]
    norm_num
  · rw [hs 4 (by decide)]
    simp only [T,on_line hk,coeff_add,coeff_C_mul_X_pow,coeff_one]
    norm_num
  · rw [hs 5 (by decide)]
    simp only [T,on_line hk,coeff_add,coeff_C_mul_X_pow,coeff_one]
    norm_num
  · rw [hs 6 (by decide)]
    simp only [T,on_line hk,coeff_add,coeff_C_mul_X_pow,coeff_one]
    norm_num
  intro i hi hu
  rw [hs i (by omega),show T=input3 0 (k*d) d from rfl,on_line hk]
  simp only [coeff_add,coeff_one,coeff_C_mul_X_pow,if_neg (by omega : i≠0),
    if_neg (by omega : i≠3),if_neg (by omega : i≠4),if_neg (by omega : i≠5),
    if_neg (by omega : i≠6),add_zero]

end MF01.LastGate.Depressed.Scaled
