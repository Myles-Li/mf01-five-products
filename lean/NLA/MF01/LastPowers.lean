import NLA.MF01.LastFrob13

/-! Recover the two truncated roots by ordinary powers of a polynomial
of degree at most nine. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

lemma tenth_sq {U : F[X]} (hu : U.coeff 0=1) (d θ : F) :
    X^10∣(U^10)^2-approxS U d θ := by
  obtain ⟨R,hr⟩ := frob_start hu
  refine ⟨U^7*((C ((U.coeff 1)^13)+C (halfLift U d))*X^3+X^16*R)-C (θ/2)*X^9,?_⟩
  rw [← pow_mul,show 10*2=13+7 by decide,pow_add,hr,approxS]
  ring

namespace Core
noncomputable def top (r : Core F a b) := reflect 9 r.D

omit [CharP F 13] in
lemma top_const (r : Core F a b) : r.top.coeff 0=1 := by
  rw [top,coeff_reflect,revAt_le (by decide : 0≤9)]
  simpa only [r.degree] using r.monic.coeff_natDegree

theorem rootS (r : Core F a b) :
    X^20∣reflect 16 r.S-approxS r.top r.d r.θ := by
  have hs := rev_sq r.prog.degS (by decide : 20≤16+16) r.prog.degG
  change X^20∣(reflect 16 r.S)^2-reflect 32 (universal r.d r.θ r.D) at hs
  rw [rev_universal _ _ r.degree] at hs
  apply unique_rev _ (approx_const r.top_const r.d r.θ)
  · simpa only [top,sub_sub_sub_cancel_right] using dvd_sub hs (sq20 r.top_const r.d r.θ)
  rw [coeff_reflect,revAt_le (by decide : 0≤16)]
  exact r.prog.topS

theorem rootB (r : Core F a b) :
    X^10∣reflect 8 r.B-r.top^10 := by
  have hb := rev_sq r.prog.degB (by decide : 10≤8+8) r.prog.degJ
  have hs := (pow_dvd_pow _ (by decide : 10≤20)).trans r.rootS
  have hd : X^10∣(reflect 8 r.B)^2-approxS r.top r.d r.θ := by
    change X^10∣(reflect 8 r.B)^2-reflect 16 r.S at hb
    simpa only [sub_add_sub_cancel] using dvd_add hb hs
  apply unique_rev
  · rw [coeff_reflect,revAt_le (by decide : 0≤8)]
    exact r.prog.topB
  · have hu := r.top_const
    rw [coeff_zero_eq_eval_zero] at hu ⊢
    rw [eval_pow,hu,one_pow]
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hd (tenth_sq r.top_const r.d r.θ)

lemma s_coeff (r : Core F a b) {i : ℕ} (hi : i<20) :
    r.S.coeff (revAt 16 i)=(r.top^7).coeff i-
      (if 13≤ i then halfLift r.top r.d * (r.top^7).coeff (i-13) else 0)+
      (if i=19 then r.θ/2 else 0) := by
  have he := (X_pow_dvd_iff.mp r.rootS) i hi
  rw [coeff_sub,sub_eq_zero,coeff_reflect,approxS,mul_sub,mul_one,
    ← mul_assoc,mul_comm (r.top^7),coeff_add,coeff_sub,coeff_mul_X_pow',
    coeff_C_mul,coeff_C_mul_X_pow] at he
  exact he

lemma b_coeff (r : Core F a b) {i : ℕ} (hi : i<10) :
    r.B.coeff (revAt 8 i)=(r.top^10).coeff i := by
  have he := (X_pow_dvd_iff.mp r.rootB) i hi
  rw [coeff_sub,sub_eq_zero,coeff_reflect] at he
  exact he

lemma ninth (r : Core F a b) : (r.top^10).coeff 9=0 := by
  have he := X_pow_dvd_iff.mp r.rootB 9 (by decide)
  have hn : (reflect 8 r.B).natDegree < 9 :=
    natDegree_reflect_le.trans_lt (max_lt (by decide) (r.prog.degB.trans_lt (by decide)))
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt hn,zero_sub,neg_eq_zero] at he
  exact he

lemma tail_root (r : Core F a b) {i : ℕ} (hl : 16< i) (hu : i<20) :
    (r.top^7).coeff i-halfLift r.top r.d*(r.top^7).coeff (i-13)+
      (if i=19 then r.θ/2 else 0)=0 := by
  have he := r.s_coeff hu
  have hn : (reflect 16 r.S).natDegree < i := natDegree_reflect_le.trans_lt
    (max_lt hl (r.prog.degS.trans_lt hl))
  rw [← coeff_reflect,coeff_eq_zero_of_natDegree_lt hn,if_pos (by omega : 13≤ i)] at he
  exact he.symm

theorem root_tests (r : Core F a b) :
    (r.top^10).coeff 9=0 ∧
    (r.top^7).coeff 17=halfLift r.top r.d*(r.top^7).coeff 4 ∧
    (r.top^7).coeff 18=halfLift r.top r.d*(r.top^7).coeff 5 ∧
    r.θ=2*(halfLift r.top r.d*(r.top^7).coeff 6-(r.top^7).coeff 19) := by
  refine ⟨r.ninth,?_,?_,?_⟩
  · simpa only [if_neg (by decide : 17≠19),add_zero,sub_eq_zero]
      using r.tail_root (i:=17) (by decide) (by decide)
  · simpa only [if_neg (by decide : 18≠19),add_zero,sub_eq_zero]
      using r.tail_root (i:=18) (by decide) (by decide)
  · have he := r.tail_root (i:=19) (by decide) (by decide)
    rw [if_pos rfl,show 19-13=6 by decide] at he
    have hd : 2*(r.θ/2)=r.θ := mul_div_cancel₀ _ two_unit13
    linear_combination 2*he-hd

end Core
end MF01.LastGate
