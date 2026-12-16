import NLA.MF01.CrossLiftNinth

/-! The repeated-root parameterization is valid over the residue field
    itself, even at the triple root. No algebraic extension is used. -/
open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] [CharP F 13] {a b c : F}

lemma nz3 : (3:F)≠0 := by
  exact_mod_cast (show ((3:ℕ):F)≠0 from fun h =>
    (by decide : ¬13∣3) ((CharP.cast_eq_zero_iff F 13 _).mp h))

lemma disc_vanish (hd : disc a b c=0) :
    4*(a^2-3*b)^2*b-4*(a^2-3*b)*a*(a*b-9*c)+3*(a*b-9*c)^2=0 := by
  unfold disc at hd
  linear_combination 36*hd-9*(a^2*b^2+2*a*b*c+c^2)*(zero13 (F:=F))

lemma repeated (hd : disc a b c=0) :
    ∃ u v : F, a=2*u+v ∧ b=u^2+2*u*v ∧ c=u^2*v := by
  let δ := a^2-3*b
  let t := a*b-9*c
  have he : 4*δ^2*b-4*δ*a*t+3*t^2=0 := disc_vanish hd
  have hx : ∃ u : F, 2*δ*u=t ∧ b=2*a*u-3*u^2 := by
    by_cases hz : δ=0
    · simp only [hz,zero_pow (by decide : 2≠0),mul_zero,zero_mul,sub_zero,zero_add] at he
      have ht := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left nz3)
      refine ⟨a/3,by rw [hz,ht,mul_zero,zero_mul],?_⟩
      have hu : a/3*3=a := div_mul_cancel₀ _ nz3
      apply mul_left_cancel₀ (nz3 (F:=F))
      unfold δ at hz
      linear_combination -hz+(3*(a/3)-a)*hu
    let u := t/(2*δ)
    have hu : 2*δ*u=t := mul_div_cancel₀ _ (mul_ne_zero two_unit13 hz)
    refine ⟨u,hu,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (two_unit13 (F:=F)) hz))
    linear_combination he+(-4*δ*a+3*(2*δ*u+t))*hu
  obtain ⟨u,hu,hb⟩ := hx
  refine ⟨u,a-2*u,by ring,by linear_combination hb,?_⟩
  unfold δ t at hu
  apply mul_left_cancel₀ (pow_ne_zero 2 (nz3 (F:=F)))
  linear_combination hu+(a+6*u)*hb

omit [CharP F 13] in
lemma cubic_eq {D : F[X]} (hm : D.Monic) (hd : D.natDegree=3) :
    D=X^3+C (D.coeff 2)*X^2+C (D.coeff 1)*X+C (D.coeff 0) := by
  have ht := hm.coeff_natDegree
  rw [hd] at ht
  ext i
  rw [coeff_add,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
  by_cases hi : i≤3
  · interval_cases i <;> norm_num [ht]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < i),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  ring

lemma repeated_shape {D : F[X]} (hm : D.Monic) (hd : D.natDegree=3)
    (hh : disc (D.coeff 2) (D.coeff 1) (D.coeff 0)=0) :
    ∃ u v : F, D=(X+C u)^2*(X+C v) ∧ D.coeff 0=u^2*v := by
  obtain ⟨u,v,ha,hb,hc⟩ := repeated hh
  refine ⟨u,v,?_,hc⟩
  rw [cubic_eq hm hd,ha,hb,hc]
  simp only [map_add,map_mul,map_pow,map_ofNat]
  ring

end MF01.LastGate.CrossLift
