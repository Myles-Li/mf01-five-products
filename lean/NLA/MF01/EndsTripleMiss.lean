import NLA.MF01.EndsTripleAxis

/-! The line misses the two first directions of the lower error. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {F : Type*} [Field F] [CharP F 13]
variable {S A B E L J : F[X]} {u : F}

lemma miss (hb : B=oct F) (hn : J≠0) (hd : J.natDegree≤6)
    (hx : X^3∣J) (hy : (X-1)^2∣J) : ¬axis B J := by
  obtain ⟨Q,hQ⟩ := coprime01.pow.mul_dvd hx hy
  have hnQ : Q≠0 := fun h => hn (by rw [hQ,h,mul_zero])
  have hq : Q.natDegree≤1 := by
    rw [hQ,natDegree_mul (mul_ne_zero (pow_ne_zero 3 X_ne_zero)
      (pow_ne_zero 2 one_ne_X)) hnQ,
      natDegree_mul (pow_ne_zero 3 X_ne_zero) (pow_ne_zero 2 one_ne_X),
      natDegree_X_pow,deg_right] at hd
    omega
  have h7 := (oct_coeff hb).2.1
  have hr : rem8 B J=J := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),map_zero,zero_mul,sub_zero]
  have h2 := coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by decide : 1<2))
  have h3 := coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by decide : 1<3))
  have hf : J=X^3*(X*(X*Q)-X*(Q+Q)+Q) := by rw [hQ];ring
  intro ha
  have h0 (p : F[X]) : (X*p).coeff 0=0 := by simp
  simp only [axis,project,h7,hr] at ha
  simp only [hf,coeff_X_pow_mul _ 3 3,coeff_X_pow_mul _ 3 2,
    coeff_X_pow_mul _ 3 1,coeff_X_pow_mul _ 3 0,coeff_add,coeff_sub,
    coeff_X_mul,h0,
    h2,h3] at ha
  obtain ⟨h6,hs⟩ := ha
  have h0 : Q.coeff 0=0 := by
    apply mul_left_cancel₀ two_unit13
    linear_combination -7*h6-hs
  have h1 : Q.coeff 1=0 := by linear_combination h0-h6
  apply hnQ
  ext i
  rw [coeff_zero]
  by_cases hi : 1 < i
  · exact coeff_eq_zero_of_natDegree_lt (hq.trans_lt hi)
  interval_cases i <;> assumption

lemma restrict (hb : B=oct F) (h : Tail S B A L E) (hn : A≠0)
    (hx : X^6∣A) (hy : (X-1)^4∣A+C u) (hj : J≠0) (hd : J.natDegree≤6)
    (hjx : X^3∣J) (hr : Quarter.Relation B J E (L^2)) :
    ¬axis B (L^2) ∧ (u=0 ∨ (axis B J ∧ ¬(X-1)^2∣J)) := by
  have hq := not_axis hb h hn hx hy
  refine ⟨hq,?_⟩
  by_cases hu : u=0
  · exact .inl hu
  obtain ⟨he6,he5,hes⟩ := read_e hb h hx hy
  have he : axis B E := by
    rw [axis,he6,he5,hes]
    exact ⟨by linear_combination u*(Outer.thirteen (R:=F)),rfl⟩
  have h5 : project B E .fifth≠0 := by
    rw [he5]
    apply mul_ne_zero _ hu
    exact_mod_cast (show ((3:ℕ):F)≠0 from fun h => (by decide : ¬13∣3)
      ((CharP.cast_eq_zero_iff F 13 3).mp h))
  have ha := force_axis hr he h5 hq
  exact .inr ⟨ha,fun h => miss hb hj hd hjx h ha⟩

end MF01.LastGate.ContactLift.Ends.Triple
