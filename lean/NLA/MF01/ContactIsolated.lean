import NLA.MF01.ContactIsolatedData
import NLA.MF01.ContactSingleEval
import NLA.MF01.ContactRigid

/-! The isolated nonspecial square of degree seven is incompatible
with the leading direction. The determinant is the unit 2. -/
open Polynomial
namespace MF01.LastGate.ContactLift
open CrossLift Digits13.Form Single
variable {F : Type*} [Field F] [CharP F 13]
variable {S B D P L E A : F[X]} {u : F}

lemma isolated_three (h : Active S B D A u) (he : S=T F*D)
    (hd : D=(X-1)^2*(X+1)) : Three (HR F) (X^6*(X-1)^5) A := by
  have hx : ¬ X∣D := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,hd]
    simp
  have hn : eval (1:F) (X+1)≠0 := by
    simpa only [eval_add,eval_X,eval_one,one_add_one_eq_two] using two_unit13 (F:=F)
  obtain ⟨c,hc⟩ := h.toJet.at_one (i:=2) (by decide) (by decide) he hd hn
  change (X-1)^5∣A+C u-C c*(X-1)^5*(X^6*(X+1))^2 at hc
  have hh : (X-1)^5∣A+C u := (dvd_sub_left (dvd_mul_of_dvd_left
    (dvd_mul_left _ _) _)).mp hc
  obtain ⟨Q,hq⟩ := hh
  have hh' : (X-1)^6∣A+C u-C (Q.eval 1)*(X^6*(X-1)^5) := by
    have h1 : X-1 ∣ Q-C (Q.eval 1)*X^6 := by
      rw [← map_one C,dvd_iff_isRoot,IsRoot]
      simp
    rw [hq,show (X-1)^5*Q-C (Q.eval 1)*(X^6*(X-1)^5)=
      (X-1)^5*(Q-C (Q.eval 1)*X^6) by ring,pow_succ (X-1:F[X]) 5]
    exact mul_dvd_mul_left _ h1
  have h0 : A≠0 := by simpa using h.variable_gap 0
  apply combine (c:=Q.eval 1) (u:=u) _ h.degree (by compute_degree;decide) h0
  · apply coprime01.pow.mul_dvd
    · exact dvd_sub (dvd_add (h.left_full hx) (dvd_mul_of_dvd_right hermite_parts.1 _))
        (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    rw [show A+C u*J F=A+C u+C u*(J F-1) by ring,add_sub_right_comm]
    exact dvd_add hh' (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by decide : 6≤7)).trans hermite_parts.2) _)
  rw [HR,(monic_X.pow 6).natDegree_mul ((show (X-1:F[X]).Monic by
    simpa using monic_X_sub_C (1:F)).pow 6),natDegree_X_pow,deg_right]

local notation "ι" => (algebraMap F[X] (FractionRing F[X]))
local instance : CharP (FractionRing F[X]) 13 :=
  CharP.of_ringHom_of_ne_zero ((ι).comp C) 13 (by decide)

open Single.Isolated in
lemma no_isolated (h : Active S B D A u) (hp : Six P S B L E)
    (he : S=T F*D) (hd : D=(X-1)^2*(X+1)) : False := by
  have hs : Assign 0 0 (Data.tf*(X₃-1)^2*(X₃+1)) S := by
    rw [he,hd,← mul_assoc]
    simp only [Assign,Data.tf,T,map_mul,map_pow,map_sub,map_add,map_one,ev_mul,
      ev_pow,ev_sub,ev_add,ev_one,ev_X₃]
  have hh : Assign 0 0 rightH (HR F) := by
    simp only [Assign,rightH,HR,ev_mul,ev_pow,ev_X₃,ev_sub,ev_one,map_mul,map_pow,map_sub,map_one]
  have hz : stk m.d=0 := rfl
  have hv := correct.rem.eq (ι (C 0)) (ι (C 0)) (ι X)
  rw [hz,ev_add,ev_mul _ _ _ rightH,ev_zero,mul_zero,zero_add,eval_stk,
    ev_mul,ev_pow,ev_X₃,ev_pow,ev_sub,ev_X₃,ev_one,← map_one ι,← map_sub,
    ← map_pow,← map_pow,← map_mul] at hv
  have hv' : (X^6*(X-1)^5:F[X])=poly 0 0 m.n :=
    IsFractionRing.injective F[X] (FractionRing F[X]) hv
  have ha := isolated_three h he hd
  rw [hv'] at ha
  obtain ⟨_,_,ht⟩ := h.equations
  have h2 := (correct.vanish 0 0 hs hh hp ht ha (by simp)).2.1
  rw [ev_num] at h2
  exact two_unit13 h2

def Narrow (D : F[X]) : Prop :=
  (∃ t, t^2-2*t+7=0 ∧ (D=X^2*(X+C t) ∨ D=X*(X-1)*(X-C (t+1)))) ∨
  (∃ t, D=(X-1)*(X+C t)^2)

lemma Rigid.narrow (hr : Rigid D) (h : Active S B D A u) (hp : Six P S B L E)
    (he : S=T F*D) : Narrow D := by
  rcases hr with ⟨t,ht,h1⟩|⟨t,ht,h2⟩|h3|h4
  · exact .inl ⟨t,ht,.inl h1⟩
  · exact .inl ⟨t,ht,.inr h2⟩
  · exact (no_isolated h hp he h3).elim
  exact .inr h4

def Outputs (P : F[X]) : Prop :=
  (∃ t, t^2-2*t+7=0 ∧
    (P=X^16*(X-1)^14*(X+C t)^2 ∨ P=X^14*(X-1)^16*(X-C (t+1))^2)) ∨
  (∃ t, P=(X^3*(X-1)^4*(X+C t))^4)

omit [CharP F 13] in
lemma Narrow.finish (hr : Narrow D) (he : S=T F*D) (hp : S^2=P) :
    Outputs P ∧ (¬X∣D → ∃ t, P=(X^3*(X-1)^4*(X+C t))^4) := by
  rcases hr with ⟨t,ht,h1|h2⟩|⟨t,h4⟩
  · exact ⟨.inl ⟨t,ht,.inl (by rw [← hp,he,T,h1];ring)⟩,fun hx =>
      (hx (by rw [h1,sq];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).elim⟩
  · exact ⟨.inl ⟨t,ht,.inr (by rw [← hp,he,T,h2];ring)⟩,fun hx =>
      (hx (by rw [h2];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).elim⟩
  exact ⟨.inr ⟨t,fourth he hp h4⟩,fun _ => ⟨t,fourth he hp h4⟩⟩

end MF01.LastGate.ContactLift
