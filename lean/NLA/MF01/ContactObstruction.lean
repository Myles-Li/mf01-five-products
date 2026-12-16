import NLA.MF01.ContactActive

/-! Keep the cubic in the original coordinate, including its possible
endpoint factors. For degree seven only the right endpoint can occur. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
variable {F K : Type*} [Field F] [Field K] {V : ValuationSubring K}
variable {r : Core F 12 14} {D : F[X]}

lemma rebuild (hd : r.d=1) (ht : r.θ=0) (hp : universal r.d r.θ r.D=(T F*D)^2) :
    r.D=X^2*(X-1)*D^2 := by
  rw [universal,hd,ht,map_one,map_zero,zero_mul,add_zero] at hp
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 10 (X_ne_zero (R:=F)))
    (pow_ne_zero 13 one_ne_X))
  rw [hp,T]
  ring

lemma right_or_short (he : r.D=X^2*(X-1)*D^2) (hc : X∣D ∨ X-1∣D) :
    (X∣D ∧ r.top.natDegree≤5) ∨
      (¬ X∣D ∧ X-1∣D ∧ r.top.natDegree=7 ∧ (X-1)^3∣r.D) := by
  by_cases hx : X∣D
  · refine .inl ⟨hx,rev_drop r.degree (k:=4) ?_⟩
    obtain ⟨Q,hq⟩ := hx
    rw [he,hq]
    exact ⟨(X-1)*Q^2,by ring⟩
  have hy := hc.resolve_left hx
  have hu : r.top.natDegree≤7 := rev_drop r.degree (k:=2)
    (by rw [he];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  refine .inr ⟨hx,hy,natDegree_eq_of_le_of_coeff_ne_zero hu ?_,?_⟩
  · rw [Core.top,coeff_reflect,revAt_le (by decide : 7≤9),he,mul_assoc,
      show 9-7=0+2 by rfl,coeff_X_pow_mul,coeff_zero_eq_eval_zero]
    rw [X_dvd_iff,coeff_zero_eq_eval_zero] at hx
    simp [hx]
  obtain ⟨Q,hq⟩ := hy
  rw [he,hq]
  exact ⟨X^2*Q^2,by ring⟩

def Obstruction (r : Core (ResidueField V) 12 14) (c : IntegralUnit V 12 14) : Prop :=
  (∃ W, universal r.d r.θ r.D=W^2) →
    r.θ=0 ∧ c.reduce.S^2=c.reduce.P ∧
    ∃ D, D.Monic ∧ D.natDegree=3 ∧ c.reduce.S=T (ResidueField V)*D ∧
      r.D=X^2*(X-1)*D^2 ∧
      ((X∣D ∧ r.top.natDegree≤5) ∨
        (¬ X∣D ∧ X-1∣D ∧ r.top.natDegree=7 ∧ (X-1)^3∣r.D)) ∧
      ∃ A u, Active c.reduce.S c.reduce.B D A u

theorem obstruction [CharP (ResidueField V) 13] (r : Core (ResidueField V) 12 14)
    (c : IntegralUnit V 12 14) (hd : r.d=1) (ht : r.θ=c.reduce.θ)
    (hp : universal r.d r.θ r.D=c.reduce.P) : Obstruction r c := by
  rintro ⟨W,hw⟩
  obtain ⟨hu,hp',D,hm,h3,hs,hc⟩ := extra c (hp.symm.trans hw)
  have hθ := ht.trans hu
  have he := rebuild hd hθ (hp.trans (by rw [← hp',hs]))
  exact ⟨hθ,hp',D,hm,h3,hs,he,right_or_short he hc,active c hs⟩

end MF01.LastGate.ContactLift
