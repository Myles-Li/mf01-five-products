import NLA.MF01.ContactLinearNine

/-! A separated square, unless it is a fourth power, has one of at
most five shapes. The two conjugate pairs have the same parameter. -/
open Polynomial
namespace MF01.LastGate.ContactLift
variable {F : Type*} [Field F] [CharP F 13] {r : Core F 12 14} {D P S : F[X]}

def Rigid (D : F[X]) : Prop :=
  (∃ t, t^2-2*t+7=0 ∧ D=X^2*(X+C t)) ∨
  (∃ t, t^2-2*t+7=0 ∧ D=X*(X-1)*(X-C (t+1))) ∨
  D=(X-1)^2*(X+1) ∨
  (∃ t, D=(X-1)*(X+C t)^2)

lemma six_ne : (6:F)≠0 := by
  exact_mod_cast (show ((6:ℕ):F)≠0 from fun h =>
    (by decide : ¬13∣6) ((CharP.cast_eq_zero_iff _ 13 _).mp h))

lemma Families.rigid (h : Families D) (he : r.D=X^2*(X-1)*D^2) : Rigid D := by
  rcases h with ⟨t,hd⟩|⟨t,hd⟩|⟨t,hd⟩|h
  · have hu := reverse_linear (r:=r) (k:=6) (n:=1) (t:=t) (by decide)
      (by rw [he,hd];ring)
    have hn := reduce_nine (q:=0) (m:=10) (by decide) hu
    rw [left_nine] at hn
    rcases mul_eq_zero.mp hn with hh|hh
    · exact .inl ⟨t,(mul_eq_zero.mp hh).resolve_left six_ne,hd⟩
    have ht := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hh)
    exact .inr (.inr (.inr ⟨0,by rw [hd,ht,map_neg,map_one,map_zero];ring⟩))
  · have hu := reverse_linear (r:=r) (k:=4) (n:=3) (t:=t) (by decide)
      (by rw [he,hd];ring)
    have hn := reduce_nine (q:=2) (m:=4) (by decide) hu
    rw [both_nine] at hn
    rcases mul_eq_zero.mp hn with hh|hh
    · have hq := (mul_eq_zero.mp hh).resolve_left six_ne
      exact .inr (.inl ⟨-t-1,by linear_combination hq,
        by rw [hd,map_add,map_sub,map_neg];ring⟩)
    have ht := eq_zero_of_pow_eq_zero hh
    exact .inr (.inr (.inr ⟨0,by rw [hd,ht,map_zero];ring⟩))
  · have hu := reverse_linear (r:=r) (k:=2) (n:=5) (t:=t) (by decide)
      (by rw [he,hd];ring)
    have hn := reduce_nine (q:=3) (m:=11) (by decide) hu
    rw [right_nine] at hn
    rcases mul_eq_zero.mp hn with hh|hh
    · have h3 : (3:F)≠0 := fun h => six_ne (F:=F) (by linear_combination 2*h)
      have ht := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h3)
      exact .inr (.inr (.inl (by rw [hd,ht,map_one])))
    have ht := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hh)
    exact .inr (.inr (.inr ⟨-1,by rw [hd,ht,map_neg,map_one];ring⟩))
  exact .inr (.inr (.inr h))

def ShortList (P : F[X]) : Prop :=
  (∃ t, t^2-2*t+7=0 ∧ P=X^16*(X-1)^14*(X+C t)^2) ∨
  (∃ t, t^2-2*t+7=0 ∧ P=X^14*(X-1)^16*(X-C (t+1))^2) ∨
  P=X^12*(X-1)^18*(X+1)^2 ∨
  (∃ t, P=(X^3*(X-1)^4*(X+C t))^4)

omit [CharP F 13] in
lemma Rigid.shortlist (h : Rigid D) (he : S=T F*D) (hp : S^2=P) : ShortList P := by
  rcases h with ⟨t,ht,h⟩|⟨t,ht,h⟩|h|⟨t,h⟩
  · exact .inl ⟨t,ht,by rw [← hp,he,T,h];ring⟩
  · exact .inr (.inl ⟨t,ht,by rw [← hp,he,T,h];ring⟩)
  · exact .inr (.inr (.inl (by rw [← hp,he,T,h];ring)))
  exact .inr (.inr (.inr ⟨t,fourth he hp h⟩))

omit [CharP F 13] in
lemma Rigid.high (h : Rigid D) (he : S=T F*D) (hp : S^2=P) (hx : ¬X∣D) :
    P=X^12*(X-1)^18*(X+1)^2 ∨ (∃ t, P=(X^3*(X-1)^4*(X+C t))^4) := by
  rcases h with ⟨t,-,h⟩|⟨t,-,h⟩|h|⟨t,h⟩
  · exact (hx (by rw [h,sq];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).elim
  · exact (hx (by rw [h];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).elim
  · exact .inl (by rw [← hp,he,T,h];ring)
  exact .inr ⟨t,fourth he hp h⟩

end MF01.LastGate.ContactLift
