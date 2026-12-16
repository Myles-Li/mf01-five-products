import NLA.MF01.SevenSpecialCubic

namespace MF01.Seven.Special
open LastGate
variable {F : Type*} [Field F] [CharP F 13] {x y z d t : F}

def Contact (x y z d t : F) : Prop :=
  d≠0 → t+d^19+d^18+9*d^17+d^16+x*d^14+y*d^13+z*d^12=0

lemma nine_fixed : (9:F)^13=9 := by
  linear_combination 195528140640*(zero13 (F:=F))

lemma reject_nine (hd : d^13=9) (he : Contact (4:F) 8 5 d 10) : False := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hd' : d=9 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n:=13)
    rw [sub_pow_char (p:=13),hd,nine_fixed,sub_self]
  subst d
  have hn : (9:F)≠0 := by
    exact_mod_cast (show ((9:ℕ):F)≠0 from fun h =>
      (by decide : ¬13∣9) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  apply two_unit13 (F:=F)
  linear_combination he hn-127154404823074697*(zero13 (F:=F))

theorem Solution.contact (h : Solution x y z (d^13) t) (he : Contact x y z d t) :
    d≠0 ∧ t=0 ∧ d^13=2*z ∧ z^2+8*z+10=0 ∧ x=2*z+8 ∧ y=12-z := by
  have hn : d≠0 := by
    intro hd
    exact h.sep_ne (by rw [hd,zero_pow (by decide : 13≠0)])
  rcases h.alternatives with ⟨hz,hy,hx,hd,ht⟩|⟨hq,hd,ht,hx,hy⟩
  · rw [hx,hy,hz,ht] at he
    exact (reject_nine hd he).elim
  exact ⟨hn,ht,hd,hq,hx,hy⟩

end MF01.Seven.Special
