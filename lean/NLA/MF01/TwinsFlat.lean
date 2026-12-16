import NLA.MF01.TwinsRecurrence

/-! The coefficient at index thirteen imposes an extra constraint
in characteristic thirteen, with no polynomial-system elimination. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13] {a b c d : F} {P U : F[X]} {j : F}

structure Flat (a b c d : F) : Prop where
  ninth : (four a b c d^7).coeff 9=0
  tenth : (four a b c d^7).coeff 10=0
  eleventh : (four a b c d^7).coeff 11=0

lemma Read.flat (h : Read P U (four a b c d) 0 j)
    (he : (four a b c d^7).coeff 11+4*a*0=0) : Flat a b c d := by
  refine ⟨h.ninth,?_,by simpa using he⟩
  exact (mul_eq_zero.mp h.high.symm).resolve_left (neg_ne_zero.mpr two_unit13)

namespace Flat
variable (h : Flat a b c d)
include h

lemma trace : a*(four a b c d^7).coeff 12=0 := by
  have he := recurrence a b c d 9
  norm_num only [Nat.cast_ofNat,Nat.reduceAdd,h.ninth,h.tenth,h.eleventh] at he
  have hn : (5:F)≠0 := by
    exact_mod_cast (show ((5:ℕ):F)≠0 from fun hz => (by decide : ¬13∣5)
      ((CharP.cast_eq_zero_iff _ 13 5).mp hz))
  apply mul_left_cancel₀ hn
  linear_combination he-(four a b c d^7).coeff 13*(Outer.thirteen (R:=F))

lemma twelfth : (four a b c d^7).coeff 12=6*d*(four a b c d^7).coeff 8 := by
  have he := recurrence a b c d 8
  norm_num only [Nat.cast_ofNat,Nat.reduceAdd,h.ninth,h.tenth,h.eleventh] at he
  linear_combination -he+((four a b c d^7).coeff 12-2*d*(four a b c d^7).coeff 8)*
    (Outer.thirteen (R:=F))

lemma live (ht : (four a b c d^7).coeff 12≠0) : a=0 ∧ d≠0 := by
  refine ⟨(mul_eq_zero.mp h.trace).resolve_right ht,?_⟩
  intro he;apply ht;rw [h.twelfth,he,mul_zero,zero_mul]

lemma middle (hd : d≠0) (ht : (four a b c d^7).coeff 12=0)
    (i : ℕ) (hi : 3≤ i) (hj : i≤12) : (four a b c d^7).coeff i=0 := by
  induction hn : 12-i using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases he : 9≤ i
    · interval_cases i
      · exact h.ninth
      · exact h.tenth
      · exact h.eleventh
      · exact ht
    have hv (m : ℕ) (hm : 1≤m) (hk : m≤4) :
        (four a b c d^7).coeff (i+m)=0 :=
      ih (12-(i+m)) (by omega) (i+m) (by omega) (by omega) rfl
    have heq := recurrence a b c d i
    dsimp only at heq
    rw [hv 4 (by decide) (by decide),hv 3 (by decide) (by decide),
      hv 2 (by decide) (by decide),hv 1 (by decide) (by decide)] at heq
    simp only [mul_zero,add_zero,zero_add] at heq
    have hz : (i:F)-28≠0 := by
      intro hx
      have hy : ((28-i:ℕ):F)=0 := by
        rw [Nat.cast_sub (by omega),Nat.cast_ofNat];linear_combination -hx
      have h13 := (CharP.cast_eq_zero_iff F 13 _).mp hy
      omega
    exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero hz hd)

end Flat
end MF01.LastGate.ContactLift.Ends.Twins
