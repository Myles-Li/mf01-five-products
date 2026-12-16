import NLA.MF01.OrbitInput
import NLA.MF01.OrbitRowMeter

/-! Interpret the checked finite lists over the original coefficient field. -/
open MF01.ParamCheck
namespace MF01.LastGate.Orbit
open Depressed.Extra
variable {F : Type*} [Field F] {x : F}

def Agrees (x : F) (r : ℕ → Record) (a : ℕ → F) := ∀ i : ℕ, Reads x (r i) (a i)

lemma Agrees.conv {r s : ℕ → Record} {a b : ℕ → F}
    (ha : Agrees x r a) (hb : Agrees x s b) : Agrees x (convR r s) (convAt a b) := by
  intro k
  exact sum_checked (k+1) (fun i _ => (ha i).times' (hb (k-i)))

variable [CharP F 13]

lemma agrees_S (hx : val x B=0) :
    Agrees x (liftR Svals) (sAt (poly x) (val x L)) := by
  intro i
  by_cases hi : i≤16
  · have hr : Reads x (sR i) (sAt (poly x) (val x L) i) := by
      rw [sR,sAt,if_pos hi]
      apply sub_read (power_read x 7 (16-i))
      by_cases hl : i≤3
      · rw [if_pos hl,if_pos hl]
        exact (lit x radix L).times' (power_read x 7 (3-i))
      rw [if_neg hl,if_neg hl]
      exact zero_read x
    rw [verified hx hr (valid_at okS (by omega : i<17))]
    exact lit x radix _
  rw [sAt,if_neg hi]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 17≤ i by omega)
  rw [hj,add_comm]
  exact zero_read x

lemma agrees_B (hx : val x B=0) : Agrees x (liftR Bvals) (bAt (poly x)) := by
  intro i
  by_cases hi : i≤8
  · have hr : Reads x (bR i) (bAt (poly x) i) := by
      rw [bAt,if_pos hi]
      exact power_read x 10 (8-i)
    rw [verified hx hr (valid_at okB (by omega : i<9))]
    exact lit x radix _
  rw [bAt,if_neg hi]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 9≤ i by omega)
  rw [hj,add_comm]
  exact zero_read x

lemma agrees_L (hx : val x B=0) :
    Agrees x (liftR Lvals) (lAt (poly x) (val x L)) := by
  have hh := (agrees_S hx).conv (agrees_S hx)
  intro i
  by_cases hi : i≤4
  · have hr : Reads x (ellR i) (lAt (poly x) (val x L) i) := by
      rw [ellR,lAt]
      by_cases hm : 1 ≤ i ∧ i≤4
      · rw [if_pos hm,if_pos hm]
        exact sum_checked (4-i+1) (fun j _ => (hh (12-j)).times' (power_read x 3 (4-i-j)))
      rw [if_neg hm,if_neg hm]
      exact zero_read x
    rw [verified hx hr (valid_at okL (by omega : i<5))]
    exact lit x radix _
  rw [lAt,if_neg (by omega)]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 5≤ i by omega)
  rw [hj,add_comm]
  exact zero_read x

end MF01.LastGate.Orbit
