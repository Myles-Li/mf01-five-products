import NLA.MF01.ColPower
import NLA.MF01.ColCross

open Polynomial MF01.Hermite19
namespace MF01.Terms19.ColPack.AtZero
open Duo
open Expr (applyAt)

variable {F : Type*} [Field F] [CharP F 19] (x : Point F) (b : F)
variable {S B L E : F[X]}

lemma square_value (h : Six (poly x b) S B L E) (i : ℕ) :
    value x b (Duo.get (f10.take 17) i) = (reflect 16 S).coeff i := by
  rw [coeff_reflect]
  by_cases hi : i ≤ 16
  · rw [revAt_le hi,(power_rows h).1,show 304+(16-i)=320-i by omega,
      ← coeff10 x b i (by omega)]
    simp [Duo.get,Duo.load,List.getD,show i < 17 by omega]
  · rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt
      (h.degS.trans_lt (by omega))]
    simp [Duo.get,Duo.load,List.getD,show ¬i < 17 by omega,Duo.value,layers,applyAt,read]

lemma bt_value (h : Six (poly x b) S B L E) (i : ℕ) (hi : i ≤ 8) :
    value x b (bt i) = B.coeff (8-i) := by
  rw [bt,coeff5 x b _ (by omega),(power_rows h).2,show 152+(8-i)=160-i by omega]

lemma sq_value (h : Six (poly x b) S B L E) (i : ℕ) (hi : i ≤ 25) (hl : 20 ≤ i) :
    value x b (sq i) = (S^2-poly x b).coeff (32-i) := by
  rw [sq,part,row_eval _ _ _ _ _ _ (by omega) le_rfl]
  simp only [square_value x b h]
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j k => (reflect 16 S).coeff j * (reflect 16 S).coeff k) i,
      ← coeff_mul,← reflect_mul S S h.degS h.degS,coeff_reflect,
      revAt_le (by omega),coeff_sub,low x b (by omega),sub_zero,_root_.sq]

lemma last_two (h : Six (poly x b) S B L E) :
    value x b r21 = 0 ∧ value x b r25 = 0 := by
  have h4 := cert_ok x b testq4
  have h3 := cert_ok x b testq3
  have h2 := cert_ok x b testq2
  have h1 := cert_ok x b testq1
  have h8 := cert_ok x b teste8
  have h7 := cert_ok x b teste7
  have h21 := cert_ok x b testr21
  have h25 := cert_ok x b testr25
  simp (disch := decide) only [value_minus,value_add,value_scale,value_mul,
    sq_value x b h 20 (by decide) (by decide),
    sq_value x b h 21 (by decide) (by decide),
    sq_value x b h 22 (by decide) (by decide),
    sq_value x b h 23 (by decide) (by decide),
    sq_value x b h 24 (by decide) (by decide),
    sq_value x b h 25 (by decide) (by decide),
    bt_value x b h 1 (by decide),
    bt_value x b h 2 (by decide),
    bt_value x b h 3 (by decide),
    bt_value x b h 4 (by decide),
    bt_value x b h 5 (by decide),
    Nat.reduceSub,Nat.cast_ofNat] at h4 h3 h2 h1 h8 h7 h21 h25
  have hrows := get_tail_rows h
  unfold tailRows at hrows
  dsimp only at hrows
  rw [h21,h25,h8,h7,h1,h2,h3,h4,hrows.2,sub_self]
  refine ⟨?_,rfl⟩
  have hn : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  linear_combination -9*hrows.1 + ((S^2-poly x b).coeff 11 -
    B.coeff 7*(S^2-poly x b).coeff 12)*hn

lemma pair_zero {n m : ℕ} {p : Duo n} {q : Duo m} (hn : 13 ≤ n) (hm : 13 ≤ m)
    (hp : value x b p=0) (hq : value x b q=0) :
    applyAt x p.fst * applyAt x q.snd +
      applyAt x q.fst * applyAt x p.snd * read x [(unit,18)] = 0 := by
  rw [Duo.value,if_pos hn] at hp
  rw [Duo.value,if_pos hm] at hq
  have ht : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  have he : read x [(unit,18)] = 18 := by norm_num [read,mon,unit]
  rw [he]
  linear_combination (applyAt x q.snd)*hp - (applyAt x p.snd)*hq +
    (applyAt x q.fst * applyAt x p.snd)*ht

theorem classify (h : Six (poly x b) S B L E) (hx : x.y ≠ 0) :
    Cross.relation x=0 ∧ Cross.second x=0 ∧ x.b=0 := by
  obtain ⟨h9,h17,h18,h19⟩ := first_four x b (root_free h)
  obtain ⟨h21,h25⟩ := last_two x b h
  apply Cross.vanish x hx
  · rw [← first]
    simpa only [Duo.value,if_neg (by decide : ¬13 ≤ 9),mul_zero,add_zero] using h9
  · rw [← cert_sound x cross1]
    exact pair_zero x b (by decide) (by decide) h18 h17
  · rw [← cert_sound x cross2]
    exact pair_zero x b (by decide) (by decide) h19 h17
  · rw [← cert_sound x cross3]
    exact pair_zero x b (by decide) (by decide) h19 h18
  · rw [← cert_sound x cross4]
    exact pair_zero x b (by decide) (by decide) h21 h17
  · rw [← cert_sound x cross5]
    exact pair_zero x b (by decide) (by decide) h21 h18
  · rw [← cert_sound x cross6]
    exact pair_zero x b (by decide) (by decide) h21 h19
  · rw [← cert_sound x cross7]
    exact pair_zero x b (by decide) (by decide) h25 h17
  · rw [← cert_sound x cross8]
    exact pair_zero x b (by decide) (by decide) h25 h18
  · rw [← cert_sound x cross9]
    exact pair_zero x b (by decide) (by decide) h25 h19
  · rw [← cert_sound x cross10]
    exact pair_zero x b (by decide) (by decide) h25 h21

end MF01.Terms19.ColPack.AtZero
