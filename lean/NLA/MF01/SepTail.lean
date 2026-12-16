import NLA.MF01.SepPower

open Polynomial MF01.Hermite19
namespace MF01.Terms19.Packed.Sep
open Expr

variable {F : Type*} [Field F] [CharP F 19] (x : Point F) {D : F} {S B L E : F[X]}

lemma s_eval (h : Six (sep x D) S B L E) (i : ℕ) :
    read x ((d.p10.take 17).getD i []) = (reflect 16 S).coeff i := by
  rw [coeff_reflect]
  by_cases hi : i ≤ 16
  · rw [revAt_le hi,(power_rows h).1,show 304+(16-i)=320-i by omega,
      ← p10_eval x D i (by omega)]
    simp [List.getD,show i < 17 by omega]
  · rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt
      (h.degS.trans_lt (by omega))]
    simp [List.getD,show ¬i < 17 by omega,read]

lemma c_eval (h : Six (sep x D) S B L E) (i : ℕ) (hi : i ≤ 8) :
    applyAt x (c i) = B.coeff (8-i) := by
  rw [c,applyAt,p5_eval x D _ (by omega),(power_rows h).2,show 152+(8-i)=160-i by omega]

omit [CharP F 19] in
lemma low_eval (i : ℕ) (hi : i ≤ 6) :
    (sep x D).coeff (13-i) = -(D * applyAt x (a i)) := by
  rw [sep_first]
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [base,a,p0,applyAt,read,mon,unit,List.getD,coeff_sub,coeff_add,
      coeff_C_mul,coeff_X_pow]

lemma g_eval (h : Six (sep x D) S B L E) (i : ℕ) (hi : i ≤ 6) :
    applyAt x (g i) = (S^2-sep x D).coeff (13-i) := by
  have hs : applyAt x (part (d.p10.take 17) (d.p10.take 17) (19+i)) =
      (S^2).coeff (13-i) := by
    rw [part,row_eval _ _ _ _ _ le_rfl]
    simp only [s_eval x h]
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j k => (reflect 16 S).coeff j * (reflect 16 S).coeff k) (19+i),
      ← coeff_mul,← reflect_mul S S h.degS h.degS,coeff_reflect,
      revAt_le (by omega),show 16+16-(19+i)=13-i by omega,sq]
  rw [g,applyAt,hs,applyAt,applyAt,delta_eq x D (root_free h),coeff_sub,
    low_eval x i hi,sub_neg_eq_add]

lemma minus_eval {n : ℕ} (f k : Expr n) :
    applyAt x (minus f k) = applyAt x f - applyAt x k := by
  have hv : read x [(unit,18)] = -1 := by
    have hn : (19:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 19
    norm_num [read,mon,unit]
    exact eq_neg_of_add_eq_zero_left (by rw [← hn];norm_num)
  rw [minus,applyAt,applyAt,applyAt,hv,mul_neg_one,sub_eq_add_neg]

lemma tail_rows (h : Six (sep x D) S B L E) :
    read x CertB.f21 = 0 ∧ read x CertB.f25 = 0 := by
  have h4 := cert_sound x testq4
  have h3 := cert_sound x testq3
  have h2 := cert_sound x testq2
  have h1 := cert_sound x testq1
  have h8 := cert_sound x teste8
  have h7 := cert_sound x teste7
  have h21 := cert_sound x testf21
  have h25 := cert_sound x testf25
  simp only [exq4,exq3,exq2,exq1,exe8,exe7,exf21,exf25,minus_eval,applyAt,
    g_eval x h 1 (by decide),g_eval x h 2 (by decide),g_eval x h 3 (by decide),
    g_eval x h 4 (by decide),g_eval x h 5 (by decide),g_eval x h 6 (by decide),
    c_eval x h 1 (by decide),c_eval x h 2 (by decide),c_eval x h 3 (by decide),
    c_eval x h 4 (by decide),c_eval x h 5 (by decide),Nat.reduceSub] at h4 h3 h2 h1 h8 h7 h21 h25
  have hrows := get_tail_rows h
  unfold tailRows at hrows
  dsimp only at hrows
  rw [h21,h25,h8,h7,h1,h2,h3,h4,← two_mul,hrows.1,hrows.2,sub_self,sub_self]
  exact ⟨rfl,rfl⟩

theorem classified (h : Six (sep x D) S B L E) (hD : D ≠ 0) :
    x.y ≠ 0 ∧ x.b = 0 ∧ x.a = 0 ∧ discr x = 0 := by
  obtain ⟨h9,h17,h18⟩ := front_rows x D (root_free h)
  obtain ⟨h21,h25⟩ := tail_rows x h
  have hd : read x delta ≠ 0 := by rw [delta_eq x D (root_free h)];exact hD
  exact classify_separated x hd h9 h17 h18 h21 h25

end MF01.Terms19.Packed.Sep
