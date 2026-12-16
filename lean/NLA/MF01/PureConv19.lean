import NLA.MF01.PureLevel19

/-! Compute the two different convolutions of the leading terms. -/
open Polynomial
namespace MF01.Hermite19.Pure
open Scale

variable {F : Type*} [Field F]

lemma low_conv {f : ℕ → F} {H : F[X]} {n : ℕ} (hn : n<13)
    (h : ∀ i, i≤n → f i=H.coeff i) : conv f n=(H^2).coeff n := by
  rw [conv,sq,coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  have e : i+j=n := Finset.mem_antidiagonal.mp hij
  simp only [twist,if_neg (show ¬(i < 13 ∧ j < 13 ∧ 13 ≤ i+j) by omega),
    h i (by omega),h j (by omega)]

noncomputable def inverse (H : F[X]) (i : ℕ) := if i≤3 then (H^9).coeff i else 0
noncomputable def half (H : F[X]) (i : ℕ) :=
  if i < 13 then (H^10).coeff i else 10 * inverse H (i-13)
noncomputable def cross (H : F[X]) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), inverse H i * (H^10).coeff (n-i)

variable [CharP F 19]

lemma high_conv (H : F[X]) (n : ℕ) (hn : n≤12) :
    conv (half H) (13+n) = cross H n := by
  let f (i : ℕ) := if i < 13 then (0:F) else
    10 * (inverse H (i-13) * (H^10).coeff (13+n-i))
  have h (i j : ℕ) (he : i+j=13+n) :
      twist i j (half H i) (half H j) = f i + f j := by
    by_cases hi : i<13
    · by_cases hj : j<13
      · simp [twist,f,hi,hj,show 13 ≤ i+j by omega]
      simp only [twist,if_neg (show ¬(i < 13 ∧ j < 13 ∧ 13 ≤ i+j) by omega),
        half,f,if_pos hi,if_neg hj,zero_add,show 13+n-j=i by omega]
      ring
    have hj : j<13 := by omega
    simp only [twist,if_neg (show ¬(i < 13 ∧ j < 13 ∧ 13 ≤ i+j) by omega),
      half,f,if_neg hi,if_pos hj,add_zero,show 13+n-i=j by omega]
    ring
  have hs : ∑ i ∈ Finset.range (13+n+1), f i = 10 * cross H n := by
    rw [Nat.add_assoc,Finset.sum_range_add,Finset.sum_eq_zero
      (show ∀ i ∈ Finset.range 13, f i=0 by intro i hi;exact if_pos (Finset.mem_range.mp hi)),
      zero_add,cross,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,if_neg (show ¬13+i<13 by omega),show 13+i-13=i by omega,
      show 13+n-(13+i)=n-i by omega]
  rw [conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => twist i j (half H i) (half H j)) (13+n)]
  calc
    _ = ∑ i ∈ Finset.range (13+n+1), (f i + f (13+n-i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      exact h _ _ (by omega)
    _ = _ := by
      have hu := Finset.sum_range_reflect f (13+n+1)
      rw [Nat.add_sub_cancel] at hu
      rw [Finset.sum_add_distrib,hu,hs]
      have ht : (19:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 19
      linear_combination (cross H n)*ht

lemma inverse_conv {H : F[X]} (h0 : H.coeff 0=1) (n : ℕ) (hn : n≤3) :
    cross H n = if n=0 then 1 else 0 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hc : cross H n=(H^19).coeff n := by
    rw [show (19:ℕ)=9+10 from rfl,pow_add,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (H^9).coeff i*(H^10).coeff j) n,cross]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [inverse,if_pos (by omega)]
  rw [hc,← map_frobenius_expand 19,coeff_map,coeff_expand (by decide : 0 < 19)]
  by_cases hn' : n=0
  · simp [hn',h0]
  rw [if_neg (show ¬19 ∣ n by omega),map_zero,if_neg hn']

lemma half_low {H : F[X]} (h0 : H.coeff 0=1) (hd : H.natDegree < 19)
    {n : ℕ} (hn : n<13) : conv (half H) n=H.coeff n := by
  rw [low_conv (H:=H^10) hn (fun i hi => by rw [half,if_pos (by omega)]),
    ← pow_mul,show 10*2=(20:ℕ) from rfl,power20_coeff H hd,
    show n/19=0 by omega,show n%19=n by omega,h0,one_pow,one_mul]

omit [CharP F 19] in
lemma quarter_low (H : F[X]) {n : ℕ} (hn : n<13) :
    conv (H^5).coeff n=half H n := by
  rw [low_conv (H:=H^5) hn (fun _ _ => rfl),← pow_mul,half,if_pos hn]

end MF01.Hermite19.Pure
