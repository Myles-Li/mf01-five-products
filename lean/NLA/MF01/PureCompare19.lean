import NLA.MF01.PureFront19

/-! Compare two windows at the first index where they may differ. -/

open Polynomial IsLocalRing
namespace MF01.Hermite19.Pure

variable {F : Type*} [Field F] {P Q : F[X]} {n : ℕ}

lemma first_diff (hp : P.coeff 0=1) (hq : Q.coeff 0=1)
    (he : ∀ i, i<n → P.coeff i=Q.coeff i) (k : ℕ) :
    (P^k).coeff n-(Q^k).coeff n=(k:F)*(P.coeff n-Q.coeff n) := by
  let g := ∑ i ∈ Finset.range k, P^i * Q^(k-1-i)
  have hg : g.coeff 0=k := by
    rw [coeff_zero_eq_eval_zero]
    rw [coeff_zero_eq_eval_zero] at hp hq
    simp [g,eval_finsetSum,hp,hq]
  have hh : (0,n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add n)
  rw [← coeff_sub,← geom_sum₂_mul,coeff_mul,Finset.sum_eq_single_of_mem _ hh]
  · change g.coeff 0*(P-Q).coeff n = _
    rw [hg,coeff_sub]
  rintro ⟨i,j⟩ hij hne
  have e : i+j=n := Finset.mem_antidiagonal.mp hij
  have h : ¬(i=0 ∧ j=n) := fun h => hne (Prod.ext h.1 h.2)
  rw [coeff_sub,he j (by omega),sub_self,mul_zero]

lemma lower_same (hp : P.coeff 0=1) (hq : Q.coeff 0=1)
    (he : ∀ i, i<n → P.coeff i=Q.coeff i) (k i : ℕ) (hi : i<n) :
    (P^k).coeff i=(Q^k).coeff i := by
  apply sub_eq_zero.mp
  rw [first_diff hp hq (fun j hj => he j (by omega)),he i hi,sub_self,mul_zero]

lemma cross_diff (hp : P.coeff 0=1) (hq : Q.coeff 0=1) (hn : 4 ≤ n)
    (he : ∀ i, i<n → P.coeff i=Q.coeff i) :
    cross P n-cross Q n=10*(P.coeff n-Q.coeff n) := by
  have hw : inverse P=inverse Q := by
    funext i
    unfold inverse
    split
    · exact lower_same hp hq he _ _ (by omega)
    rfl
  have h0 : inverse Q 0=1 := by
    rw [inverse,if_pos (by decide),coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero Q,
      hq,one_pow]
  rw [cross,cross,hw,← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem 0
    (show 0 ∈ Finset.range (n+1) by simp)]
  · rw [Nat.sub_zero,h0,one_mul,one_mul,first_diff hp hq he,Nat.cast_ofNat]
  intro i _ hi
  rw [lower_same hp hq he 10 (n-i) (by omega),sub_self]

lemma window_zero (x y r q : F) (f : ℕ → F) : (window x y r q f).coeff 0=1 := by
  rw [window_coeff _ _ _ _ _ (by decide)]
  rfl

variable [CharP F 19]

lemma solve_q (x y r q q' : F) (f g : ℕ → F) (D D' : F)
    (h : row (window x y r q f) D 4=0) (h' : row (window x y r q' g) D' 4=0) : q=q' := by
  have he : ∀ i, i<4 → (window x y r q f).coeff i=(window x y r q' g).coeff i := by
    intro i hi
    rw [window_coeff _ _ _ _ _ (by omega),window_coeff _ _ _ _ _ (by omega)]
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  have hd := cross_diff (window_zero _ _ _ _ _) (window_zero _ _ _ _ _) (by decide) he
  simp only [row,extra,if_neg (show ¬(6 ≤ 4 ∧ 4 ≤ (10:ℕ)) by decide),add_zero] at h h'
  rw [h,h',sub_self,window_coeff _ _ _ _ _ (by decide),window_coeff _ _ _ _ _ (by decide)] at hd
  change 0=(10:F)*(q-q') at hd
  have hu : (10:F) ≠ 0 := by exact_mod_cast cast19_ne (F:=F) 10 (by decide)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hu)

lemma solve_a (x y r q A A' v : F)
    (h : row (window x y r q (fun i => A*v^i)) 0 5=0)
    (h' : row (window x y r q (fun i => A'*v^i)) 0 5=0) : A=A' := by
  have he : ∀ i, i<5 → (window x y r q (fun j => A*v^j)).coeff i=
      (window x y r q (fun j => A'*v^j)).coeff i := by
    intro i hi
    rw [window_coeff _ _ _ _ _ (by omega),window_coeff _ _ _ _ _ (by omega),
      entry,entry,if_pos (by omega),if_pos (by omega)]
  have hd := cross_diff (window_zero _ _ _ _ _) (window_zero _ _ _ _ _) (by decide) he
  simp only [row,extra,if_neg (show ¬(6 ≤ 5 ∧ 5 ≤ (10:ℕ)) by decide),add_zero] at h h'
  rw [h,h',sub_self,window_coeff _ _ _ _ _ (by decide),window_coeff _ _ _ _ _ (by decide)] at hd
  norm_num only [entry,initial,List.getD,List.getElem?_cons_zero,Option.getD_some,
    show ¬5 ≤ (4:ℕ) by decide,if_false,show 5-5=(0:ℕ) from rfl,pow_zero,mul_one,Int.cast_ofNat] at hd
  have hu : (10:F) ≠ 0 := by exact_mod_cast cast19_ne (F:=F) 10 (by decide)
  have hv : (12:F) ≠ 0 := by exact_mod_cast cast19_ne (F:=F) 12 (by decide)
  exact mul_left_cancel₀ hv (sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hu))

omit [CharP F 19] in
lemma solve_D (H : F[X]) (h0 : H.coeff 0=1) (D D' : F)
    (h : row H D 6=0) (h' : row H D' 6=0) : D=D' := by
  simp only [row,extra,if_pos (show 6 ≤ 6 ∧ 6 ≤ (10:ℕ) by decide),
    show 6-6=(0:ℕ) from rfl,h0,mul_one] at h h'
  exact add_left_cancel (h.trans h'.symm)

lemma residue_power {V : ValuationSubring K} (u : ResidueField V) {n : ℕ} (hn : n≠0) :
    ∃ v, v^n=u := by
  obtain ⟨w,rfl⟩ := residue_surjective u
  obtain ⟨t,ht⟩ := Cubic19.value_root w hn
  exact ⟨residue V t,by rw [← map_pow,ht]⟩

end MF01.Hermite19.Pure
