import NLA.MF01.Match30
import NLA.MF01.Square30

open Polynomial

namespace MF01.ScalarRows.Data

variable {a b : ℕ} {P S B L E : ℝ[X]} {w y : ℝ} {r : ℤ}
variable (z : Data) (t u v : ℝ)

lemma interp_degree (hh : z.H.length = 33) (hg : z.G.length = 33)
    (hk : z.K.length = 33) (hn : z.N.length = 33) :
    (z.interp t u v).natDegree ≤ 32 := by
  have deg (x : List ℤ) (hx : x.length = 33) : (ZPoly.poly x).natDegree ≤ 32 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [ZPoly.poly_coeff,List.getD,List.getElem?_eq_none (by omega)]
    simp
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (deg _ hh) ((natDegree_C_mul_le _ _).trans (deg _ hg)))
    ((natDegree_C_mul_le _ _).trans (deg _ hk))) ((natDegree_C_mul_le _ _).trans (deg _ hn))

lemma cut {p : ℝ[X]} {n m : ℕ} (hp : p.natDegree ≤ n+m)
    (hz : ∀ i : ℕ, i < m → p.coeff (n+1+i) = 0) : p.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases he : n+m < k
  · exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt he)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ k by omega)
  exact hz i (by omega)

lemma top_bounds (hs : z.setup a b = true) (h : z.checkTop r = true) :
    ((poly t u v z.A)^2 + z.interp t u v).natDegree ≤ 15 ∧
    ((poly t u v z.D)^2 - C (z.d:ℝ)*poly t u v z.A).natDegree ≤ 7 := by
  simp only [setup,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hs,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hs
  obtain ⟨⟨⟨⟨⟨⟨⟨_,ha⟩,hd⟩,_⟩,hh⟩,hg⟩,hk⟩,hn⟩ := hs
  have dA : (poly t u v z.A).natDegree ≤ 16 := degree_le _ _ _ ha.le
  have dD : (poly t u v z.D).natDegree ≤ 8 := degree_le _ _ _ hd.le
  simp only [checkTop,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  constructor
  · apply cut (m:=17)
    · apply natDegree_add_le_of_degree_le _ (z.interp_degree t u v hh hg hk hn)
      rw [natDegree_pow]
      omega
    · intro i hi
      rw [← val_W]
      exact checked t u v (h.1 i hi)
  · apply cut (m:=9)
    · apply (natDegree_sub_le _ _).trans
      apply max_le _ ((natDegree_C_mul_le _ _).trans dA)
      rw [natDegree_pow]
      omega
    · intro i hi
      rw [← val_J]
      exact checked t u v (h.2 i hi)

lemma vanish {c x y : ℝ} (hc : c ≠ 0) (he : -c*x+y = 0) (hy : y=0) : x = 0 := by
  rw [hy,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hc)

lemma vanish' {c x y : ℝ} (hc : c ≠ 0) (he : y+ -c*x = 0) (hy : y=0) : x = 0 := by
  rw [add_comm] at he
  exact vanish hc he hy

lemma six_zero (hs : z.setup a b = true)
    (h : Rows P S B L E w) (htop : z.checkTop r = true) (hm : z.checkMiddle r = true)
    (hq : z.checkQuot r = true) (ht : z.checkTail r = true)
    (he : derivative (z.interp t u v+C ((z.d:ℝ)^2)*P) = 0) :
    value t u v z.j7 = 0 ∧ value t u v z.w15 = 0 ∧ value t u v z.w14 = 0 ∧
    value t u v z.w13 = 0 ∧ value t u v z.ell = 0 ∧ value t u v z.e = 0 := by
  obtain ⟨hW,hJ⟩ := z.top_bounds t u v hs htop
  simp only [setup,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hs,hA⟩,hD⟩,hY⟩,_⟩,_⟩,_⟩,_⟩ := hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hs,_⟩,_⟩,dy⟩,_⟩,_⟩,_⟩,_⟩ := hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,cj⟩,cw15⟩,cw14⟩,cw13⟩,cl⟩,ce⟩,_⟩ := hs
  simp only [checkQuot,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hq
  have hF : ∀ i : ℕ, i < 4 → ((poly t u v z.A)^2 + z.interp t u v +
      poly t u v z.D * poly t u v z.Y).coeff (9+i) = 0 := by
    intro i hi
    rw [← val_F]
    exact checked t u v (hq.1 i hi)
  obtain ⟨hw,hj,hl,hr⟩ := recover30 h _ _ _ _ (by exact_mod_cast hd : (z.d:ℝ) ≠ 0)
    (by rw [poly_coeff,hA,value_c]) (by rw [poly_coeff,hD,value_c,Int.cast_neg])
    (by rw [poly_coeff,hY]; simp [value,TriPoly.poly]) hW hJ hF (degree_le _ _ _ dy.le) he
  simp only [checkMiddle,Bool.and_eq_true] at hm
  obtain ⟨⟨⟨h7,h15⟩,h14⟩,h13⟩ := hm
  have h7' := checked t u v h7
  have h15' := checked t u v h15
  have h14' := checked t u v h14
  have h13' := checked t u v h13
  rw [val_cons,value_c,Int.cast_neg,val_J] at h7'
  rw [val_cons,value_c,Int.cast_neg,val_W] at h15' h14' h13'
  refine ⟨vanish (by exact_mod_cast cj) h7' (coeff_eq_zero_of_natDegree_lt (by omega)),
    vanish (by exact_mod_cast cw15) h15' (coeff_eq_zero_of_natDegree_lt (by omega)),
    vanish (by exact_mod_cast cw14) h14' (coeff_eq_zero_of_natDegree_lt (by omega)),
    vanish (by exact_mod_cast cw13) h13' (coeff_eq_zero_of_natDegree_lt (by omega)),?_,?_⟩
  · have hx := checked t u v hq.2
    simp only [val_cons,value_c,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,val_nil,add_zero,
      ← add_assoc] at hx
    simp only [poly_coeff] at hl
    exact vanish' (by exact_mod_cast cl) hx hl
  · simp only [checkTail,Bool.and_eq_true] at ht
    obtain ⟨⟨⟨h8,h7⟩,hf⟩,_⟩ := ht
    have h7' := checked t u v h7
    have h8' := checked t u v h8
    have hf' := checked t u v hf
    rw [val_cons,value_c,Int.cast_neg,Int.cast_one,neg_one_mul,val_F,neg_add_eq_zero] at h7' h8'
    simp only [val_cons,value_c,Int.cast_neg,val_nil,add_zero,← add_assoc] at hf'
    rw [poly_coeff t u v z.D,← h7',← h8'] at hr
    exact vanish' (by exact_mod_cast ce) hf' hr

lemma exclude30_core (z : Data) {a b : ℕ} (hab : a+b = 30) (ha' : 0 < a) (hb' : 0 < b)
    (hs : z.setup a b = true) (htop : z.checkTop r = true) (hm : z.checkMiddle r = true)
    (hq : z.checkQuot r = true) (ht : z.checkTail r = true)
    (close : ∀ t u v, value t u v z.j7 = 0 → value t u v z.w15 = 0 → value t u v z.w14 = 0 →
      value t u v z.w13 = 0 → value t u v z.ell = 0 → value t u v z.e = 0 →
      value t u v z.delta = 0) :
    ¬ Candidate a b := by
  rintro ⟨P,S,B,L,E,w,y,hrows,hy,ha,hb⟩
  obtain ⟨t,u,v,hd⟩ := derivative30 hrows ha hb hab ha' hb'
  have he := z.init_derivative hs hd
  obtain ⟨hj,h15,h14,h13,hl,hr⟩ := z.six_zero t u v hs hrows htop hm hq ht he
  have hdel := close t u v hj h15 h14 h13 hl hr
  simp only [checkTail,Bool.and_eq_true] at ht
  have hdiff := checked t u v ht.2
  simp only [val_cons,val_nil,value_c,Int.cast_one,one_mul,hdel,mul_zero,add_zero,
    value_lin,ZPoly.poly_delta] at hdiff
  have hleft : P.eval (-1) + y = 0 := by
    simpa using eval_eq_zero_of_dvd_of_eval_eq_zero ha
      (show (((X+1:ℝ[X])^a).eval (-1)) = 0 by simp [zero_pow ha'.ne'])
  have hright : P.eval 1 - y = 0 := by
    simpa using eval_eq_zero_of_dvd_of_eval_eq_zero hb
      (show (((X-1:ℝ[X])^b).eval 1) = 0 by simp [zero_pow hb'.ne'])
  have hc := eq_C_of_derivative_eq_zero he
  have hv : (z.interp t u v+C ((z.d:ℝ)^2)*P).eval 1 =
      (z.interp t u v+C ((z.d:ℝ)^2)*P).eval (-1) := by
    rw [hc,eval_C,eval_C]
  simp only [interp,eval_add,eval_mul,eval_C] at hv
  rw [eq_neg_of_add_eq_zero_left hleft,sub_eq_zero.mp hright] at hv
  have hn : z.d ≠ 0 := by
    simp only [setup,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨⟨⟨⟨hs,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hs
    obtain ⟨⟨⟨⟨⟨⟨⟨hs,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hs
    obtain ⟨⟨⟨⟨⟨⟨⟨hd,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hs
    exact hd
  have hne : (z.d:ℝ)^2 * y ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hn)) hy
  apply hne
  linarith

lemma exclude30 (z : Data) {a b : ℕ} (hab : a+b = 30) (ha' : 0 < a) (hb' : 0 < b)
    (hs : z.setup a b = true) (htop : z.checkTop r = true) (hm : z.checkMiddle r = true)
    (hq : z.checkQuot r = true) (ht : z.checkTail r = true)
    {p q h j l e : T} {k s : ℤ} (hel : z.checkElim s p q h j l e k = true) :
    ¬ Candidate a b := by
  apply z.exclude30_core hab ha' hb' hs htop hm hq ht
  intro t u v hj h15 h14 h13 hl hr
  simp only [checkElim,Bool.and_eq_true,bne_iff_ne] at hel
  have heq := checked t u v hel.2
  simp only [val_cons,val_nil,hj,h15,h14,h13,hl,hr,zero_mul,zero_add,add_zero,
    value_c,Int.cast_neg] at heq
  have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast hel.1
  exact (mul_eq_zero.mp heq).resolve_right (neg_ne_zero.mpr hkn)

lemma exclude30_square (z : Data) {a b : ℕ} (hab : a+b = 30) (ha' : 0 < a) (hb' : 0 < b)
    (hs : z.setup a b = true) (htop : z.checkTop r = true) (hm : z.checkMiddle r = true)
    (hq : z.checkQuot r = true) (ht : z.checkTail r = true)
    {p q h j l e : T} {k s : ℤ} (hel : z.checkSquare s p q h j l e k = true) :
    ¬ Candidate a b := by
  apply z.exclude30_core hab ha' hb' hs htop hm hq ht
  intro t u v hj h15 h14 h13 hl hr
  simp only [checkSquare,Bool.and_eq_true,bne_iff_ne] at hel
  have heq := checked t u v hel.2
  simp only [val_cons,val_nil,hj,h15,h14,h13,hl,hr,zero_mul,zero_add,add_zero] at heq
  have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast hel.1
  have hm : value t u v (TriPoly.mul (c (-k)) z.delta) = -(k:ℝ) * value t u v z.delta := by
    rw [value,TriPoly.poly_mul,eval_mul,← value,← value,value_c,Int.cast_neg]
  rw [hm] at heq
  rcases mul_eq_zero.mp heq with h|h
  · exact h
  · exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hkn)

end MF01.ScalarRows.Data
