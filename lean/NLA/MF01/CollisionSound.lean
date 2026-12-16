import NLA.MF01.Collision19

open Polynomial MF01.Hermite19

namespace MF01.Terms19.Inputs

variable {K : Type*} [Field K] [CharP K 19] (x : Point K) (d : Inputs)

lemma powers (hf : d.front = true) :
    Models x d.p5 ((reflect 32 (pol x))^5) 20 ∧
    Models x d.p10 ((reflect 32 (pol x))^10) 20 ∧ d.p10.getD 1 [] = [] := by
  simp only [front,Bool.and_eq_true,beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨h2,h4⟩,h5⟩,h10⟩,h0⟩ := hf
  have m := models_p0 x
  have m2 := prodTest_sound x h2 m m
  have m4 := prodTest_sound x h4 m2 m2
  have m5 := prodTest_sound x h5 m4 m
  have m10 := prodTest_sound x h10 m5 m5
  rw [show (reflect 32 (pol x))^5 = ((reflect 32 (pol x))*(reflect 32 (pol x))) *
    ((reflect 32 (pol x))*(reflect 32 (pol x))) * (reflect 32 (pol x)) by ring,
    show (reflect 32 (pol x))^10 =
    (((reflect 32 (pol x))*(reflect 32 (pol x))) * ((reflect 32 (pol x))*(reflect 32 (pol x))) *
      (reflect 32 (pol x))) *
    (((reflect 32 (pol x))*(reflect 32 (pol x))) * ((reflect 32 (pol x))*(reflect 32 (pol x))) *
      (reflect 32 (pol x))) by ring]
  exact ⟨m5,m10,h0⟩

lemma first_four (hf : d.front = true) (h : rootFree (pol x)) :
    eval x (d.p5.getD 9 []) = 0 ∧ eval x (d.p10.getD 17 []) = 0 ∧
    eval x (d.p10.getD 18 []) = 0 ∧ eval x (d.p10.getD 19 []) = 0 := by
  obtain ⟨h5,h10,h0⟩ := d.powers x hf
  obtain ⟨h9,h17,h18,h19,_⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · rw [h5 9 (by decide),front_coeff (pol_degree x) _ _ (by decide)]
    exact h9
  · rw [h10 17 (by decide),front_coeff (pol_degree x) _ _ (by decide)]
    exact h17
  · rw [h10 18 (by decide),front_coeff (pol_degree x) _ _ (by decide)]
    exact h18
  · have hs : rootCoeff (pol x) 15 = 0 := by
      have he := h10 1 (by decide)
      rw [h0,front_coeff (pol_degree x) _ _ (by decide)] at he
      exact he.symm
    rw [hs,zero_pow (by decide)] at h19
    rw [h10 19 (by decide),front_coeff (pol_degree x) _ _ (by decide)]
    exact h19

lemma eval_s (hf : d.front = true) (n : ℕ) (hn : n ≤ 16) :
    eval x (d.s.getD n []) = rootCoeff (pol x) n := by
  have he := (d.powers x hf).2.1 (16-n) (by omega)
  rw [front_coeff (pol_degree x) _ _ (by omega),
    show 32*10-(16-n)=304+n by omega] at he
  have hs : d.s.getD n [] = d.p10.getD (16-n) [] := by
    have hlen : n < (List.range 17).length := by rw [List.length_range]; omega
    simp [s,List.getD,List.getElem?_eq_getElem hlen]
  rw [hs]
  exact he

lemma eval_b (hf : d.front = true) (n : ℕ) (hn : n ≤ 8) :
    eval x (d.b n) = ((pol x)^5).coeff (152+n) := by
  have he := (d.powers x hf).1 (8-n) (by omega)
  rw [front_coeff (pol_degree x) _ _ (by omega),
    show 32*5-(8-n)=152+n by omega] at he
  exact he

lemma eval_g (hf : d.front = true) (n : ℕ) (hn : n ≤ 12) :
    eval x (d.g n) = errorCoeff (pol x) n := by
  rw [g,prodRow,eval_conv,errorCoeff,pol_low x _ (by omega),sub_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => rootCoeff (pol x) i * rootCoeff (pol x) j) n]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [d.eval_s x hf _ (by omega),d.eval_s x hf _ (by omega)]

lemma last_two (hf : d.front = true) (hq : d.quot = true) (ht : d.tail = true)
    (h : rootFree (pol x)) : eval x d.f21 = 0 ∧ eval x d.f25 = 0 := by
  simp only [quot,tail,Bool.and_eq_true] at hq ht
  obtain ⟨⟨⟨h4,h3⟩,h2⟩,h1⟩ := hq
  obtain ⟨⟨⟨h8,h7⟩,h21⟩,h25⟩ := ht
  have q4' := eval_eqn x h4
  have q3' := eval_eqn x h3
  have q2' := eval_eqn x h2
  have q1' := eval_eqn x h1
  have e8' := eval_eqn x h8
  have e7' := eval_eqn x h7
  have l21 := eval_eqn x h21
  have l25 := eval_eqn x h25
  simp only [eval_append,eval_neg,eval_mul,eval_one,Int.cast_ofNat] at q3' q2' q1' e8' e7' l21 l25
  have hrows := h.2.2.2.2
  unfold tailRows at hrows
  dsimp only at hrows
  rw [← d.eval_g x hf 12 (by decide),← d.eval_g x hf 11 (by decide),
      ← d.eval_g x hf 10 (by decide),← d.eval_g x hf 9 (by decide),
      ← d.eval_g x hf 8 (by decide),← d.eval_g x hf 7 (by decide),
      ← d.eval_b x hf 7 (by decide),← d.eval_b x hf 6 (by decide),
      ← d.eval_b x hf 5 (by decide),← d.eval_b x hf 4 (by decide),
      ← d.eval_b x hf 3 (by decide),q4',q3',q2',q1',e8',e7'] at hrows
  simp only [add_sub_cancel_right] at hrows
  have hE : eval x d.e7 = eval x (d.b 7) * eval x d.e8 := by
    convert hrows.2 using 1 <;> ring
  rw [l21,l25,hrows.1,hE,add_neg_cancel,add_neg_cancel]
  exact ⟨rfl,rfl⟩

lemma witness_sound (hf : d.front = true) (hq : d.quot = true) (ht : d.tail = true)
    (h : rootFree (pol x)) {u : Multipliers} {target : Mon}
    (hw : d.witness u target = true) : mon x target = 0 := by
  obtain ⟨h9,h17,h18,h19⟩ := d.first_four x hf h
  obtain ⟨h21,h25⟩ := d.last_two x hf hq ht h
  have hh := zero_sound x hw
  simp only [eval_append,eval_mul,h9,h17,h18,h19,h21,h25,zero_mul,zero_add] at hh
  simpa [eval,atom] using hh

end MF01.Terms19.Inputs
