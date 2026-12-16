import NLA.MF01.FirstOrder

/-! A convenient version of the five linear obstruction rows.
The first three are the three highest quotient coefficients after dividing
the degree < 16 remainder by B. Their vanishing means degree at most 12. -/

open Polynomial
namespace MF01

variable {F : Type*} [Field F] {S B W Z : F[X]}
  {a b c d e a' b' c' d' e' : F}

def Tests (S B W : F[X]) (a b c d e : F) : Prop :=
  ∃ Q L E : F[X], W = S*Q+B*L+E ∧ L.natDegree ≤ 7 ∧ E.natDegree ≤ 7 ∧
    L.coeff 7 = a ∧ L.coeff 6 = b ∧ L.coeff 5 = c ∧
    2*L.coeff 3 - B.coeff 7*L.coeff 4 = d ∧ E.coeff 7 = e

lemma Tests.add (h : Tests S B W a b c d e) (h' : Tests S B Z a' b' c' d' e') :
    Tests S B (W+Z) (a+a') (b+b') (c+c') (d+d') (e+e') := by
  obtain ⟨q,l,r,hq,hl,hr,h7,h6,h5,h3,he⟩ := h
  obtain ⟨q',l',r',hq',hl',hr',h7',h6',h5',h3',he'⟩ := h'
  refine ⟨q+q',l+l',r+r',by rw [hq,hq'];ring,
    natDegree_add_le_of_degree_le hl hl',natDegree_add_le_of_degree_le hr hr',
    by rw [coeff_add,h7,h7'],by rw [coeff_add,h6,h6'],by rw [coeff_add,h5,h5'],?_,
    by rw [coeff_add,he,he']⟩
  rw [coeff_add,coeff_add,← h3,← h3']
  ring

lemma Tests.scale (h : Tests S B W a b c d e) (t : F) :
    Tests S B (C t*W) (t*a) (t*b) (t*c) (t*d) (t*e) := by
  obtain ⟨q,l,r,hq,hl,hr,h7,h6,h5,h3,he⟩ := h
  refine ⟨C t*q,C t*l,C t*r,by rw [hq];ring,
    (natDegree_C_mul_le _ _).trans hl,(natDegree_C_mul_le _ _).trans hr,
    by rw [coeff_C_mul,h7],by rw [coeff_C_mul,h6],by rw [coeff_C_mul,h5],?_,
    by rw [coeff_C_mul,he]⟩
  rw [coeff_C_mul,coeff_C_mul,← h3]
  ring

lemma FirstOrder.vanish (h : FirstOrder S B W) (hB : B.natDegree ≤ 8)
    (ht : B.coeff 8 = 1) : Tests S B W 0 0 0 0 0 := by
  obtain ⟨q,l,r,hq,hr⟩ := h
  let w := r-B*C (r.coeff 8)
  have hw : w.natDegree ≤ 7 := by
    have hb : w.natDegree ≤ 8 := by
      apply (natDegree_sub_le _ _).trans
      apply max_le hr.degE
      apply natDegree_mul_le.trans
      rw [natDegree_C,add_zero]
      exact hB
    have h8 : w.coeff 8 = 0 := by rw [show w = _ from rfl,coeff_sub,coeff_mul_C,ht,one_mul,sub_self]
    by_contra hn
    have hd : w.natDegree = 8 := by omega
    rw [← hd,coeff_natDegree,leadingCoeff_eq_zero] at h8
    rw [h8,natDegree_zero] at hd
    omega
  have hl : (l+C (r.coeff 8)).natDegree ≤ 4 := by rw [natDegree_add_C];exact hr.degL
  refine ⟨q,l+C (r.coeff 8),w,by dsimp [w];rw [hq];ring,hl.trans (by decide),hw,
    coeff_eq_zero_of_natDegree_lt (hl.trans_lt (by decide)),
    coeff_eq_zero_of_natDegree_lt (hl.trans_lt (by decide)),
    coeff_eq_zero_of_natDegree_lt (hl.trans_lt (by decide)),?_,?_⟩
  · rw [coeff_add,coeff_add,coeff_C,coeff_C,if_neg (by decide),if_neg (by decide),
      add_zero,add_zero,hr.skewL,sub_self]
  · dsimp [w]
    rw [coeff_sub,coeff_mul_C,hr.skewE,sub_self]

lemma Tests.zero (h : Tests S B 0 a b c d e) (hs : S.natDegree = 16)
    (hb : B.natDegree = 8) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  obtain ⟨q,l,r,hq,hl,hr,h7,h6,h5,h3,he⟩ := h
  have hS : S ≠ 0 := by intro hz;rw [hz,natDegree_zero] at hs;omega
  have hB : B ≠ 0 := by intro hz;rw [hz,natDegree_zero] at hb;omega
  have hz : q = 0 := by
    by_contra hn
    have hlow : (B*l+r).natDegree ≤ 15 := by
      apply natDegree_add_le_of_degree_le _ (hr.trans (by decide))
      exact natDegree_mul_le.trans (by omega)
    rw [add_assoc] at hq
    have heq := eq_neg_of_add_eq_zero_left hq.symm
    have hh := congrArg natDegree heq
    rw [natDegree_mul hS hn,natDegree_neg] at hh
    omega
  rw [hz,mul_zero,zero_add] at hq
  have hzl : l = 0 := by
    by_contra hn
    have hh := congrArg natDegree (eq_neg_of_add_eq_zero_left hq.symm)
    rw [natDegree_mul hB hn,natDegree_neg] at hh
    omega
  rw [hzl,mul_zero,zero_add] at hq
  subst r
  subst l
  simp only [coeff_zero,mul_zero,sub_zero] at h7 h6 h5 h3 he
  exact ⟨h7.symm,h6.symm,h5.symm,h3.symm,he.symm⟩

theorem Tests.must_vanish (t : Tests S B W a b c d e) (h : FirstOrder S B W)
    (hs : S.natDegree = 16) (hb : B.natDegree = 8) (ht : B.coeff 8 = 1) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  have v := t.add ((h.vanish hb.le ht).scale (-1))
  simp only [map_neg,map_one,neg_one_mul,add_neg_cancel,mul_zero,add_zero] at v
  exact v.zero hs hb

end MF01
