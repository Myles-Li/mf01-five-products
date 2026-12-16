import NLA.MF01.SevenChart13

open Polynomial
namespace MF01.Seven.Chart.Scaled
open LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}
variable {U : F[X]} {u t w : F} {r : Core F a b}

lemma reflect_gap (r : Core F a b) (i : ℕ) :
    r.gap.coeff i=((reflect 16 r.S)^2).coeff (20+i)+r.d^13*r.top.coeff (7+i) := by
  have he : (reflect 16 r.S)^2=r.top-C (r.d^13)*r.top*X^13+C r.θ*X^19+r.gap*X^20 := by
    rw [r.flow.sqr];ring
  have hlim : r.top.natDegree≤9 := natDegree_reflect_le.trans (max_le le_rfl r.degree.le)
  rw [he,coeff_add,coeff_add,coeff_sub,coeff_eq_zero_of_natDegree_lt (hlim.trans_lt (by omega)),
    coeff_C_mul_X_pow,if_neg (by omega : 20+i≠19),coeff_mul_X_pow',if_pos (by omega : 13≤20+i),
    coeff_C_mul,show 20+i-13=7+i by omega,show 20+i=i+20 by omega,coeff_mul_X_pow]
  ring

variable (h : Scaled r U w u t)
include h

lemma gap : Link w 20 (G U u) r.gap := by
  intro i
  have hc := (h.low.mul h.low) (20+i)
  rw [← sq,zero_add,zero_add] at hc
  rw [reflect_gap,hc,h.sep,h.inputs (7+i),zero_add,G]
  by_cases hi : i=0
  · subst i
    rw [if_pos rfl];ring
  rw [if_neg hi,coeff_eq_zero_of_natDegree_lt (h.lim.trans_lt (by omega))]
  ring

lemma divH : Link w 20 (H U u) r.divG :=
  h.gap.mul (h.inputs.powers 3)

lemma shortL : Link w 20 (L U u) (reflect 4 r.L) := by
  intro i
  rw [L]
  split
  · rename_i hi
    rw [← h.divH i,r.div_low hi,coeff_reflect,revAt_le hi.le]
  rename_i hi
  rw [zero_mul]
  by_cases he : i=4
  · subst i
    rw [coeff_reflect,revAt_le (by decide : 4≤4)]
    exact r.prog.zeroL
  exact coeff_eq_zero_of_natDegree_lt (natDegree_reflect_le.trans_lt
    (max_lt (by omega) (r.prog.degL.trans_lt (by omega))))

lemma thirdQ : Link w 40 (Q U u) (tailQ r.top r.d r.θ) := by
  rw [tailQ,r.h_eq,r.l_trunc,sq]
  exact (h.shortL.mul h.shortL).mul (h.inputs.powers 3)

lemma firstJ (i : ℕ) : jCoeff r.top r.d i=J U u i*w^(8+i) := by
  rw [jCoeff,J,h.coeff,correction,h.first,mul_pow,h.half]
  by_cases hi : i=5
  · subst i
    rw [if_pos rfl,if_pos rfl]
    ring
  rw [if_neg hi,if_neg hi,add_comm i 8]
  ring

lemma root_pair (i : ℕ) (s v : F) :
    (tailRow r.top r.d r.θ i).atPair s v=
      (row U u i).atPair s (v*w^16)*w^(8+i) := by
  simp only [tailRow,row,Quad.atPair,h.firstJ,r.h_eq,h.divH (i+4),h.thirdQ i]
  rw [show 20+(i+4)=24+i by omega]
  simp only [pow_add]
  ring

omit [CharP F 13] in
lemma slope_eq : slope r.top= -(3*U.coeff 1*w) := by
  rw [slope,pow_succ,sq,next_product,next_product,const_product,r.top_const,h.first]
  ring

lemma pair : ∃ s v, (s≠0 ∨ v≠0) ∧ (row U u 2).atPair s v=0 ∧
    (row U u 3).atPair s v=0 ∧ (last U u).atPair s v=0 := by
  obtain ⟨s,v,hn,h2,h3,h5⟩ := r.tail_tests
  rw [h.root_pair] at h2 h3
  rw [h.root_pair,h.root_pair,h.slope_eq] at h5
  refine ⟨s,v*w^16,hn.imp_right (fun he => mul_ne_zero he (pow_ne_zero _ h.ne)),
    (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ h.ne),
    (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ h.ne),?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 13 h.ne)
  simp only [row,last,Quad.atPair] at h5 ⊢
  linear_combination h5

theorem system : System U u t := by
  obtain ⟨h9,ha,hb,ht⟩ := r.root_tests
  have hz (i : ℕ) (hh : i<19) (hl : 16 < i) : Y U u i=0 := by
    have he := r.tail_root hl (by omega)
    rw [if_neg hh.ne,add_zero] at he
    have eq := h.Y_eq i
    rw [if_pos (by omega : 13 ≤ i),he] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_right (pow_ne_zero _ h.ne)
  rw [h.coeff] at h9
  refine ⟨(mul_eq_zero.mp h9).resolve_right (pow_ne_zero _ h.ne),
    hz 17 (by decide) (by decide),hz 18 (by decide) (by decide),?_,?_,?_,h.pair⟩
  · have he := h.Y_eq 19
    rw [if_pos (by decide : 13≤19),show 19-13=6 by decide] at he
    rw [h.value] at ht
    apply mul_right_cancel₀ (pow_ne_zero 19 h.ne)
    linear_combination ht-2*he
  · have he := r.quotient_tests.1
    rw [← r.slope_eq,h.slope_eq,h.divH 1,h.divH 0] at he
    apply mul_right_cancel₀ (pow_ne_zero 21 h.ne)
    linear_combination he
  have he := r.quotient_tests.2
  rw [h.divH 5] at he
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ h.ne)

end MF01.Seven.Chart.Scaled
