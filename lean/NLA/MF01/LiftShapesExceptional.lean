import NLA.MF01.LiftShapes

/-! A nonzero 25th coefficient gives a genuine degree-seven input.
    The original FullRows witnesses may be reused unchanged. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] {v γ : F} {M S B L E : F[X]}
namespace LiftShapes

structure Collision (r : Core F 13 13) (v γ : F) (M : F[X]) : Prop where
  zero : r.d=0
  theta : r.θ=γ
  polynomial : r.D=X^2*(X*M+C v)
  output : universal r.d r.θ r.D=Balanced.exceptional v γ M
  top : r.top=reflect 6 M+C v*X^7
  degree : r.top.natDegree=7
  lead : r.top.coeff 7=v
  first : r.top.coeff 1=M.coeff 5
  low : ∀ i : ℕ, i≤6 → r.top.coeff i=M.coeff (6-i)

theorem collision_rows (hv : v≠0) (hm : M.Monic) (hd : M.natDegree=6)
    (h : FullRows (Balanced.exceptional v γ M) S B L E) :
    ∃ r : Core F 13 13, Collision r v γ M ∧ r.S=S ∧ r.B=B ∧ r.L=L ∧ r.E=E := by
  let D := X^2*(X*M+C v)
  have hx : (X*M).natDegree=7 := by rw [monic_X.natDegree_mul hm,natDegree_X,hd]
  have hc : (C v).natDegree<(X*M).natDegree := by rw [natDegree_C,hx];decide
  have hp := (monic_X.mul hm).add_of_left (degree_lt_degree hc)
  have hd7 := (natDegree_add_eq_left_of_natDegree_lt hc).trans hx
  have hmD : D.Monic := (monic_X.pow 2).mul hp
  have hdD : D.natDegree=9 := by
    rw [show D=_ from rfl,(monic_X.pow 2).natDegree_mul hp,natDegree_X_pow,hd7]
  have hout : universal 0 γ D=Balanced.exceptional v γ M := by
    rw [universal,map_zero,sub_zero,show D=_ from rfl,Balanced.exceptional]
    ring
  have he : reflect 9 D=reflect 6 M+C v*X^7 := by
    rw [show D=_ from rfl,reflect_mul _ _ (natDegree_X_pow 2).le hd7.le,
      rev_power,one_mul,reflect_add,reflect_C,reflect_mul _ _ natDegree_X_le hd.le,
      show reflect 1 (X:F[X])=1 by simp,one_mul]
  have hm6 : (reflect 6 M).natDegree≤6 := natDegree_reflect_le.trans (max_le le_rfl hd.le)
  have hle : (reflect 9 D).coeff 7=v := by
    rw [he,coeff_add,coeff_eq_zero_of_natDegree_lt (hm6.trans_lt (by decide : 6<7)),
      coeff_C_mul_X_pow,if_pos rfl,zero_add]
  have ha : (reflect 9 D).natDegree=7 :=
    natDegree_eq_of_le_of_coeff_ne_zero (by
      rw [he]
      exact natDegree_add_le_of_degree_le (hm6.trans (by decide)) (natDegree_C_mul_X_pow_le _ _))
      (by rw [hle];exact hv)
  have hn : D≠X^9 := by
    intro hz
    rw [hz,rev_power,natDegree_one] at ha
    contradiction
  have hl (i : ℕ) (hi : i≤6) : (reflect 9 D).coeff i=M.coeff (6-i) := by
    rw [he,coeff_add,coeff_reflect,revAt_le hi,coeff_C_mul_X_pow,if_neg (by omega),add_zero]
  have hr : FullRows (universal 0 γ D) S B L E := by rw [hout];exact h
  let r : Core F 13 13 := ⟨0,γ,D,S,B,L,E,hmD,hdD,hr,.inr
    ⟨rfl,dvd_mul_right _ _,fun e => (by omega),fun e => (e rfl).elim,.inl hn⟩⟩
  exact ⟨r,⟨rfl,rfl,rfl,hout,he,ha,hle,hl 1 (by decide),hl⟩,rfl,rfl,rfl,rfl⟩

end LiftShapes

theorem Balanced.ExceptionalRows.to_core (h : Balanced.ExceptionalRows v γ M) :
    ∃ r : Core F 13 13, LiftShapes.Collision r v γ M := by
  obtain ⟨S,B,L,E,hr⟩ := h.rows
  obtain ⟨r,hh,-⟩ := LiftShapes.collision_rows h.nonzero h.monic h.degree hr
  exact ⟨r,hh⟩

end MF01.LastGate
