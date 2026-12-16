import NLA.MF01.LastJet

/-! The remaining data can all be read off from U, d, θ.
Division by X^20 discards the first twenty positions. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

noncomputable def tailH (U : F[X]) (d θ : F) :=
  (((approxS U d θ %ₘ (X^17))^2-((1-C (d^13)*X^13)*U+C θ*X^19))*U^3) /ₘ (X^20)

noncomputable def tailQ (U : F[X]) (d θ : F) :=
  (tailH U d θ %ₘ (X^4))^2 * U^3

noncomputable def tailRow (U : F[X]) (d θ : F) (i : ℕ) : Quad F :=
  ⟨jCoeff U d i,(tailH U d θ).coeff (i+4),(tailQ U d θ).coeff i⟩

noncomputable def slope (U : F[X]) := -((U^3).coeff 1)

namespace Core

lemma slope_eq (r : Core F a b) : slope r.top=r.B.coeff 7 := by
  unfold slope
  rw [← divB,r.divB_next,neg_neg]

lemma s_trunc (r : Core F a b) : approxS r.top r.d r.θ %ₘ (X^17)=reflect 16 r.S := by
  have hd := (pow_dvd_pow _ (by decide : 17≤20)).trans r.rootS
  rw [← modByMonic_eq_of_dvd_sub (monic_X.pow 17) hd]
  apply (modByMonic_eq_self_iff (monic_X.pow 17)).mpr
  exact degree_lt_degree (natDegree_reflect_le.trans_lt (by
    rw [natDegree_X_pow]; exact max_lt (by decide) (r.prog.degS.trans_lt (by decide))))

theorem h_eq (r : Core F a b) : tailH r.top r.d r.θ=r.divG := by
  rw [tailH,r.s_trunc,top,← rev_universal _ _ r.degree,sq,
    ← reflect_mul _ _ r.prog.degS r.prog.degS,← sq,← reflect_sub,
    rev_pad 20 r.prog.degG,mul_comm _ (X^20),mul_assoc,mul_divByMonic_cancel_left _
      (monic_X.pow 20)]
  rfl

lemma l_trunc (r : Core F a b) : r.divG %ₘ (X^4)=reflect 4 r.L := by
  have hd : X^4 ∣ r.divG-reflect 4 r.L := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub,r.div_low hi,coeff_reflect,revAt_le hi.le,sub_self]
  rw [modByMonic_eq_of_dvd_sub (monic_X.pow 4) hd]
  apply (modByMonic_eq_self_iff (monic_X.pow 4)).mpr
  rw [degree_X_pow,degree_lt_iff_coeff_zero]
  intro m hm
  by_cases h : m=4
  · subst m
    rw [coeff_reflect,revAt_le (by decide : 4≤4)]
    exact r.prog.zeroL
  exact coeff_eq_zero_of_natDegree_lt
    (natDegree_reflect_le.trans_lt (max_lt (by omega) (r.prog.degL.trans_lt (by omega))))

theorem q_eq (r : Core F a b) : tailQ r.top r.d r.θ=reflect 8 (r.L^2)*r.divB := by
  rw [tailQ,r.h_eq,r.l_trunc,sq,sq,reflect_mul _ _ r.prog.degL r.prog.degL]
  rfl

lemma row_eq (r : Core F a b) (u v : F) {i : ℕ} (hl : 0< i) (hi : i<6) :
    (tailRow r.top r.d r.θ i).atPair u v=
      (reflect 8 (lastForm r.S r.B r.L r.E u v)*r.divB).coeff i := by
  simp only [tailRow,Quad.atPair,r.h_eq,r.q_eq,r.div_high hi,← r.j_val hl hi,
    lastForm,reflect_add,reflect_sub,reflect_C_mul,add_mul,sub_mul,mul_assoc,coeff_add,
    coeff_sub,coeff_C_mul]
  ring

end Core
end MF01.LastGate
