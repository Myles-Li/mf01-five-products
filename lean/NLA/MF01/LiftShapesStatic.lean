import NLA.MF01.LiftShapesCenter

/-! With vanishing leading gap the full translated gap is a multiple
    of the translated sextic. Translate back before classifying squares. -/
open Polynomial
namespace MF01.LastGate.LiftShapes
variable {F : Type*} [Field F] [CharP F 13]
  {z l : F} {M S B L E U W A G : F[X]}

omit [CharP F 13] in
lemma factor_degree (z : F) (M : F[X]) : (factor z M).natDegree≤26 := by
  have h (u : F) : (1+C u*X^13).natDegree≤13 :=
    natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow 13).le)
  exact natDegree_mul_le_of_le (h _) (h _)

lemma flat_gap (h : Depressed.Data U W A G 0 l)
    (ha : A.natDegree≤26) (hg : G.coeff 0=0) :
    ∃ k : F, G=C k*X^6*U := by
  have hu : Centered U := ⟨h.u,h.next,h.deg⟩
  have he := (hu.driving_quad h.flow).1
  simp only [quadFlow,hg,mul_zero,map_zero,zero_mul,add_zero] at he
  obtain ⟨k,hk⟩ := static_factor h.flow (h.deg.trans (by decide)) ha he
  refine ⟨k,mul_left_cancel₀ (pow_ne_zero 20 X_ne_zero) ?_⟩
  have hs := h.flow.sqr
  rw [map_zero,zero_add] at hs
  linear_combination hk-hs

theorem original_gap (hm : M.Monic) (hd : M.natDegree=6)
    (r : FullRows (Balanced.frob z 0 M) S B L E) (hg : (gap z 0 M S).coeff 0=0) :
    ∃ k : F, S^2-Balanced.frob z 0 M=C k*M := by
  obtain ⟨k,hk⟩ := flat_gap (data hm hd r) (factor_degree _ _) hg
  have hM : (taylor (shift M) M).natDegree≤6 := by rw [natDegree_taylor,hd]
  rw [gap,mul_assoc,mul_comm (X^6),rev,← rev_pad 6 hM] at hk
  have he := congrArg (reflect 12) hk
  rw [reflect_reflect,reflect_C_mul,reflect_reflect,output,zero_mul,neg_zero,map_zero,add_zero] at he
  refine ⟨k,taylor_injective (shift M) ?_⟩
  rw [map_sub,taylor_pow,taylor_mul,taylor_C]
  exact he

lemma reverse_square (hm : M.Monic) (hd : M.natDegree=6)
    (r : FullRows (Balanced.frob z 0 M) S B L E) (hg : (gap z 0 M S).coeff 0=0) :
    ∃ k : F, (reflect 16 S)^2=(1+C k*X^26)*reflect 6 M := by
  obtain ⟨k,hk⟩ := original_gap hm hd r hg
  refine ⟨k-z^26,?_⟩
  have he : S^2=(X^26+C (k-z^26))*M := by
    rw [Balanced.frob,map_zero,zero_mul,add_zero] at hk
    rw [map_sub]
    linear_combination hk
  have hu : (X^26+C (k-z^26)).natDegree≤26 := by
    rw [natDegree_add_C,natDegree_X_pow]
  rw [sq,← reflect_mul _ _ r.degS r.degS,← sq,he,reflect_mul _ _ hu hd.le,
    reflect_add,rev_power,reflect_C]

end MF01.LastGate.LiftShapes
