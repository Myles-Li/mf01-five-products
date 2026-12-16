import NLA.MF01.LastTriple
import NLA.MF01.DepressedZero

/-! Distinct endpoint values in degree at most six. After scaling by
the nonzero ratio g/θ only b,c,d remain in the normalized sextic. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]

namespace Relations
omit [CharP F 13] in
theorem weight_one {b c d e f w : F} (h : Relations b c d e f 1 w) (hw : w≠0) :
    Relations (b/w^2) (c/w^3) (d/w^4) (e/w^5) (f/w^6) 1 1 := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨?_,?_,?_⟩
  · unfold balance at h1 ⊢
    field_simp
    linear_combination h1
  · unfold moment at h2 ⊢
    field_simp
    linear_combination h2
  unfold ninthC at h3 ⊢
  field_simp
  linear_combination h3

def quadD (b c d : F) :=
  (-5*b^3*c+5*b*c*d+3*c^3)*delta b 1-
    (4*b^2+d)*numE b c d 1-c*numF b c d 1

lemma regular_ninth {b c d e f : F} (h : Relations b c d e f 1 1) :
    quadD b c d=0 := by
  obtain ⟨he,hf⟩ := h.solve
  have hn := h.nine
  unfold ninthC at hn
  unfold quadD
  linear_combination delta b 1*hn+(4*b^2+d)*he+c*hf
end Relations

open Relations

noncomputable def input3 (b c d : F) :=
  1+C b*X^2+C c*X^3+C d*X^4+C (numE b c d 1/delta b 1)*X^5+
    C (numF b c d 1/delta b 1)*X^6

lemma regular_input {U : F[X]} (h : Centered U) {w : F} (hw : w≠0)
    (r : Relations (U.coeff 2) (U.coeff 3) (U.coeff 4) (U.coeff 5) (U.coeff 6) 1 w)
    (hn : delta (U.coeff 2) w≠0) :
    let b := U.coeff 2/w^2
    let c := U.coeff 3/w^3
    let d := U.coeff 4/w^4
    delta b 1≠0 ∧ quadD b c d=0 ∧ Coupled (input3 b c d) U w 1 := by
  dsimp only
  have hz : delta (U.coeff 2/w^2) 1≠0 := by
    intro hh
    apply hn
    unfold delta at hh ⊢
    field_simp at hh
    linear_combination hh
  have rr := r.weight_one hw
  obtain ⟨he,hf⟩ := rr.solve
  have he' := ((eq_div_iff hz).mpr ((mul_comm _ _).trans he)).symm
  have hf' := ((eq_div_iff hz).mpr ((mul_comm _ _).trans hf)).symm
  refine ⟨hz,rr.regular_ninth,?_⟩
  rw [input3,he',hf']
  intro i
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_one,one_mul]
  by_cases hi : i≤6
  · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [h.start,h.second,hw,div_mul_cancel₀]
  rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by omega : 6< i))]
  simp only [if_neg (show i≠0 by omega),if_neg (show i≠2 by omega),
    if_neg (show i≠3 by omega),if_neg (show i≠4 by omega),if_neg (show i≠5 by omega),
    if_neg (show i≠6 by omega),add_zero,zero_mul]

theorem Depressed.Data.compress {U W A G : F[X]} {θ l : F} (h : Depressed.Data U W A G θ l)
    (ht : θ≠0) :
    let w := G.coeff 0/θ
    let b := U.coeff 2/w^2
    let c := U.coeff 3/w^3
    let d := U.coeff 4/w^4
    w≠0 ∧ delta b 1≠0 ∧ quadD b c d=0 ∧ Coupled (input3 b c d) U w 1 := by
  have hg : G.coeff 0≠0 := h.no_zero_gap ht
  have hw := div_ne_zero hg ht
  exact ⟨hw,regular_input ⟨h.u,h.next,h.deg⟩ hw (h.relations.normal ht) (h.nonsingular ht hg)⟩

end MF01.LastGate
