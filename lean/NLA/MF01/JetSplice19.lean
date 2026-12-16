import NLA.MF01.JetMapping19

/-! Combining two perturbations at a common origin. One increment is
    annihilated by a chosen scale t, the other belongs to (t).
    Hence there is no mixed term. -/
open Polynomial
namespace MF01.JetRadix

variable {R : Type*} [CommRing R]

def Splice (t a b c : R) : Prop := t*(a-c)=0 ∧ t∣b-c

namespace Splice

variable {t a b c u v w : R}

lemma cross (ha : Splice t a b c) (hu : Splice t u v w) : (a-c)*(v-w)=0 := by
  obtain ⟨r,hr⟩ := hu.2
  rw [hr,mul_left_comm,← mul_assoc,ha.1,zero_mul]

lemma product (ha : Splice t a b c) (hu : Splice t u v w) :
    (a+b-c)*(u+v-w)=a*u+b*v-c*w := by
  linear_combination ha.cross hu+hu.cross ha

lemma square (ha : Splice t a b c) : (a+b-c)^2=a^2+b^2-c^2 := by
  simpa only [sq] using ha.product ha

lemma coeff {A B D : R[X]} (h : Splice (C t) A B D) (i : ℕ) :
    Splice t (A.coeff i) (B.coeff i) (D.coeff i) := by
  obtain ⟨u,hu⟩ := h.2
  refine ⟨?_,u.coeff i,by rw [← coeff_sub,hu,coeff_C_mul]⟩
  rw [← coeff_sub,← coeff_C_mul,h.1,coeff_zero]

end Splice

variable {t : R}
variable {P₁ P₂ P₀ S₁ S₂ S₀ B₁ B₂ B₀ L₁ L₂ L₀ G₁ G₂ G₀ : R[X]}
variable {u₁ u₂ u₀ v₁ v₂ v₀ : R}

theorem Rows.splice (h : Rows 1 P₁ S₁ B₁ L₁ G₁ u₁ v₁)
    (g : Rows 1 P₂ S₂ B₂ L₂ G₂ u₂ v₂)
    (e : Rows 1 P₀ S₀ B₀ L₀ G₀ u₀ v₀)
    (hs : Splice (C t) S₁ S₂ S₀)
    (hb : Splice (C t) B₁ B₂ B₀)
    (hl : Splice (C t) L₁ L₂ L₀) :
    Rows 1 (P₁+P₂-P₀) (S₁+S₂-S₀) (B₁+B₂-B₀) (L₁+L₂-L₀)
      (G₁+G₂-G₀) (u₁+u₂-u₀) (v₁+v₂-v₀) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [coeff_sub,coeff_add,h.s0,g.s0,e.s0,add_sub_cancel_right]
  · rw [coeff_sub,coeff_add,h.b0,g.b0,e.b0,add_sub_cancel_right]
  · exact natDegree_sub_le _ _ |>.trans
      (max_le (natDegree_add_le_of_degree_le h.degS g.degS) e.degS)
  · exact natDegree_sub_le _ _ |>.trans
      (max_le (natDegree_add_le_of_degree_le h.degB g.degB) e.degB)
  · intro i hi
    rw [hs.square,hb.product hl,coeff_sub,coeff_add,h.sq i hi,g.sq i hi,e.sq i hi]
    rw [← coeff_add,← coeff_sub]
    congr 1
    ring
  · intro i hi
    rw [hb.square,coeff_sub,coeff_add,h.fourth i hi,g.fourth i hi,e.fourth i hi]
    rw [← coeff_add,← coeff_sub,sub_mul,add_mul]
  · rw [coeff_sub,coeff_add,coeff_sub,coeff_add,coeff_sub,coeff_add,
      (hb.coeff 1).product (hl.coeff 0)]
    linear_combination h.odd+g.odd-e.odd
  rw [coeff_sub,coeff_add,h.last,g.last,e.last]

end MF01.JetRadix
