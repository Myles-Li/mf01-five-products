import NLA.MF01.OuterChecks

/-! Relate the three products in the second-order identity to the
original three pairs of quadratic rows. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Outer
open Digits13 Digits13.Form Digits13.Taylor
variable {R : Type*} [CommRing R] [Nontrivial R] [CharP R 13]
variable {t e u f g : R} {B J A L E : R[X]}
local notation "τ" => at3 t g e

def MatchRows (t g e : R) (v : ℕ → Form) (d : R) (P : R[X]) :=
  ∀ i : ℕ, (i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=8) → at3 t g e (v i)=d*P.coeff i

variable (h : System t e u f g B J A L E)
include h

lemma System.matches_q : MatchRows t g e qc (τ det^2) (L^2) := by
  have hn := h.linear.degL
  have hz := h.linear.zeroL
  have h5 := coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 4<5))
  have h6 := coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 4<6))
  have h7 := coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 4<7))
  have h8 := coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 4<8))
  intro i hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;>
    rw [show L^2=L*L from sq _,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => L.coeff j*L.coeff k)] <;>
    simp only [qc,at3_add,at3_mul,at3_pow,at3_num _ _ _ 2,h.coeff_l,Finset.sum_range_succ,
      Finset.sum_range_zero,Nat.reduceSub,hz,h5,h6,h7,h8] <;> ring

lemma System.matches_e : MatchRows t g e ec (τ det) E := fun i _ => h.coeff_e i

lemma System.matches_j : MatchRows t g e (cf lowJ) 1 J := by
  intro i _
  rw [h.read_j,one_mul,read_cf t g e]

omit [Nontrivial R] in
lemma System.read_coords {v : ℕ → Form} {d : R} {P : R[X]}
    (hv : MatchRows t g e v d P) (i : Row) : τ (coords v i)=d*project B P i := by
  have h3 := hv 3 (by decide)
  have h4 := hv 4 (by decide)
  have h5 := hv 5 (by decide)
  have h6 := hv 6 (by decide)
  have h8 := hv 8 (by decide)
  cases i <;> simp only [coords,proj,at3_sub,at3_mul,at3_num _ _ _ 2,
    h3,h4,h5,h6,h8,project,rem8,coeff_sub,coeff_C_mul,h.read_oct,read_cf t g e] <;> ring

omit [Nontrivial R] in
lemma System.read_cross {v w : ℕ → Form} {d b : R} {P Q : R[X]}
    (hv : MatchRows t g e v d P) (hw : MatchRows t g e w b Q) (i j : Row) :
    τ (cross v w i j)=d*b*wedge B P Q i j := by
  simp only [cross,at3_sub,at3_mul,h.read_coords hv,h.read_coords hw,wedge]
  ring

lemma System.pair_zero (i j : Row) {F G : Form}
    (hF : Check (cross (cf lowJ) ec i j) F) (hG : Check (cross ec qc i j) G) :
    τ F*τ G=0 := by
  rw [← hF.eq t g e h.cube_zero,← hG.eq t g e h.cube_zero,
    h.read_cross h.matches_j h.matches_e,h.read_cross h.matches_e h.matches_q]
  linear_combination (τ det)^4*h.product i j

theorem System.impossible : False := by
  apply eliminate t g e h.cube_zero h.visible h.locus_zero
  · rw [← checkLast.eq t g e h.cube_zero,h.final_row]
  · exact h.pair_zero _ _ checkJ0 checkQ0
  · exact h.pair_zero _ _ checkJ1 checkQ1
  exact h.pair_zero _ _ checkJ2 checkQ2

end MF01.LastGate.ContactLift.Outer
