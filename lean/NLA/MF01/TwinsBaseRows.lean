import NLA.MF01.TwinsMeasured

/-! Evaluate the three rows of the square using the adapted
quadratic. Both changes of row are exact over the original ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


variable {B I : R[X]} {h l m b e d : R}

lemma pr_add (B U V : R[X]) (i : Row) :
    project B (U+V) i=project B U i+project B V i := by
  cases i <;> simp only [project,rem8,coeff_add,coeff_sub,coeff_C_mul] <;> ring

lemma pr_low {U : R[X]} (hd : U.natDegree≤2) (B : R[X]) (i : Row) : project B U i=0 := by
  have hh (n : ℕ) (hn : 2<n) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)
  cases i <;> simp [project,rem8,hh 8 (by decide),hh 6 (by decide),hh 5 (by decide),
    hh 4 (by decide),hh 3 (by decide)]

lemma pr_square (hb : B.coeff 7=4*l) (m : R) (i : Row) :
    project B (quadBase l m^2) i=0 := by
  have hd : (quadBase l m^2).natDegree≤4 := by unfold quadBase;compute_degree
  have hh (n : ℕ) (hn : 4<n) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)
  cases i <;> simp [project,rem8,hh 8 (by decide),hh 6 (by decide),hh 5 (by decide),
    hb,(quad_square l m).1,(quad_square l m).2]
  ring

lemma pr_cube (hb : B.coeff 7=4*l) (m : R) :
    project B (quadBase l m^3) .sixth=1 ∧
    project B (quadBase l m^3) .fifth=3*l ∧
    project B (quadBase l m^3) .skew= -10*l^3 := by
  have he : quadBase l m^3=X^6+C (3*l)*X^5+C (3*m+3*l^2)*X^4+
      C (l^3+6*l*m)*X^3+C (3*l^2*m+3*m^2)*X^2+C (3*l*m^2)*X+C (m^3) := by
    unfold quadBase;simp only [map_add,map_mul,map_pow,map_ofNat];ring
  rw [he]
  simp only [project,rem8,hb,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,
    coeff_X,coeff_C]
  norm_num
  ring

lemma pr_x_square (hb : B.coeff 7=4*l) (m : R) :
    project B (X*quadBase l m^2) .sixth=0 ∧
    project B (X*quadBase l m^2) .fifth=1 ∧
    project B (X*quadBase l m^2) .skew=4*m-6*l^2 := by
  have he : X*quadBase l m^2=X^5+C (2*l)*X^4+C (2*m+l^2)*X^3+C (2*l*m)*X^2+C (m^2)*X := by
    unfold quadBase;simp only [map_add,map_mul,map_pow,map_ofNat];ring
  rw [he]
  simp only [project,rem8,hb,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X]
  norm_num
  ring

lemma pr_x (B : R[X]) (l m : R) :
    project B (X*quadBase l m) .sixth=0 ∧
    project B (X*quadBase l m) .fifth=0 ∧
    project B (X*quadBase l m) .skew=2 := by
  simp only [project,rem8,quadBase,coeff_sub,coeff_add,coeff_X_mul,coeff_X_pow,
    coeff_C_mul,coeff_C,coeff_X]
  norm_num

end MF01.LastGate.ContactLift.Ends.Twins
