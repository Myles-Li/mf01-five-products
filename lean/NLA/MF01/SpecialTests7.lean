import NLA.MF01.FiveTests
import Mathlib.Tactic.LinearCombination

/-! Linear obstruction at the triple zero of the free cubic.
The determinant over the integers is -6614, a unit at seven. -/

open Polynomial
namespace MF01.Sep7

variable {F : Type*} [Field F]

noncomputable def s : F[X] := X^12*(X+1)^4
noncomputable def b : F[X] := X^6*(X+1)^2
noncomputable def h : F[X] := X^28+6*X^21

lemma properties : (s (F:=F)).natDegree = 16 ∧ (b (F:=F)).natDegree = 8 ∧
    (b (F:=F)).coeff 8 = 1 ∧ (b (F:=F)).coeff 7 = 2 := by
  have hb : (b (F:=F)) = X^8 + C (2:F)*X^7 + X^6 := by
    dsimp [b];norm_num [map_ofNat];ring
  have hs : (s (F:=F)) = (b (F:=F))^2 := by dsimp [s,b];ring
  have ht : (b (F:=F)).coeff 8 = 1 := by rw [hb];norm_num [coeff_C_mul_X_pow]
  have hd : (b (F:=F)).natDegree = 8 :=
    natDegree_eq_of_le_of_coeff_ne_zero (by dsimp [b];compute_degree!) (by rw [ht];exact one_ne_zero)
  refine ⟨by rw [hs,natDegree_pow,hd],hd,ht,?_⟩
  rw [hb];norm_num [coeff_C_mul_X_pow]

lemma col0 : Tests (s (F:=F)) b (X^11*(X+1)^8) (1) (2) (1) (0) (0) := by
  refine ⟨C (4:F)*X^0 +
       C (6:F)*X^1 +
       C (4:F)*X^2 +
       C (1:F)*X^3,
       C (1:F)*X^5 +
       C (2:F)*X^6 +
       C (1:F)*X^7,
       (0 : F[X]),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [s,b];norm_num [map_ofNat];ring
  · compute_degree!
  · compute_degree!
  all_goals norm_num [coeff_C_mul_X_pow,coeff_X,coeff_one,(properties (F:=F)).2.2.2]

lemma col1 : Tests (s (F:=F)) b (X^10*(X+1)^8) (4) (9) (6) (-2) (0) := by
  refine ⟨C (6:F)*X^0 +
       C (4:F)*X^1 +
       C (1:F)*X^2,
       C (1:F)*X^4 +
       C (6:F)*X^5 +
       C (9:F)*X^6 +
       C (4:F)*X^7,
       (0 : F[X]),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [s,b];norm_num [map_ofNat];ring
  · compute_degree!
  · compute_degree!
  all_goals norm_num [coeff_C_mul_X_pow,coeff_X,coeff_one,(properties (F:=F)).2.2.2]

lemma col2 : Tests (s (F:=F)) b (X^9*(X+1)^8) (6) (16) (15) (-10) (0) := by
  refine ⟨C (4:F)*X^0 +
       C (1:F)*X^1,
       C (1:F)*X^3 +
       C (6:F)*X^4 +
       C (15:F)*X^5 +
       C (16:F)*X^6 +
       C (6:F)*X^7,
       (0 : F[X]),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [s,b];norm_num [map_ofNat];ring
  · compute_degree!
  · compute_degree!
  all_goals norm_num [coeff_C_mul_X_pow,coeff_X,coeff_one,(properties (F:=F)).2.2.2]

lemma col3 : Tests (s (F:=F)) b (X^3*(X+1)^8) (0) (0) (0) (2) (15) := by
  refine ⟨(0 : F[X]),
       C (20:F)*X^0 +
       C (15:F)*X^1 +
       C (6:F)*X^2 +
       C (1:F)*X^3,
       C (1:F)*X^3 +
       C (8:F)*X^4 +
       C (28:F)*X^5 +
       C (36:F)*X^6 +
       C (15:F)*X^7,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [s,b];norm_num [map_ofNat];ring
  · compute_degree!
  · compute_degree!
  all_goals norm_num [coeff_C_mul_X_pow,coeff_X,coeff_one,(properties (F:=F)).2.2.2]

lemma col4 : Tests (s (F:=F)) b h (-56) (-152) (38) (182) (68) := by
  refine ⟨C (119:F)*X^0 +
       C (-154:F)*X^1 +
       C (166:F)*X^2 +
       C (-160:F)*X^3 +
       C (141:F)*X^4 +
       C (-114:F)*X^5 +
       C (84:F)*X^6 +
       C (-56:F)*X^7 +
       C (35:F)*X^8 +
       C (-20:F)*X^9 +
       C (10:F)*X^10 +
       C (-4:F)*X^11 +
       C (1:F)*X^12,
       C (-63:F)*X^0 +
       C (58:F)*X^1 +
       C (-53:F)*X^2 +
       C (48:F)*X^3 +
       C (-43:F)*X^4 +
       C (38:F)*X^5 +
       C (-152:F)*X^6 +
       C (-56:F)*X^7,
       C (63:F)*X^6 +
       C (68:F)*X^7,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [s,b,h];norm_num [map_ofNat];ring
  · compute_degree!
  · compute_degree!
  all_goals norm_num [coeff_C_mul_X_pow,coeff_X,coeff_one,(properties (F:=F)).2.2.2]

theorem independent [CharP F 7] (x0 x1 x2 x3 x4 : F)
    (hw : FirstOrder s b (C x0*(X^11*(X+1)^8) + C x1*(X^10*(X+1)^8) +
      C x2*(X^9*(X+1)^8) + C x3*(X^3*(X+1)^8) + C x4*h)) :
    x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 := by
  have ht := ((((col0.scale x0).add (col1.scale x1)).add (col2.scale x2)).add
    (col3.scale x3)).add (col4.scale x4)
  obtain ⟨hs,hb,hu,_⟩ := properties (F:=F)
  obtain ⟨r0,r1,r2,r3,r4⟩ := ht.must_vanish hw hs hb hu
  have hn : (7:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 7
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination (3)*r0 + (-2)*r1 + (2)*r2 + (3)*r3 + (1)*r4 +
        ((2)*x2 + (-3)*x3 + (-118)*x4)*hn
  · linear_combination (-2)*r0 + (-3)*r1 + (1)*r2 + (-1)*r3 + (2)*r4 +
        ((1)*x0 + (4)*x1 + (5)*x2 + (-4)*x3 + (-80)*x4)*hn
  · linear_combination (1)*r0 + (-1)*r2 + (-1)*r3 + (2)*r4 +
        ((-4)*x3 + (20)*x4)*hn
  · linear_combination (3)*r0 + (-3)*r1 + (3)*r2 + (-2)*r3 + (-2)*r4 +
        ((-1)*x1 + (-5)*x2 + (5)*x3 + (14)*x4)*hn
  · linear_combination (-2)*r0 + (2)*r1 + (-2)*r2 + (-1)*r3 + (2)*r4 +
        ((-4)*x3 + (45)*x4)*hn

end MF01.Sep7
