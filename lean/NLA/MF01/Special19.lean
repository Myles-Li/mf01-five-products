import NLA.MF01.FiveTests
import Mathlib.Tactic.LinearCombination

open Polynomial
namespace MF01.Special19

variable {F : Type*} [Field F]

noncomputable def s : F[X] := X^6*(X-1)^10
noncomputable def b : F[X] := X^3*(X-1)^5

lemma properties : (s (F:=F)).natDegree = 16 ∧ (b (F:=F)).natDegree = 8 ∧
    (b (F:=F)).coeff 8 = 1 ∧ (b (F:=F)).coeff 7 = -5 := by
  have hb : (b (F:=F)) = (C (-1:F)*X^3 +
        C (5:F)*X^4 +
        C (-10:F)*X^5 +
        C (10:F)*X^6 +
        C (-5:F)*X^7 +
        C (1:F)*X^8) := by
    dsimp [b];norm_num [map_ofNat];ring
  have hs : (s (F:=F)) = (b (F:=F))^2 := by dsimp [s,b];ring
  have ht : (b (F:=F)).coeff 8 = 1 := by rw [hb];norm_num [coeff_C_mul_X_pow]
  have hd : (b (F:=F)).natDegree = 8 := by
    apply le_antisymm
    · dsimp [b];compute_degree!
    · by_contra! hn
      rw [coeff_eq_zero_of_natDegree_lt hn] at ht
      exact zero_ne_one ht
  refine ⟨by rw [hs,natDegree_pow,hd],hd,ht,?_⟩
  rw [hb];norm_num [coeff_C_mul_X_pow]

lemma dir0 : Tests (s (F:=F)) b (X^5*(X-1)^20) (1) (-5) (10) (-40) (0) := by
  refine ⟨(C (-10:F)*X^0 +
        C (45:F)*X^1 +
        C (-120:F)*X^2 +
        C (210:F)*X^3 +
        C (-252:F)*X^4 +
        C (210:F)*X^5 +
        C (-120:F)*X^6 +
        C (45:F)*X^7 +
        C (-10:F)*X^8 +
        C (1:F)*X^9),
      (C (-1:F)*X^2 +
        C (5:F)*X^3 +
        C (-10:F)*X^4 +
        C (10:F)*X^5 +
        C (-5:F)*X^6 +
        C (1:F)*X^7),
      (0 : F[X]),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [s,b];norm_num [map_ofNat];ring
  · compute_degree!
  · compute_degree!
  all_goals norm_num [coeff_C_mul_X_pow,coeff_X,coeff_one,(properties (F:=F)).2.2.2]

lemma dir1 : Tests (s (F:=F)) b (X^4*(X-1)^20) (-10) (51) (-105) (430) (0) := by
  refine ⟨(C (45:F)*X^0 +
        C (-120:F)*X^1 +
        C (210:F)*X^2 +
        C (-252:F)*X^3 +
        C (210:F)*X^4 +
        C (-120:F)*X^5 +
        C (45:F)*X^6 +
        C (-10:F)*X^7 +
        C (1:F)*X^8),
      (C (-1:F)*X^1 +
        C (15:F)*X^2 +
        C (-60:F)*X^3 +
        C (110:F)*X^4 +
        C (-105:F)*X^5 +
        C (51:F)*X^6 +
        C (-10:F)*X^7),
      (0 : F[X]),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [s,b];norm_num [map_ofNat];ring
  · compute_degree!
  · compute_degree!
  all_goals norm_num [coeff_C_mul_X_pow,coeff_X,coeff_one,(properties (F:=F)).2.2.2]

lemma dir2 : Tests (s (F:=F)) b (X^3*(X-1)^20) (45) (-235) (501) (-2105) (0) := by
  refine ⟨(C (-120:F)*X^0 +
        C (210:F)*X^1 +
        C (-252:F)*X^2 +
        C (210:F)*X^3 +
        C (-120:F)*X^4 +
        C (45:F)*X^5 +
        C (-10:F)*X^6 +
        C (1:F)*X^7),
      (C (-1:F)*X^0 +
        C (15:F)*X^1 +
        C (-105:F)*X^2 +
        C (335:F)*X^3 +
        C (-555:F)*X^4 +
        C (501:F)*X^5 +
        C (-235:F)*X^6 +
        C (45:F)*X^7),
      (0 : F[X]),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [s,b];norm_num [map_ofNat];ring
  · compute_degree!
  · compute_degree!
  all_goals norm_num [coeff_C_mul_X_pow,coeff_X,coeff_one,(properties (F:=F)).2.2.2]

lemma dir3 : Tests (s (F:=F)) b (X^19*(X-1)^0) (715) (-1573) (2145) (-2145) (1820) := by
  refine ⟨(C (220:F)*X^0 +
        C (55:F)*X^1 +
        C (10:F)*X^2 +
        C (1:F)*X^3),
      (C (1365:F)*X^0 +
        C (1001:F)*X^1 +
        C (715:F)*X^2 +
        C (715:F)*X^3 +
        C (-715:F)*X^4 +
        C (2145:F)*X^5 +
        C (-1573:F)*X^6 +
        C (715:F)*X^7),
      (C (1365:F)*X^3 +
        C (-5824:F)*X^4 +
        C (9360:F)*X^5 +
        C (-6720:F)*X^6 +
        C (1820:F)*X^7),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [s,b];norm_num [map_ofNat];ring
  · compute_degree!
  · compute_degree!
  all_goals norm_num [coeff_C_mul_X_pow,coeff_X,coeff_one,(properties (F:=F)).2.2.2]

lemma dir4 : Tests (s (F:=F)) b (X^12*(X-1)^9) (1) (-4) (6) (-18) (0) := by
  refine ⟨(C (1:F)*X^0 +
        C (1:F)*X^1 +
        C (1:F)*X^2 +
        C (1:F)*X^3 +
        C (1:F)*X^4 +
        C (1:F)*X^5),
      (C (1:F)*X^3 +
        C (-4:F)*X^4 +
        C (6:F)*X^5 +
        C (-4:F)*X^6 +
        C (1:F)*X^7),
      (0 : F[X]),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [s,b];norm_num [map_ofNat];ring
  · compute_degree!
  · compute_degree!
  all_goals norm_num [coeff_C_mul_X_pow,coeff_X,coeff_one,(properties (F:=F)).2.2.2]

lemma dir5 : Tests (s (F:=F)) b (X^12*(X-1)^1) (0) (0) (1) (40) (84) := by
  refine ⟨(0 : F[X]),
      (C (56:F)*X^0 +
        C (35:F)*X^1 +
        C (20:F)*X^2 +
        C (10:F)*X^3 +
        C (4:F)*X^4 +
        C (1:F)*X^5),
      (C (56:F)*X^3 +
        C (-245:F)*X^4 +
        C (405:F)*X^5 +
        C (-300:F)*X^6 +
        C (84:F)*X^7),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [s,b];norm_num [map_ofNat];ring
  · compute_degree!
  · compute_degree!
  all_goals norm_num [coeff_C_mul_X_pow,coeff_X,coeff_one,(properties (F:=F)).2.2.2]

theorem unique_relation [CharP F 19] (x0 x1 x2 x3 x4 x5 : F)
    (h : FirstOrder s b (C x0*(X^5*(X-1)^20) +
      C x1*(X^4*(X-1)^20) +
      C x2*(X^3*(X-1)^20) +
      C x3*(X^19*(X-1)^0) +
      C x4*(X^12*(X-1)^9) +
      C x5*(X^12*(X-1)^1))) :
    x0 = 10*x5 ∧ x1 = 4*x5 ∧ x2 = 7*x5 ∧ x3 = 2*x5 ∧ x4 = 14*x5 := by
  have ht := (((((dir0.scale x0).add (dir1.scale x1)).add (dir2.scale x2)).add
    (dir3.scale x3)).add (dir4.scale x4)).add (dir5.scale x5)
  obtain ⟨hs,hb,hu,_⟩ := properties (F:=F)
  obtain ⟨r0,r1,r2,r3,r4⟩ := ht.must_vanish h hs hb hu
  have hn : (19:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 19
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination (-8)*r0 + (4)*r1 + (-6)*r2 + (3)*r3 + (-6)*r4 +
        ((11)*x0 + (-116)*x1 + (559)*x2 + (2223)*x3 + (6)*x4 + (20)*x5)*hn
  · linear_combination (-5)*r0 + (1)*r1 + (3)*r2 + (-9)*r3 + (-1)*r4 +
        ((-20)*x0 + (215)*x1 + (-1052)*x2 + (-988)*x3 + (-9)*x4 + (23)*x5)*hn
  · linear_combination (-3)*r0 + (-3)*r1 + (9)*r2 + (-6)*r3 + (9)*r4 +
        ((-18)*x0 + (192)*x1 + (-932)*x2 + (-2691)*x3 + (-9)*x4 + (-28)*x5)*hn
  · linear_combination (-5)*r4 +
        ((479)*x3 + (22)*x5)*hn
  · linear_combination (-1)*r0 + (8)*r1 + (-8)*r2 + (6)*r3 + (-7)*r4 +
        ((19)*x0 + (-202)*x1 + (977)*x2 + (2951)*x3 + (10)*x4 + (18)*x5)*hn

end MF01.Special19
