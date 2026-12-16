import NLA.MF01.WholeSeries7
import NLA.MF01.FirstOrder
import Mathlib.Algebra.Polynomial.Reverse

/-! Bridge from coefficient certificates to the two actual square roots. -/
open Polynomial
namespace MF01.Whole7
open Terms19 (Point)

variable {K : Type*} [Field K] (x : Point K)
noncomputable def revFrom (j : ℕ) : Vec → K[X]
  | [] => 0
  | r::s => C ((planes j r).atPoint x) + X*revFrom (j+1) s

noncomputable def rev := revFrom x 0

lemma coeff_from (v : Vec) (i j : ℕ) :
    (revFrom x j v).coeff i = (planes (j+i) (v.getD i [])).atPoint x := by
  induction v generalizing i j with
  | nil => rw [revFrom,coeff_zero];rfl
  | cons t ts ih =>
    cases i with
    | zero => simp [revFrom,List.getD]
    | succ i =>
      rw [revFrom,coeff_add,coeff_C,coeff_X_mul,ih,show j+1+i=j+i.succ by omega]
      simp [List.getD]

lemma coeff_rev (v : Vec) (i : ℕ) : (rev x v).coeff i = atV x v i := by
  rw [rev,coeff_from,zero_add];rfl

lemma deg_rev {v : Vec} {n : ℕ} (h : v.length ≤ n+1) : (rev x v).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_rev,atV_high x (by omega)]

variable [CharZero K] {P S : K[X]} {n m : ℕ} {s p g : Vec}

omit [CharZero K] in
lemma compare_square (h : squareTest s p g m = true)
    (hs : S.natDegree ≤ n) (hr : reflect n S = rev x s)
    (hp : reflect (n+n) P = rev x p)
    (i : ℕ) (hi : i ≤ m) (hn : i ≤ n+n) :
    (S^2-P).coeff (n+n-i) = atV x g i := by
  have he := squareTest_sound x h i hi
  have ht : (reflect (n+n) (S^2)).coeff i =
      ∑ j ∈ Finset.range (i+1), atV x s j * atV x s (i-j) := by
    rw [sq,reflect_mul S S hs hs,hr,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j k => (rev x s).coeff j*(rev x s).coeff k) i]
    simp only [coeff_rev]
  have hv := congrArg (fun f : K[X] => f.coeff i) hp
  rw [coeff_reflect,revAt_le hn] at ht
  rw [coeff_reflect,revAt_le hn,coeff_rev] at hv
  rw [coeff_sub,ht,hv,he]

theorem identify (h : squareTest s p g m = true)
    (hd : S.natDegree ≤ n) (ht : S.coeff n=1) (he : (S^2-P).natDegree < n)
    (hp : reflect (n+n) P = rev x p)
    (hl : s.length ≤ n+1) (hu : atV x s 0 = 1) (hn : n ≤ m)
    (hz : g.take (n+1) = List.replicate (n+1) []) :
    reflect n S = rev x s := by
  let T := reflect n (rev x s)
  have hT : T.natDegree ≤ n := natDegree_reflect_le.trans (max_le le_rfl (deg_rev x hl))
  have h0 : T.coeff n = 1 := by
    dsimp [T]
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,coeff_rev,hu]
  have h2 : (2:K) ≠ 0 := by norm_num
  have hv : C (0:K) ∣ S-T := by
    apply high_dvd (n:=n) (A:=S+T) (natDegree_add_le_of_degree_le hd hT)
    · rw [coeff_add,ht,h0,one_add_one_eq_two]; exact isUnit_iff_ne_zero.mpr h2
    intro i
    left
    rw [show (S+T)*(S-T) = (S^2-P)-(T^2-P) by ring,coeff_sub,
      coeff_eq_zero_of_natDegree_lt (he.trans_le (by omega))]
    by_cases hi : i≤n
    · have hx := compare_square x h hT reflect_reflect hp (n-i) (by omega) (by omega)
      have hnil : g.getD (n-i) [] = [] := by
        have ha := congrArg (fun v : Vec => v[n-i]?) hz
        simp [show n-i<n+1 by omega] at ha
        simp [List.getD,ha]
      rw [show n+n-(n-i) = n+i by omega,atV,layer,hnil] at hx
      rw [hx,show (planes (n-i) []).atPoint x = 0 from rfl,sub_zero]
    · have ht' : (T^2).natDegree < n+i := by rw [natDegree_pow];omega
      rw [coeff_sub,coeff_eq_zero_of_natDegree_lt ht',coeff_eq_zero_of_natDegree_lt
        (show P.natDegree < n+i from by
          have hm : P = S^2-(S^2-P) := by ring
          rw [hm]
          exact (natDegree_sub_le _ _).trans_lt (max_lt (by rw [natDegree_pow];omega) (by omega))),
        sub_zero,sub_zero]
  rw [map_zero,zero_dvd_iff,sub_eq_zero] at hv
  rw [hv,show T=reflect n (rev x s) from rfl,reflect_reflect]

end MF01.Whole7
