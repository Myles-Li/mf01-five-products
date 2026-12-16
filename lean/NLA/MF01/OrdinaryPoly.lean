import NLA.MF01.BiPoly
import NLA.MF01.FiveTests

/-! Dense univariate and bivariate certificates over arbitrary extensions
of the field of 19 elements. -/

open Polynomial
namespace MF01.Ordinary19

abbrev U := List ℤ
abbrev V := BiPoly.T

def nz (u : U) : Bool := u.all fun a => a % 19 == 0
def vz (v : V) : Bool := v.all nz
def minus (v w : V) := BiPoly.add v (w.map (ZPoly.scale (-1)))
def same (v w : V) := vz (minus v w)
def ppow (v : V) : ℕ → V
  | 0 => [[1]]
  | n+1 => BiPoly.mul v (ppow v n)
def mono (i j k : ℕ) := BiPoly.mul
  (BiPoly.mul (ppow [[],[1]] i) (ppow [[-1],[1]] j)) (ppow [[0,-1],[1]] k)
def sqRoot := mono 5 10 1
def quint : U := [18,13,9,16,3,9]

variable {F : Type*} [Field F] (c : F)

def val : U → F
  | [] => 0
  | a::as => (a:F)+c*val as

noncomputable def pol : V → F[X]
  | [] => 0
  | a::as => C (val c a) + X*pol as

lemma val_add (u v : U) : val c (ZPoly.add u v) = val c u + val c v := by
  induction u generalizing v with
  | nil => simp [ZPoly.add,val]
  | cons a t ih =>
    cases v with
    | nil => simp [ZPoly.add,val]
    | cons b w => simp only [ZPoly.add,val,ih,Int.cast_add];ring

lemma val_scale (a : ℤ) (u : U) : val c (ZPoly.scale a u) = (a:F)*val c u := by
  induction u with
  | nil => simp [ZPoly.scale,val]
  | cons b t ih =>
    rw [show ZPoly.scale a (b::t)=a*b::ZPoly.scale a t from rfl,val,val,ih,Int.cast_mul]
    ring

lemma val_mul (u v : U) : val c (ZPoly.mul u v) = val c u * val c v := by
  induction u with
  | nil => simp [ZPoly.mul,val]
  | cons a t ih =>
    rw [ZPoly.mul,val_add,val_scale,val,val,ih,Int.cast_zero]
    ring

lemma pol_add (u v : V) : pol c (BiPoly.add u v) = pol c u + pol c v := by
  induction u generalizing v with
  | nil => simp [BiPoly.add,pol]
  | cons a t ih =>
    cases v with
    | nil => simp [BiPoly.add,pol]
    | cons b w => simp only [BiPoly.add,pol,ih,val_add,map_add];ring

lemma pol_scale (u : U) (v : V) :
    pol c (v.map (ZPoly.mul u)) = C (val c u)*pol c v := by
  induction v with
  | nil => simp [pol]
  | cons a t ih =>
    rw [List.map_cons,pol,ih,pol,val_mul,map_mul]
    ring

lemma pol_mul (u v : V) : pol c (BiPoly.mul u v) = pol c u * pol c v := by
  induction u with
  | nil => simp [BiPoly.mul,pol]
  | cons a t ih =>
    rw [BiPoly.mul,pol_add,pol_scale,pol,pol,ih,val,map_zero]
    ring

lemma pol_minus (u v : V) : pol c (minus u v) = pol c u - pol c v := by
  have hm : pol c (v.map (ZPoly.scale (-1))) = -pol c v := by
    induction v with
    | nil => simp [pol]
    | cons a t ih =>
      rw [List.map_cons,pol,ih,pol,val_scale,Int.cast_neg,Int.cast_one,neg_one_mul,map_neg]
      ring
  rw [minus,pol_add,hm,sub_eq_add_neg]

lemma pol_pow (v : V) (n : ℕ) : pol c (ppow v n) = (pol c v)^n := by
  induction n with
  | zero => simp [ppow,pol,val]
  | succ n ih => rw [ppow,pol_mul,ih,pow_succ']

lemma pol_mono (i j k : ℕ) : pol c (mono i j k) = X^i*(X-1)^j*(X-C c)^k := by
  rw [mono,pol_mul,pol_mul,pol_pow,pol_pow,pol_pow]
  norm_num [pol,val]
  rw [neg_add_eq_sub,neg_add_eq_sub]

lemma pol_coeff (a : V) (n : ℕ) : (pol c a).coeff n = val c (a.getD n []) := by
  induction a generalizing n with
  | nil => simp [pol,val,List.getD]
  | cons b xs ih =>
    cases n with
    | zero => simp [pol,List.getD]
    | succ n =>
      rw [pol,coeff_add,coeff_X_mul,ih,coeff_C]
      simp [List.getD]

lemma pol_bound {a : V} {n : ℕ} (h : a.length ≤ n+1) :
    (pol c a).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [pol_coeff,List.getD,List.getElem?_eq_none (by omega)]
  rfl

variable [CharP F 19]

lemma nz_sound {u : U} (h : nz u = true) : val c u = 0 := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    simp only [nz,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨r,hr⟩ := Int.dvd_of_emod_eq_zero h.1
    have h19 : (19:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 19
    rw [val,ih h.2,hr,Int.cast_mul,Int.cast_ofNat,h19,zero_mul,mul_zero,add_zero]

lemma vz_sound {v : V} (h : vz v = true) : pol c v = 0 := by
  induction v with
  | nil => rfl
  | cons a t ih =>
    simp only [vz,List.all_cons,Bool.and_eq_true] at h
    rw [pol,nz_sound c h.1,ih h.2,map_zero,mul_zero,zero_add]

lemma same_sound {v w : V} (h : same v w = true) : pol c v = pol c w := by
  have he := vz_sound c h
  rwa [pol_minus,sub_eq_zero] at he

lemma drop_bound {a : V} {n : ℕ} (h : vz (a.drop (n+1)) = true) :
    (pol c a).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have he := congrArg (fun f : F[X] => f.coeff (j-(n+1))) (vz_sound c h)
  rw [pol_coeff,coeff_zero,List.getD,List.getElem?_drop,Nat.add_sub_of_le (by omega)] at he
  rw [pol_coeff,List.getD]
  exact he

end MF01.Ordinary19
