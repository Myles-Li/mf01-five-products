import NLA.MF01.OrdinaryTests

/-! Linear tests at a simple zero and a double root in characteristic seven.
Reuse the same polynomial interpretation and five-column calculation. -/

open Polynomial
namespace MF01.Ord7
open Ordinary19

def nz7 (u : U) : Bool := u.all fun a => a % 7 == 0
def vz7 (v : V) : Bool := v.all nz7
def same7 (v w : V) := vz7 (minus v w)
def mon (i j k : ℕ) := BiPoly.mul
  (BiPoly.mul (ppow [[],[1]] i) (ppow [[1],[1]] j)) (ppow [[0,-1],[1]] k)
def s7 := mon 11 4 1
def quad : U := [-1,1,1]
def hh := BiPoly.add (mon 28 0 0) (BiPoly.mul [[6]] (mon 21 0 0))

def ok7 (v : Witness) (b D : V) :=
  v.l.length ≤ 8 && v.e.length ≤ 8 &&
  same7 D (BiPoly.add (BiPoly.add (BiPoly.mul s7 v.q) (BiPoly.mul b v.l)) v.e)

def dot7 (w m : Column) (q : U) (i : ℤ) :=
  nz7 (ZPoly.add (pair w m) (ZPoly.add (ZPoly.mul quad q) [-i]))

variable {F : Type*} [Field F] (c : F)

lemma pol_mon (i j k : ℕ) : pol c (mon i j k) = X^i*(X+1)^j*(X-C c)^k := by
  rw [mon,pol_mul,pol_mul,pol_pow,pol_pow,pol_pow]
  norm_num [pol,val]
  ring

lemma pol_hh : pol c hh = X^28+6*X^21 := by
  rw [hh,pol_add,pol_mul,pol_mon,pol_mon]
  norm_num [pol,val,map_ofNat]

variable [CharP F 7]

lemma nz7_sound {u : U} (h : nz7 u = true) : val c u = 0 := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    simp only [nz7,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨r,hr⟩ := Int.dvd_of_emod_eq_zero h.1
    have h7 : (7:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 7
    rw [val,ih h.2,hr,Int.cast_mul,Int.cast_ofNat,h7,zero_mul,mul_zero,add_zero]

lemma vz7_sound {v : V} (h : vz7 v = true) : pol c v = 0 := by
  induction v with
  | nil => rfl
  | cons a t ih =>
    simp only [vz7,List.all_cons,Bool.and_eq_true] at h
    rw [pol,nz7_sound c h.1,ih h.2,map_zero,mul_zero,zero_add]

lemma same7_sound {v w : V} (h : same7 v w = true) : pol c v = pol c w := by
  have he := vz7_sound c h
  rwa [pol_minus,sub_eq_zero] at he

lemma drop7 {a : V} {n : ℕ} (h : vz7 (a.drop (n+1)) = true) :
    (pol c a).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have he := congrArg (fun f : F[X] => f.coeff (j-(n+1))) (vz7_sound c h)
  rw [pol_coeff,coeff_zero,List.getD,List.getElem?_drop,Nat.add_sub_of_le (by omega)] at he
  rw [pol_coeff,List.getD]
  exact he

theorem valid7 {v : Witness} {b : V} {D : V} (h : ok7 v b D = true) :
    TestColumn c (pol c s7) (pol c b) (pol c D) (v.col b) := by
  simp only [ok7,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,he⟩,hs⟩ := h
  have hw := same7_sound c hs
  rw [pol_add,pol_add,pol_mul,pol_mul] at hw
  refine ⟨pol c v.q,pol c v.l,pol c v.e,hw,pol_bound c hl,pol_bound c he,
    pol_coeff c _ _,pol_coeff c _ _,pol_coeff c _ _,?_,pol_coeff c _ _⟩
  dsimp [Witness.col]
  rw [pol_coeff,pol_coeff,pol_coeff,val_add,val_scale,val_scale,val_mul]
  norm_num
  ring

lemma dot7_sound (hc : val c quad = 0) {w m : Column} {q : U} {i : ℤ}
    (h : dot7 w m q i = true) : val c (pair w m) = (i:F) := by
  have hr := nz7_sound c h
  rw [val_add,val_add,val_mul,hc,zero_mul,zero_add,val,val,mul_zero,add_zero,
    Int.cast_neg,← sub_eq_add_neg,sub_eq_zero] at hr
  exact hr

end MF01.Ord7
