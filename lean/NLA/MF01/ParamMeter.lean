import NLA.MF01.ParamEval

open Polynomial
namespace MF01.ParamCheck

structure Record where
  size : ℕ
  value : ℤ

def literal (B : ℤ) (p : List ℤ) : Record :=
  ⟨ZPoly.size p,ZPoly.atInt B p⟩

def entry (B : ℤ) (a : BiPoly.T) (n i : ℕ) : Record :=
  ⟨(BiPoly.size a)^n,(ZPoly.pow (BiPoly.pack B a) n).getD i 0⟩

def plus (r s : Record) : Record := ⟨r.size+s.size,r.value+s.value⟩
def times (r s : Record) : Record := ⟨r.size*s.size,r.value*s.value⟩
def scale (i : ℤ) (r : Record) : Record := ⟨i.natAbs*r.size,i*r.value⟩
def check (B : ℤ) (r : Record) := decide (r.size<B.natAbs) && decide (r.value=0)

variable {F : Type*} [Field F] {x : F} {B : ℤ} {r s : Record} {a b : F}

def Sound (x : F) (B : ℤ) (r : Record) (a : F) : Prop :=
  ∃ l : List ℤ, ZPoly.size l≤r.size ∧ ZPoly.atInt B l=r.value ∧ val x l=a

lemma lit (x : F) (B : ℤ) (l : List ℤ) : Sound x B (literal B l) (val x l) :=
  ⟨l,le_rfl,rfl,rfl⟩

lemma coeff (x : F) (B : ℤ) (p : BiPoly.T) (n i : ℕ) :
    Sound x B (entry B p n i) (((expand x p)^n).coeff i) := by
  refine ⟨(power p n).getD i [],(size_at _ _).trans (size_power _ _),?_,?_⟩
  · rw [pack_at,power_pack];rfl
  rw [← expand_coeff,power_val]

lemma Sound.plus' (ha : Sound x B r a) (hb : Sound x B s b) :
    Sound x B (plus r s) (a+b) := by
  obtain ⟨u,hu,hu',hu''⟩ := ha
  obtain ⟨v,hv,hv',hv''⟩ := hb
  exact ⟨ZPoly.add u v,(ZPoly.size_add _ _).trans (Nat.add_le_add hu hv),
    by rw [ZPoly.atInt_add,hu',hv'];rfl,by rw [val_add,hu'',hv'']⟩

lemma Sound.times' (ha : Sound x B r a) (hb : Sound x B s b) :
    Sound x B (times r s) (a*b) := by
  obtain ⟨u,hu,hu',hu''⟩ := ha
  obtain ⟨v,hv,hv',hv''⟩ := hb
  exact ⟨ZPoly.mul u v,(ZPoly.size_mul _ _).trans (Nat.mul_le_mul hu hv),
    by rw [ZPoly.atInt_mul,hu',hv'];rfl,by rw [val_mul,hu'',hv'']⟩

lemma Sound.scale' (ha : Sound x B r a) (i : ℤ) :
    Sound x B (scale i r) ((i:F)*a) := by
  obtain ⟨u,hu,hu',hu''⟩ := ha
  refine ⟨ZPoly.scale i u,?_,?_,?_⟩
  · rw [ZPoly.size_scale];exact Nat.mul_le_mul_left _ hu
  · rw [ZPoly.atInt_scale,hu'];rfl
  rw [val_scale,hu'']

lemma Sound.zero (ha : Sound x B r a) (h : check B r=true) : a=0 := by
  obtain ⟨u,hu,hu',hu''⟩ := ha
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact hu''.symm.trans (val_zero x (ZPoly.zero_of_atInt (hu.trans_lt h.1) (hu'.trans h.2)))

end MF01.ParamCheck
