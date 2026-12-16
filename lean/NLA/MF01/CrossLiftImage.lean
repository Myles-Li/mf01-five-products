import NLA.MF01.CrossLiftCriterion

/-! Check equalities over F[X] modulo the degree-51 gate in the
    parameter r. The code uses variables X₁=r, X₂=0, X₃=X. -/
open Polynomial
namespace MF01.LastGate.CrossLift.Cert
open Digits13 Digits13.Form

abbrev Line := List ℕ
abbrev Sheet := List Line

def book (u : Sheet) := stack (u.map row)
def entry (u : Sheet) (i : ℕ) := (u.map row).getD i 0

variable {F : Type*} [Field F] (r : F)

noncomputable def value (t : Line) := ev r 0 0 (row t)
noncomputable def interp (t : Sheet) := series r 0 0 (t.map row)

noncomputable def image : Form → F[X]
  | .mono a i j k => C (a*(r^i*(0:F)^j))*X^k
  | .plus p q => image p+image q
  | .times p q => image p*image q

lemma i_add (p q : Form) : image r (p+q)=image r p+image r q := by
  change image r (.plus p q)=_
  rw [image]
lemma i_mul (p q : Form) : image r (p*q)=image r p*image r q := by
  change image r (.times p q)=_
  rw [image]
lemma i_nat (n : ℕ) : image r (OfNat.ofNat n)=C (n:F) := by
  change image r (.mono n 0 0 0)=_
  simp [image]
lemma i_zero : image r 0=0 := by simpa using i_nat r 0
lemma i_one : image r 1=1 := by simpa using i_nat r 1
lemma i_num (n : ℕ) [n.AtLeastTwo] :
    image r (OfNat.ofNat n)=C (OfNat.ofNat n : F) := i_nat r n
lemma i_pow (p : Form) (j : ℕ) : image r (p^j)=image r p^j := by
  change image r (Form.power p j)=_
  induction j with
  | zero => rw [power,i_one,pow_zero]
  | succ n ih => rw [power,i_mul,ih,pow_succ']
lemma i_x : image r X₃=X := by simp [X₃,image]
lemma i_row (t : Line) : image r (row t)=C (value r t) := by
  unfold value
  induction t with
  | nil => simp [row,i_zero]
  | cons a l ih =>
    cases l with
    | nil => simp [row,image,ev]
    | cons b l =>
      rw [row,i_add,i_mul,ih,ev_add,ev_mul,ev_X₁,map_add,map_mul]
      simp [image,ev,X₁]

lemma i_book (u : Sheet) : image r (book u)=interp r u := by
  unfold book interp
  induction u with
  | nil => simp [stack,series,i_zero]
  | cons a l ih =>
    cases l with
    | nil => simp [stack,series,i_row,value]
    | cons b l =>
      simp only [List.map_cons] at ih ⊢
      rw [stack,i_add,i_mul,i_row,i_x,ih,series]
      rfl

lemma interp_coeff (u : Sheet) (i : ℕ) : (interp r u).coeff i=ev r 0 0 (entry u i) :=
  entry_series _ _ _ _ _

lemma degree (u : Sheet) (n : ℕ) (h : u.length≤n+1) : (interp r u).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [interp_coeff,entry,List.getD,List.getElem?_eq_none (by rw [List.length_map];omega)]
  exact ev_zero _ _ _

lemma i_eval {K : Type*} [Field K] (φ : F[X] →+* K) (p : Form) :
    ev (φ (C r)) 0 (φ X) p=φ (image r p) := by
  induction p with
  | mono a i j k =>
    simp only [ev,image,map_mul,map_pow,map_natCast,map_zero]
    ring
  | plus p q hp hq => rw [image,map_add,ev,hp,hq]
  | times p q hp hq => rw [image,map_mul,ev,hp,hq]

variable [CharP F 13]

lemma i_sub (p q : Form) : image r (p-q)=image r p-image r q := by
  change image r (p+12*q)=_
  rw [i_add,i_mul,i_num r 12,map_ofNat]
  have hh := congrArg C (zero13 (F:=F))
  rw [map_ofNat,map_zero] at hh
  linear_combination image r q*hh

lemma same {p q : Form} {b : Box} {k : ℕ} (h : test b k (p-q)=true) :
    image r p=image r q := by
  let K := FractionRing F[X]
  let φ : F[X] →+* K := algebraMap _ _
  let : CharP K 13 := CharP.of_ringHom_of_ne_zero (φ.comp C) 13 (by decide)
  have he := Form.same (φ (C r)) 0 (φ X) h
  rw [i_eval,i_eval] at he
  exact IsFractionRing.injective F[X] K he

def modEq (b : Box) (k : ℕ) (p q u : Form) := test b k (p-(q+Simple.gate*u))

lemma reduce {p q u : Form} {b : Box} {k : ℕ} (hr : ev r 0 0 Simple.gate=0)
    (h : modEq b k p q u=true) : image r p=image r q := by
  have he := same r h
  rw [i_add,i_mul,Simple.gate,table,i_row,value] at he
  rw [Simple.gate,table] at hr
  rwa [hr,map_zero,zero_mul,add_zero] at he

end MF01.LastGate.CrossLift.Cert
