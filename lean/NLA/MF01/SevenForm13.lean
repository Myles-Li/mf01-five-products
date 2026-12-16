import NLA.MF01.SevenChartRows13
import NLA.MF01.SevenSpecialContact

/-! Interpretation of three-variable expressions in the normalized
row system. The separating parameter may itself be an expression. -/
open Polynomial
namespace MF01.Seven.Special.Code
open Digits13 Digits13.Form

def oneList : List Form := [1,1,9,1,0,X₁,X₂,X₃]
def zeroList : List Form := [1,0,0,0,0,X₁,X₂,X₃]

variable (l : List Form) (u : Form)

def A := l.getD 1 0
def lam := 7*((A l)^13+u)
def Y (i : ℕ) := atPow l 7 i-(if 13 ≤ i then lam l u*atPow l 7 (i-13) else 0)
def W (i : ℕ) := if i≤16 then Y l u i else 0
def G (n : ℕ) := addFirst (fun i => W l u i*W l u (20+n-i)) (20+n+1)+
  (if n=0 then u*l.getD 7 0 else 0)
def H (n : ℕ) := addFirst (fun i => G l u i*atPow l 3 (n-i)) (n+1)
def L (i : ℕ) := if i<4 then H l u i else 0
def squareL (n : ℕ) := addFirst (fun i => L l u i*L l u (n-i)) (n+1)
def Q (n : ℕ) := addFirst (fun i => squareL l u i*atPow l 3 (n-i)) (n+1)
def J (i : ℕ) := -(2*atPow l 10 (i+8))+(if i=5 then (A l)^13+lam l u else 0)
def R21 := 2*H l u 1+3*A l*H l u 0
def det :=
  let a := A l
  let j := J l u
  let e := H l u
  let q := Q l u
  (e 6*q 3-q 2*e 7)*(2*j 5-3*a*j 4) +
  (q 2*j 3-j 2*q 3)*(2*e 9-3*a*e 8) +
  (j 2*e 7-e 6*j 3)*(2*q 5-3*a*q 4)

variable {F : Type*} [Field F] [CharP F 13] (x y z : F)
local notation "U" => series x y z l
local notation "b" => ev x y z u
omit [CharP F 13] in
@[simp] lemma eval3 : ev x y z 3=3 := ev_num x y z 3

omit [CharP F 13] in
lemma readA : ev x y z (A l)=(series x y z l).coeff 1 := (entry_series x y z l 1).symm

lemma readY (i : ℕ) : ev x y z (Y l u i)=Chart.Y U b i := by
  unfold Y Chart.Y
  split <;> simp only [ev_sub,ev_mul,eval_atPow,lam,Chart.lam,eval_7,ev_add,
    ev_pow,readA,ev_zero]

lemma readW (i : ℕ) : ev x y z (W l u i)=Chart.W U b i := by
  unfold W Chart.W
  split <;> simp only [readY,ev_zero]

lemma readG (i : ℕ) : ev x y z (G l u i)=Chart.G U b i := by
  unfold G Chart.G Chart.conv
  split <;> simp only [ev_add,eval_first,ev_mul,readW,ev_zero,entry_series]

lemma readH (i : ℕ) : ev x y z (H l u i)=Chart.H U b i := by
  simp only [H,Chart.H,Chart.conv,eval_first,ev_mul,readG,eval_atPow]

lemma readL (i : ℕ) : ev x y z (L l u i)=Chart.L U b i := by
  unfold L Chart.L
  split <;> simp only [readH,ev_zero]

lemma readSq (i : ℕ) : ev x y z (squareL l u i)=
    Chart.conv (Chart.L U b) (Chart.L U b) i := by
  simp only [squareL,Chart.conv,eval_first,ev_mul,readL]

lemma readQ (i : ℕ) : ev x y z (Q l u i)=Chart.Q U b i := by
  simp only [Q,Chart.Q,Chart.conv,eval_first,ev_mul,readSq,eval_atPow]

lemma readJ (i : ℕ) : ev x y z (J l u i)=Chart.J U b i := by
  unfold J Chart.J
  split <;> simp only [ev_neg,ev_mul,eval_atPow,lam,Chart.lam,eval_7,ev_add,
    ev_pow,readA,ev_zero,eval_2]

lemma read21 : ev x y z (R21 l u)=2*Chart.H U b 1+3*(U).coeff 1*Chart.H U b 0 := by
  simp only [R21,ev_add,ev_mul,eval_2,eval3,readA,readH]

lemma readDet : ev x y z (det l u)=
    LastGate.det3 (Chart.row U b 2) (Chart.row U b 3) (Chart.last U b) := by
  simp only [det,ev_mul,ev_add,ev_sub,readA,readH,readQ,readJ,eval_2,eval3,
    LastGate.det3,Chart.row,Chart.last]

end MF01.Seven.Special.Code
