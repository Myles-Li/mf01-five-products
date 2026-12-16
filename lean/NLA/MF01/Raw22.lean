import NLA.MF01.DigitPoly13
import NLA.MF01.DepressedScaled

/-! Substitute b=x, c=xy, d=xz, using only b≠0.
The input polynomial is multiplied by delta before taking powers. -/
open Polynomial
namespace MF01.Chart22
open Digits13 Digits13.Form LastGate LastGate.Relations

def den : Form := -6-2*X₁
def eForm : Form :=
  let b := X₁
  let c := X₁*X₂
  let d := X₁*X₃
  2*b*c+5*b^3-6*b*d+c^2-2*b^2*c+4*c*d
def fForm : Form :=
  let b := X₁
  let c := X₁*X₂
  let d := X₁*X₃
  (-b^3)-2*b*d-c^2+3*b^2*c+2*c*d+b^4-4*b^2*d+6*b*c^2
def qForm : Form :=
  let b := X₁
  let c := X₁*X₂
  let d := X₁*X₃
  (-5*b^3*c+5*b*c*d+3*c^3)*den-(4*b^2+d)*eForm-c*fForm

def values : List Form :=
  [den,0,X₁*den,X₁*X₂*den,X₁*X₃*den,eForm,fForm]
def Y (i : ℕ) := atPow values 7 i
def Z (i : ℕ) := atPow values 5 i
def f0 : Form := 6*Z 20+7*Z 19+X₁*Z 18
def f1 : Form := Y 17*Y 5-Y 18*Y 4
def f2 : Form := (Y 20-Y 19)*Y 4-(Y 7-Y 6)*Y 17
def f3 : Form := (Y 20-Y 19)*Y 5-(Y 7-Y 6)*Y 18

variable {F : Type*} [Field F] {x y z l t : F}

@[simp] lemma ev2 : ev x y z 2=2 := ev_num x y z 2
@[simp] lemma ev3 : ev x y z 3=3 := ev_num x y z 3
@[simp] lemma ev4 : ev x y z 4=4 := ev_num x y z 4
@[simp] lemma ev5 : ev x y z 5=5 := ev_num x y z 5
@[simp] lemma ev6 : ev x y z 6=6 := ev_num x y z 6
@[simp] lemma ev7 : ev x y z 7=7 := ev_num x y z 7

variable [CharP F 13]

@[simp] lemma read_den : ev x y z den=delta x 1 := by simp [den,delta]

@[simp] lemma read_e : ev x y z eForm=numE x (x*y) (x*z) 1 := by
  simp [eForm,numE]

@[simp] lemma read_f : ev x y z fForm=numF x (x*y) (x*z) 1 := by
  simp [fForm,numF]

@[simp] lemma read_q : ev x y z qForm=quadD x (x*y) (x*z) := by
  simp [qForm,quadD]

lemma read_values (hn : delta x 1≠0) :
    series x y z values=C (delta x 1)*input3 x (x*y) (x*z) := by
  have he : C (delta x 1)*C (numE x (x*y) (x*z) 1/delta x 1)=
      C (numE x (x*y) (x*z) 1) := by rw [← map_mul,mul_div_cancel₀ _ hn]
  have hf : C (delta x 1)*C (numF x (x*y) (x*z) 1/delta x 1)=
      C (numF x (x*y) (x*z) 1) := by rw [← map_mul,mul_div_cancel₀ _ hn]
  simp only [values,series,ev_zero,read_den,read_e,read_f,ev_mul,ev_X₁,ev_X₂,ev_X₃,
    input3,map_zero,mul_zero,add_zero,map_mul]
  linear_combination -X^5*he-X^6*hf

lemma read_at (hn : delta x 1≠0) (n i : ℕ) :
    ev x y z (atPow values n i)=delta x 1^n*(input3 x (x*y) (x*z)^n).coeff i := by
  rw [eval_atPow, read_values hn,mul_pow,← map_pow,coeff_C_mul]

theorem raw (h : scaledTests x (x*y) (x*z) l t) :
    ev x y z qForm=0 ∧ ev x y z f0=0 ∧ ev x y z f1=0 ∧
    ev x y z f2=0 ∧ ev x y z f3=0 := by
  obtain ⟨⟨-,hn,hq,h17,h18,h19,hg⟩,h20,-⟩ := h
  refine ⟨read_q.trans hq,?_,?_,?_,?_⟩
  · simp only [f0,ev_add,ev_mul,Z,ev6,ev7,ev_X₁,read_at hn]
    linear_combination (delta x 1)^5*hg
  all_goals
    simp only [f1,f2,f3,Y,ev_mul,ev_sub,read_at hn,h17,h18,h19,h20]
    ring

end MF01.Chart22
