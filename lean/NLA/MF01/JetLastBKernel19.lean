import NLA.MF01.JetLastUnits19

namespace MF01.Hermite19.Jets.Cubic.Last
open JetRadix.Tri.Even Co Ordinary

variable {F : Type*} [Field F] [CharP F 19] {v x y : F}

def q0 := Co.minor b20 b28 b30 b38
def q1 := Co.minor b21 b28 b31 b38
def q2 := Co.minor b22 b28 b32 b38
def q3 := Co.minor b23 b28 b33 b38
def q4 := Co.minor b24 b28 b34 b38
def q5 := Co.minor b25 b28 b35 b38
def q6 := Co.minor b26 b28 b36 b38

def ba0 : Co := ⟨5,5,5⟩
def ba1 : Co := ⟨10,0,0⟩
def ba2 : Co := ⟨0,4,17⟩
def ba3 : Co := ⟨14,17,10⟩
def ba4 : Co := ⟨3,13,16⟩
def bc1 : Co := ⟨13,5,7⟩
def bc2 : Co := ⟨1,16,13⟩
def bc3 : Co := ⟨8,8,1⟩

local infixl:70 " *₃ " => Co.times
local infixl:65 " +₃ " => Co.plus

lemma bnorm :
    congruent (ba0 *₃ b10) 1 ∧
    congruent (ba0 *₃ b11 +₃ ba1 *₃ b10 +₃ bc1 *₃ q0) 0 ∧
    congruent (ba0 *₃ b12 +₃ ba1 *₃ b11 +₃ ba2 *₃ b10 +₃ bc1 *₃ q1 +₃ bc2 *₃ q0) 0 ∧
    congruent (ba0 *₃ b13 +₃ ba1 *₃ b12 +₃ ba2 *₃ b11 +₃ ba3 *₃ b10 +₃ bc1 *₃ q2 +₃ bc2 *₃ q1 +₃ bc3 *₃ q0) 0 ∧
    congruent (ba0 *₃ b14 +₃ ba1 *₃ b13 +₃ ba2 *₃ b12 +₃ ba3 *₃ b11 +₃ ba4 *₃ b10 +₃ bc1 *₃ q3 +₃ bc2 *₃ q2 +₃ bc3 *₃ q1) 0 ∧
    congruent (ba0 *₃ b15 +₃ ba1 *₃ b14 +₃ ba2 *₃ b13 +₃ ba3 *₃ b12 +₃ ba4 *₃ b11 +₃ bc1 *₃ q4 +₃ bc2 *₃ q3 +₃ bc3 *₃ q2) 0 ∧
    congruent (ba1 *₃ b15 +₃ ba2 *₃ b14 +₃ ba3 *₃ b13 +₃ ba4 *₃ b12 +₃ bc1 *₃ q5 +₃ bc2 *₃ q4 +₃ bc3 *₃ q3) 0 ∧
    congruent (ba2 *₃ b15 +₃ ba3 *₃ b14 +₃ ba4 *₃ b13 +₃ bc1 *₃ q6 +₃ bc2 *₃ q5 +₃ bc3 *₃ q4) 0 ∧
    congruent (ba3 *₃ b15 +₃ ba4 *₃ b14 +₃ bc2 *₃ q6 +₃ bc3 *₃ q5) 0 ∧
    congruent (ba4 *₃ b15 +₃ bc3 *₃ q6) 0 := by
  unfold congruent
  decide +kernel

def lead (v x y : F) :=
    atV v b10*x^0*y^5+
    atV v b11*x^1*y^4+
    atV v b12*x^2*y^3+
    atV v b13*x^3*y^2+
    atV v b14*x^4*y^1+
    atV v b15*x^5*y^0
def second (v x y : F) :=
    atV v b20*x^0*y^6+
    atV v b21*x^1*y^5+
    atV v b22*x^2*y^4+
    atV v b23*x^3*y^3+
    atV v b24*x^4*y^2+
    atV v b25*x^5*y^1+
    atV v b26*x^6*y^0
def third (v x y : F) :=
    atV v b30*x^0*y^6+
    atV v b31*x^1*y^5+
    atV v b32*x^2*y^4+
    atV v b33*x^3*y^3+
    atV v b34*x^4*y^2+
    atV v b35*x^5*y^1+
    atV v b36*x^6*y^0
def comb (v x y : F) :=
    atV v q0*x^0*y^6+
    atV v q1*x^1*y^5+
    atV v q2*x^2*y^4+
    atV v q3*x^3*y^3+
    atV v q4*x^4*y^2+
    atV v q5*x^5*y^1+
    atV v q6*x^6*y^0

set_option maxHeartbeats 1200000 in
lemma bfail (hr : relation v) (h : lead v x y=0) (g : comb v x y=0) : y=0 := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := bnorm
  have h0 := checked (v:=v) e0
  have h1 := checked (v:=v) e1
  have h2 := checked (v:=v) e2
  have h3 := checked (v:=v) e3
  have h4 := checked (v:=v) e4
  have h5 := checked (v:=v) e5
  have h6 := checked (v:=v) e6
  have h7 := checked (v:=v) e7
  have h8 := checked (v:=v) e8
  have h9 := checked (v:=v) e9
  simp only [at_plus,at_times v hr,Int.cast_one,Int.cast_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  unfold lead at h
  unfold comb at g
  apply eq_zero_of_pow_eq_zero (n:=9)
  linear_combination (atV v ba0*x^0*y^4+
    atV v ba1*x^1*y^3+
    atV v ba2*x^2*y^2+
    atV v ba3*x^3*y^1+
    atV v ba4*x^4*y^0)*h+
    (atV v bc1*x*y^2+atV v bc2*x^2*y+atV v bc3*x^3)*g-
    x^0*y^9*h0-
    x^1*y^8*h1-
    x^2*y^7*h2-
    x^3*y^6*h3-
    x^4*y^5*h4-
    x^5*y^4*h5-
    x^6*y^3*h6-
    x^7*y^2*h7-
    x^8*y^1*h8-
    x^9*y^0*h9

lemma kernelB (hr : relation v) (h : lead v x y=0)
    (he : second v x y*atV v b38=third v x y*atV v b28) :
    x=0 ∧ y=0 := by
  have hg : comb v x y=0 := by
    simp only [comb,q0,q1,q2,q3,q4,q5,q6,at_minor hr]
    unfold second third at he
    linear_combination he
  have hy := bfail hr h hg
  have hx : atV v b15*x^5=0 := by simpa [lead,hy] using h
  exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left (units hr).2.2.2.2),hy⟩

end MF01.Hermite19.Jets.Cubic.Last
