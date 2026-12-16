import NLA.MF01.PureFactors7

/-! In the endpoint chart the determinant of rows 9 and 17 is a
unit. Then the third coordinate can be extracted using row 18. -/
open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Mon Point)

def Hm : Mon := ⟨0,0,0,0,1⟩
def ZB : Mon := ⟨1,0,1,0,0⟩
def Z2 : Mon := ⟨2,0,0,0,0⟩
def ZC : Mon := ⟨1,0,0,1,0⟩
def Z3 : Mon := ⟨3,0,0,0,0⟩
def baseZ : Point ℤ := ⟨0,3,0,0,0⟩

variable {R : Type*} [CommRing R] [IsLocalRing R]
local notation "π" => residue R

lemma solve_pair {a b c d e f u v w : R} (h : π (a*e-d*b)≠0)
    (h1 : a*u+b*v+c*w=0) (h2 : d*u+e*v+f*w=0) : w ∣ u ∧ w ∣ v := by
  obtain ⟨q,hq⟩ := ((residue_ne_zero_iff_isUnit _).mp h).exists_right_inv
  constructor
  · refine ⟨q*(f*b-c*e),?_⟩
    linear_combination q*e*h1-q*b*h2-u*hq
  · refine ⟨q*(c*d-f*a),?_⟩
    linear_combination q*a*h2-q*d*h1-v*hq

omit [IsLocalRing R] in
lemma z_columns (z a b c h : R) (f : Terms)
    (ht : rem Z2 (rem ZB (rem Hm f))=[])
    (he : eval ⟨z,a,b,c,h⟩ f=0) :
    eval ⟨z,a,b,c,h⟩ (quo Hm f)*h+
    eval ⟨z,a,b,c,h⟩ (quo ZB (rem Hm f))*(z*b)+
    eval ⟨z,a,b,c,h⟩ (quo Z2 (rem ZB (rem Hm f)))*z^2=0 := by
  rw [pivot _ Hm f,pivot _ ZB (rem Hm f),pivot_last _ ht] at he
  simp only [val,Hm,ZB,Z2,pow_one,pow_zero,one_mul,mul_one] at he ⊢
  linear_combination he

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable [CharP (ResidueField R) 7] {z a b c h : R}

lemma first_divisions (hz : π z=0) (ha : π a=3) (hb : π b=0) (hc : π c=0) (hh : π h=0)
    (h9 : eval ⟨z,a,b,c,h⟩ (Zrow F9)=0)
    (h17 : eval ⟨z,a,b,c,h⟩ (Zrow F17)=0) :
    z^2 ∣ h ∧ z^2 ∣ z*b := by
  have hx : send π ⟨z,a,b,c,h⟩ = send (Int.castRingHom (ResidueField R)) baseZ := by
    simp [send,baseZ,hz,ha,hb,hc,hh]
  have e9 := z_columns z a b c h (Zrow F9) (by decide +kernel) h9
  have e17 := z_columns z a b c h (Zrow F17) (by decide +kernel) h17
  refine solve_pair ?_ e9 e17
  rw [map_sub,map_mul,map_mul,
    eval_res hx (quo Hm (Zrow F9)) 5 (by decide +kernel),
    eval_res hx (quo ZB (rem Hm (Zrow F9))) 2 (by decide +kernel),
    eval_res hx (quo Hm (Zrow F17)) 3 (by decide +kernel),
    eval_res hx (quo ZB (rem Hm (Zrow F17))) 1 (by decide +kernel)]
  norm_num

def second (f : Terms) : Terms :=
  f.map fun t => (⟨t.1.y+t.1.w+2*t.1.b,t.1.z,t.1.w,t.1.a,t.1.b⟩,t.2)

omit [IsLocalRing R] [CharP (ResidueField R) 7] in
lemma second_val (z a b c h : R) (f : Terms) :
    eval ⟨z,a,z*b,c,z^2*h⟩ f=eval ⟨z,a,b,c,h⟩ (second f) := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [show second (t::ts)=(⟨t.1.y+t.1.w+2*t.1.b,t.1.z,t.1.w,t.1.a,t.1.b⟩,t.2)::second ts from rfl,
      eval,eval,ih]
    simp only [val,pow_add,pow_mul,mul_pow];ring

end MF01.Whole7.PureChart
