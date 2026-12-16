import NLA.MF01.JetTriSquareSupport19

open Polynomial
namespace MF01.JetRadix.Tri.Square
open Hermite19.Jets.Cubic

set_option maxRecDepth 16000

def block : ℤ := 2146716099877033025154071923580760742294326617187500000000000000000000

lemma den : system.d=560*block := by decide +kernel

lemma origin_tags :
    system.m.c.getD 0 []=[
      (⟨4,0,0,0⟩,-1309*block),(⟨3,0,0,0⟩,-616*block),(⟨2,0,0,0⟩,-56*block),
      (⟨1,0,0,0⟩,1120*block),(⟨0,0,0,0⟩,560*block)] ∧
    system.m.x.getD 0 []=[
      (⟨4,0,0,0⟩,-264*block),(⟨3,0,0,0⟩,-224*block),(⟨2,0,0,0⟩,-224*block)] ∧
    system.m.y.getD 0 []=[
      (⟨4,0,0,0⟩,40*block),(⟨3,0,0,0⟩,32*block),(⟨2,0,0,0⟩,32*block)] := by
  decide +kernel

variable {R : Type*} [CommRing R] (z a b v u : R)

noncomputable def output (p : Tri Seq) := total z a b v 19 p*C u

lemma initial {r : R} (hv : relation v) (hu : u*(system.d:R)=1)
    (hr : 140*r=4*v^2-28*v-77) (h35 : (35:R)≠0) [NoZeroDivisors R] :
    output 0 0 0 v u system.m=(1+X+C r*X^2)^2 := by
  have hr2 : 560*r^2=40*v^2-264*v-1309 := by
    apply mul_left_cancel₀ h35
    unfold relation at hv
    linear_combination (140*r+4*v^2-28*v-77)*hr+(16*v-224)*hv
  rw [den] at hu
  have hu' := congrArg (C (R:=R)) hu
  have hr' := congrArg (C (R:=R)) hr
  have hr2' := congrArg (C (R:=R)) hr2
  simp only [Int.cast_mul,Int.cast_ofNat,map_mul,map_sub,map_pow,map_ofNat,map_one]
    at hu' hr' hr2'
  obtain ⟨hc,hx,hy⟩ := support.2.1
  obtain ⟨c,x,y⟩ := origin_tags
  simp only [output,total,value,lift,origin hc,origin hx,origin hy,JetRadix.apply,
    c,x,y,JetRadix.eval,JetRadix.val,← C_mul_X_pow_eq_monomial,pow_zero,mul_one,one_mul,add_zero,
    Int.cast_mul,Int.cast_neg,Int.cast_ofNat,map_mul,map_ofNat,map_neg]
  linear_combination (1+X+C r*X^2)^2*hu'-
    8*C (block:R)*C u*(X^2+X^3)*hr'-C (block:R)*C u*X^4*hr2'

lemma bounds (hu : u*(system.d:R)=1) :
    (output z a b v u system.m).natDegree≤4 ∧ (output z a b v u system.s).natDegree≤16 ∧
    (output z a b v u system.b).natDegree≤8 ∧
    (output z a b v u system.m).coeff 0=1 ∧ (output z a b v u system.m).coeff 1=2 ∧
    (output z a b v u system.s).coeff 0=1 ∧ (output z a b v u system.b).coeff 0=1 := by
  obtain ⟨_,_,_,_,_,_,_,hs,hb⟩ := support
  obtain ⟨dm,m0⟩ := out_norm z a b v hu fixed.1
  obtain ⟨ds,s0⟩ := out_norm z a b v hu hs
  obtain ⟨db,b0⟩ := out_norm z a b v hu hb
  have he := (System.total_norm z a b v fixed.2).2
  refine ⟨dm,ds,db,m0,?_,s0,b0⟩
  rw [output,coeff_mul_C,he,Int.cast_mul,Int.cast_ofNat,mul_assoc,mul_comm (system.d:R),hu,mul_one]

lemma mapped {S : Type*} [CommRing S] (f : R →+* S) (p : Tri Seq) :
    (output z a b v u p).map f=output (f z) (f a) (f b) (f v) (f u) p := by
  rw [output,Polynomial.map_mul,total_map,map_C,output]

end MF01.JetRadix.Tri.Square
