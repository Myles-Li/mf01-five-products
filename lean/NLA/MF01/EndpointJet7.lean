import NLA.MF01.UniSub7

/-! The explicit solution through order 21, with a nonzero residual
in row 21. The four implicit coordinates are T, B, C, Q. -/
namespace MF01.Whole7.PureChart
open Uni

def approx : Table :=
  ⟨[(⟨0,7,0,0,0⟩,2),(⟨0,8,0,0,0⟩,1),(⟨0,9,0,0,0⟩,6),(⟨0,10,0,0,0⟩,5),(⟨0,14,0,0,0⟩,3),(⟨0,16,0,0,0⟩,2),(⟨0,17,0,0,0⟩,4),(⟨0,18,0,0,0⟩,3),(⟨0,19,0,0,0⟩,3),(⟨0,20,0,0,0⟩,3),(⟨0,21,0,0,0⟩,1)],
   [(⟨0,0,0,0,0⟩,3),(⟨0,1,0,0,0⟩,1)],
   [(⟨0,0,0,0,0⟩,6),(⟨0,1,0,0,0⟩,4),(⟨0,2,0,0,0⟩,3),(⟨0,21,0,0,0⟩,2)],
   [(⟨0,0,0,0,0⟩,3),(⟨0,1,0,0,0⟩,3),(⟨0,2,0,0,0⟩,1),(⟨0,3,0,0,0⟩,4),(⟨0,7,0,0,0⟩,6),(⟨0,8,0,0,0⟩,3),(⟨0,9,0,0,0⟩,4),(⟨0,10,0,0,0⟩,1),(⟨0,14,0,0,0⟩,1),(⟨0,15,0,0,0⟩,4),(⟨0,16,0,0,0⟩,3),(⟨0,17,0,0,0⟩,6),(⟨0,21,0,0,0⟩,5)],
   [(⟨0,21,0,0,0⟩,2)]⟩

set_option maxRecDepth 22000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 12000

lemma approx9 : verified approx E9 [] 22 192=true := by decide +kernel
lemma approx17 : verified approx E17 [] 22 192=true := by decide +kernel
lemma approx18 : verified approx E18 [] 22 192=true := by decide +kernel
lemma approx19 : verified approx E19 [] 22 192=true := by decide +kernel
lemma approx21 : verified approx E21 [(⟨0,21,0,0,0⟩,1)] 22 192=true := by decide +kernel

variable {R : Type*} [CommRing R]

theorem approximation {r : R} (h7 : (7:R)=0) (hr : r^22=0) :
    let v := specialize approx r
    eval v E9=0 ∧ eval v E17=0 ∧ eval v E18=0 ∧ eval v E19=0 ∧ eval v E21=r^21 := by
  refine ⟨verified_sound h7 hr approx9,verified_sound h7 hr approx17,
    verified_sound h7 hr approx18,verified_sound h7 hr approx19,?_⟩
  rw [verified_sound h7 hr approx21]
  simp [eval,val,pt]

lemma approx_a (r : R) : (specialize approx r).z=3+r := by
  simp [specialize,approx,pt,eval,val]

lemma approx_q (r : R) : (specialize approx r).b=2*r^21 := by
  simp [specialize,approx,pt,eval,val,mul_comm]

end MF01.Whole7.PureChart
