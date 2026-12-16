import NLA.MF01.EndpointJet7
import NLA.MF01.Gradient7

open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Point)
def base : Point ℤ := ⟨0,3,6,3,0⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private lemma point_eq {x y : Point ℤ}
    (h : x.y=y.y ∧ x.z=y.z ∧ x.w=y.w ∧ x.a=y.a ∧ x.b=y.b) : x=y := by
  cases x;cases y
  rwa [Point.mk.injEq]

lemma der9 : reduce7 (gradient base E9)=⟨0,6,2,0,5⟩ := point_eq (by decide +kernel)
lemma der17 : reduce7 (gradient base E17)=⟨0,3,1,0,3⟩ := point_eq (by decide +kernel)
lemma der18 : reduce7 (gradient base E18)=⟨4,0,1,1,6⟩ := point_eq (by decide +kernel)
lemma der19 : reduce7 (gradient base E19)=⟨5,0,0,0,0⟩ := point_eq (by decide +kernel)
lemma start9 : headTerms alongZ 0 E9=[(⟨0,7,1,0,0⟩,1),(⟨0,0,1,0,0⟩,6),(⟨0,9,0,0,0⟩,4),(⟨0,2,0,0,0⟩,3),(⟨0,1,0,0,1⟩,4)] := by decide +kernel
lemma start17 : headTerms alongZ 0 E17=[(⟨0,7,1,0,0⟩,5),(⟨0,9,0,0,0⟩,6),(⟨0,1,0,0,1⟩,1)] := by decide +kernel
lemma start18 : headTerms alongZ 0 E18=[(⟨0,7,0,1,0⟩,5),(⟨0,8,1,0,0⟩,4),(⟨0,10,0,0,0⟩,3),(⟨0,0,1,0,1⟩,1)] := by decide +kernel

variable {R : Type*} [CommRing R] [IsLocalRing R] [CharP (ResidueField R) 7]
local notation "π" => residue R

lemma recover {t a b c q : R} (ht : π t=0) (ha : π a=3)
    (he : Eqs ⟨t,a,b,c,q⟩) : π b=6 ∧ π c=3 ∧ π q=0 := by
  obtain ⟨f,g,h,_⟩ := he
  have hi := congrArg π f
  have hj := congrArg π g
  have hk := congrArg π h
  rw [reduce_first ht,start9,ha,map_zero] at hi
  rw [reduce_first ht,start17,ha,map_zero] at hj
  rw [reduce_first ht,start18,ha,map_zero] at hk
  simp only [eval,val,pow_one,pow_zero,one_mul,mul_one,Int.cast_one,Int.cast_ofNat,add_zero] at hi hj hk
  have h7 : (7:ResidueField R)=0 := by exact_mod_cast CharP.cast_eq_zero _ 7
  have e1 : 2*π b+5*π q=12 := by
    linear_combination hi-(313*π b+π q+11253)*h7
  have e2 : π b+3*π q=6 := by
    linear_combination hj-(1562*π b+16872)*h7
  have hq : π q=0 := by linear_combination 2*e2-e1
  have hb : π b=6 := by linear_combination e2-3*hq
  refine ⟨hb,?_,hq⟩
  rw [hb,hq] at hk
  linear_combination hk-(1562*π c+47802)*h7

end MF01.Whole7.PureChart
