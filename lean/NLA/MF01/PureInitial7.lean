import NLA.MF01.PureWeights7
import NLA.MF01.TwoCases7

open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Point Mon)
def W : Mon := ⟨1,1,1,1,6⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

lemma initial9 : support W 7 F9=true ∧
    headTerms W 7 F9=[(⟨0,1,0,0,1⟩,4)] := by decide +kernel

lemma initial17 : support W 7 F17=true ∧
    headTerms W 7 F17=[(⟨0,1,0,0,1⟩,1)] := by decide +kernel

lemma initial18 : support W 7 F18=true ∧
    headTerms W 7 F18=[(⟨0,0,7,0,0⟩,4),(⟨0,0,1,0,1⟩,1)] := by decide +kernel

lemma initial19 : support W 7 F19=true ∧
    headTerms W 7 F19=[(⟨0,7,0,0,0⟩,4),(⟨7,0,0,0,0⟩,2),(⟨0,0,0,1,1⟩,1)] := by decide +kernel

lemma initial21 : support W 7 F21=true ∧
    headTerms W 7 F21=[(⟨0,0,0,7,0⟩,1),(⟨0,1,0,0,1⟩,4)] := by decide +kernel

lemma initial25 : support W 7 F25=true ∧
    headTerms W 7 F25=[(⟨0,0,0,7,0⟩,6),(⟨0,1,0,0,1⟩,5)] := by decide +kernel

lemma supported : All (fun f => support W 7 f=true) :=
  ⟨initial9.1,initial17.1,initial18.1,initial19.1,initial21.1,initial25.1⟩

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R] [CharP (ResidueField R) 7]
local notation "π" => residue R

lemma initial {k z a b c h : R} (hk : π k=0) (hn : k≠0)
    (he : All (fun f => eval (mulW W k ⟨z,a,b,c,h⟩) f=0)) :
    π a=3*π z ∧ π c=0 ∧ π b*(π h+4*(π b)^6)=0 ∧ π a*π h=0 := by
  obtain ⟨_,f,g,l,m,_⟩ := he
  let x : Point R := ⟨z,a,b,c,h⟩
  have hf := head_zero W 7 x initial17.1 hk hn f
  have hg := head_zero W 7 x initial18.1 hk hn g
  have hl := head_zero W 7 x initial19.1 hk hn l
  have hm := head_zero W 7 x initial21.1 hk hn m
  rw [initial17.2] at hf
  rw [initial18.2] at hg
  rw [initial19.2] at hl
  rw [initial21.2] at hm
  simp only [eval,val,x,send,pow_zero,pow_one,one_mul,mul_one,add_zero,Int.cast_one,Int.cast_ofNat] at hf hg hl hm
  have hc : π c=0 := by
    apply IsReduced.eq_zero
    refine ⟨7,?_⟩
    linear_combination hm-4*hf
  refine ⟨?_,hc,?_,hf⟩
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    apply frobenius_inj (ResidueField R) 7
    rw [map_mul,map_ofNat,frobenius_def,frobenius_def]
    have h7 : (7:ResidueField R)=0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField R) 7
    rw [hc] at hl
    linear_combination 2*hl-((π a)^7+(π z)^7)*h7
  · linear_combination hg

end MF01.Whole7.PureChart
