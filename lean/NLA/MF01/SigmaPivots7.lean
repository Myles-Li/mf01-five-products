import NLA.MF01.SigmaDiv7

open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Mon Point)

def WA : Mon := ⟨1,0,2,3,0⟩
def WB : Mon := ⟨1,3,0,3,0⟩

variable {R : Type*} [CommRing R] {w a b c s : R}

lemma extract {x : Point R} {u : Mon} {f : Terms} {p q : R}
    (h : IsUnit (eval x (quo u f))) (he : eval x f=0) (hv : val x u=q)
    (hd : p∣eval x (rem u f)) : p∣q := by
  obtain ⟨v,hv'⟩ := h.exists_right_inv
  obtain ⟨l,hl⟩ := hd
  rw [pivot _ u f,hv,hl] at he
  exact ⟨-(l*v),by linear_combination v*he-q*hv'⟩

variable [IsLocalRing R] [CharP (ResidueField R) 7]
local notation "π" => residue R

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

lemma b_div (hw : π w=0) (hs : π s=0) (hb : π b=0)
    (h : eval ⟨w,w^3*a,b,w^3*c,s⟩ S18=0) : w^2∣b := by
  have h1 : headTerms outer 0 (quo mB S18)=[
    (⟨0,0,6,0,0⟩,4),(⟨0,0,0,0,0⟩,1)] := by decide +kernel
  have h2 : support WB 2 (rem mB S18)=true := by decide +kernel
  refine extract (u:=mB) ?_ h (by simp [val,mB]) ?_
  · rw [← residue_ne_zero_iff_isUnit,outer_reduce hw hs,h1,hb]
    simp [eval,val]
  · refine ⟨scaled WB 2 w ⟨1,a,b,c,s⟩ (rem mB S18),?_⟩
    rw [← factor_out _ _ _ _ h2]
    simp [mulW,WB]

lemma a_div (hw : π w=0) (hs : π s=0)
    (h : eval ⟨w,a,w^2*b,w^3*c,s⟩ S9=0) : w^5∣a := by
  have h1 : headTerms outer 0 (quo mA S9)=[(⟨0,0,0,0,0⟩,4)] := by decide +kernel
  have h2 : support WA 5 (rem mA S9)=true := by decide +kernel
  refine extract (u:=mA) ?_ h (by simp [val,mA]) ?_
  · rw [← residue_ne_zero_iff_isUnit,outer_reduce hw hs,h1]
    simpa [eval,val] using (Sat7.four_ne (K:=ResidueField R))
  · refine ⟨scaled WA 5 w ⟨1,a,b,c,s⟩ (rem mA S9),?_⟩
    rw [← factor_out _ _ _ _ h2]
    simp [mulW,WA]

end MF01.Whole7.PureChart
