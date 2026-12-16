import NLA.MF01.SquareBounds7
import NLA.MF01.SigmaIdeal7

open IsLocalRing
namespace MF01.Whole7.SigmaJet

variable {R : Type*} [CommRing R] [IsDomain R] [PreValuationRing R]
  [CharP (ResidueField R) 7]
local notation "π" => residue R

def Forces (k : Bool) (s w y : R) : Prop :=
  ∀ d, Adequate k s w d → Output k s w y (below d)

lemma no_three {s w y : R} (hw : w≠0) (hs0 : π s=0) (hw0 : π w=0)
    (hy : y^6=26) (h : Forces true s w y) : False := by
  have hn : π y≠0 := by
    intro hz
    have he := congrArg π hy
    rw [map_pow,hz,zero_pow (by decide : 6≠0),map_ofNat] at he
    exact (show (26:ResidueField R)≠0 by
      exact_mod_cast Square7.nz (R:=R) 26 (by decide)) he.symm
  obtain ⟨d,hd,divs⟩ := Truncated19.choose_common [w^46,s*w^4,s^9] (by simp)
  have e1 := divs (w^46) (by simp)
  have e2 := divs (s*w^4) (by simp)
  have e3 := divs (s^9) (by simp)
  obtain ⟨f,g,l⟩ := h d (adequate_three hs0 hw0 e1 e2 e3)
  obtain ⟨a,ha⟩ := e1
  obtain ⟨b,hb⟩ := e2
  obtain ⟨c,hc⟩ := e3
  have nd : d≠0 := by intro e;rw [e,zero_mul] at ha;exact pow_ne_zero _ hw ha
  simp only [result17,result21,result25,total,atomVal,pow_zero,pow_one,mul_one,one_mul,
    Int.cast_ofNat,add_zero,ha,hb,hc] at f g l
  have h17 : π (2*c*y)=0 := visible nd (by convert f using 1;ring)
  have h21 : π (5*a+3*b*y+2*c*y)=0 := visible nd (by convert g using 1;ring)
  have h25 : π (2*a+6*b*y+3*c*y)=0 := visible nd (by convert l using 1;ring)
  simp only [map_add,map_mul,map_ofNat] at h17 h21 h25
  have hc0 : π c=0 := by
    apply mul_right_cancel₀ hn
    apply mul_left_cancel₀ (show (2:ResidueField R)≠0 by
      exact_mod_cast Square7.nz (R:=R) 2 (by decide))
    linear_combination h17
  have h24 : (24:ResidueField R)≠0 := by exact_mod_cast Square7.nz (R:=R) 24 (by decide)
  rw [hc0] at h21 h25
  have ha0 : π a=0 := by
    apply mul_left_cancel₀ h24
    linear_combination 6*h21-3*h25
  have hb0 : π b=0 := by
    apply mul_right_cancel₀ hn
    apply mul_left_cancel₀ h24
    linear_combination 5*h25-2*h21
  have bad (r : R) (hr : π r=0) : d≠d*r := by
    intro he
    have hu := mul_left_cancel₀ nd ((mul_one d).trans he)
    rw [← hu,map_one] at hr
    exact one_ne_zero hr
  simp only [List.mem_cons,List.not_mem_nil,or_false,ha,hb,hc] at hd
  exact hd.elim (bad a ha0) (fun h' => h'.elim (bad b hb0) (bad c hc0))

end MF01.Whole7.SigmaJet
