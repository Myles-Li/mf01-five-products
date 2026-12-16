import NLA.MF01.SigmaCharts7
import NLA.MF01.SquareDiff7

/-! The reduced Jacobian in A, B, C is diagonal in both charts.
The possible seventh power of B has derivative zero. -/
open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Mon Point)
open JetDifference (First)

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

lemma outer9 (k : Bool) : headTerms outer 0 (L9 k)=[(mA,4)] := by
  cases k <;> decide +kernel

lemma outer19 (k : Bool) : headTerms outer 0 (L19 k)=[(mC,1)] := by
  cases k <;> decide +kernel

lemma outer18 (k : Bool) : headTerms outer 0 (L18 k)=
    if k then [(⟨0,0,7,0,0⟩,4),(mB,1)] else [(mB,1)] := by
  cases k <;> decide +kernel

def ds {F : Type*} [Field F] (a b c A B C : F) (m : Mon) :=
  (m.z*a^(m.z-1)*A*b^m.w+a^m.z*(m.w*b^(m.w-1)*B))*c^m.a+
  a^m.z*b^m.w*(m.a*c^(m.a-1)*C)

def slopes {F : Type*} [Field F] (a b c A B C : F) : Terms → F
  | [] => 0
  | t::ts => ds a b c A B C t.1*t.2 + slopes a b c A B C ts

variable {R : Type*} [CommRing R] [IsLocalRing R] [CharP (ResidueField R) 7]
local notation "π" => residue R
variable {a b c x y z w s d : R} {A B C : ResidueField R}

lemma outer_slope (hw : π w=0) (hs : π s=0) (hd : π d=0)
    (ha : First d x a A) (hb : First d y b B) (hc : First d z c C) (f : Terms) :
    First d (eval ⟨w,x,y,z,s⟩ f) (eval ⟨w,a,b,c,s⟩ f)
      (slopes (π a) (π b) (π c) A B C (headTerms outer 0 f)) := by
  induction f with
  | nil => exact First.const _ _
  | cons t ts ih =>
    let m := t.1
    have h := (((diff_pow hd ha m.z).mul (diff_pow hd hb m.w) hd).mul
      (diff_pow hd hc m.a) hd).smul (w^m.y*s^m.b*(t.2:R))
    have h' := h.add ih
    simp only [map_mul,map_pow,map_intCast,hw,hs] at h'
    rw [eval,eval,headTerms]
    convert h' using 1
    · unfold m val;ring
    · unfold m val;ring
    · unfold m
      simp only [outer,cost,one_mul,zero_mul,add_zero]
      by_cases hy : t.1.y=0
      · by_cases ht : t.1.b=0
        · simp only [hy,ht,add_zero,if_true,slopes,mod7_cast,ds,pow_zero];ring
        · simp only [hy,zero_add,if_neg ht,zero_pow ht,mul_zero,zero_mul,zero_add]
      · simp only [if_neg (by omega : ¬t.1.y+t.1.b=0),zero_pow hy,zero_mul,zero_add]

lemma outer_trivial {k : Bool} (hw : π w=0) (hs : π s=0) (hd : π d=0)
    (ha : First d x a A) (hb : First d y b B) (hc : First d z c C)
    (I : Ideal R) (hi : d∉I) (h : SEqs k ⟨w,x,y,z,s⟩)
    (h9 : eval ⟨w,a,b,c,s⟩ (L9 k)∈I)
    (h18 : eval ⟨w,a,b,c,s⟩ (L18 k)∈I)
    (h19 : eval ⟨w,a,b,c,s⟩ (L19 k)∈I) : A=0 ∧ B=0 ∧ C=0 := by
  have eq (f : Terms) (he : eval ⟨w,x,y,z,s⟩ f=0) (hf : eval ⟨w,a,b,c,s⟩ f∈I) :=
    (outer_slope hw hs hd ha hb hc f).zero_mod hi (by rw [he,zero_sub];exact I.neg_mem hf)
  have hf := eq _ h.1 h9
  have hg := eq _ h.2.2.1 h18
  have hh := eq _ h.2.2.2.1 h19
  rw [outer9] at hf
  rw [outer18] at hg
  rw [outer19] at hh
  have h7 : (7:ResidueField R)=0 := by exact_mod_cast CharP.cast_eq_zero _ 7
  have h4 : (4:ResidueField R)≠0 := Sat7.four_ne
  have hA : A*4=0 := by simpa [slopes,ds,mA] using hf
  exact ⟨(mul_eq_zero.mp hA).resolve_right h4,
    by cases k <;> simpa [slopes,ds,mB,h7] using hg,
    by simpa [slopes,ds,mC] using hh⟩

end MF01.Whole7.PureChart
