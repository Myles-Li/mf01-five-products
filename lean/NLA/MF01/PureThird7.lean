import NLA.MF01.PureEndpoint7

open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Mon Point)
def alongZ : Mon := ⟨1,0,0,0,0⟩

variable {R : Type*} [CommRing R] [IsLocalRing R] [CharP (ResidueField R) 7]
local notation "π" => residue R

lemma reduce_first {z : R} (hz : π z=0) (a b c h : R) (f : Terms) :
    π (eval ⟨z,a,b,c,h⟩ f) =
      eval ⟨0,π a,π b,π c,π h⟩ (headTerms alongZ 0 f) := by
  rw [← eval_send,show send π ⟨z,a,b,c,h⟩=⟨0,π a,π b,π c,π h⟩ by simp [send,hz]]
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [headTerms,eval,ih]
    simp only [alongZ,cost,one_mul,zero_mul,add_zero]
    by_cases he : t.1.y=0
    · rw [if_pos he,eval,mod7_cast]
    · rw [if_neg he]
      simp only [val,zero_pow he,zero_mul,zero_add]

def R18 := second (Zrow F18)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
lemma R18rem : rem Z3 (rem ZC R18)=[] := by decide +kernel
lemma R18head : headTerms alongZ 0 (quo ZC R18)=[(⟨0,7,0,0,0⟩,5)] := by decide +kernel

lemma third_division {z a b c h : R} (hz : π z=0) (ha : π a=3)
    (h18 : eval ⟨z,a,b,c,h⟩ R18=0) : z^3 ∣ z*c := by
  have e : π (eval ⟨z,a,b,c,h⟩ (quo ZC R18))=1 := by
    rw [reduce_first hz,R18head,ha]
    simp only [val,eval,pow_zero,one_mul,mul_one,Int.cast_ofNat,add_zero]
    have h7 : (7:ResidueField R)=0 := by exact_mod_cast CharP.cast_eq_zero _ 7
    linear_combination 1562*h7
  have hu := (residue_ne_zero_iff_isUnit _).mp (e.symm ▸ one_ne_zero)
  obtain ⟨q,hq⟩ := hu.exists_right_inv
  rw [pivot _ ZC R18,pivot_last _ R18rem] at h18
  rw [show val (⟨z,a,b,c,h⟩ : Point R) ZC=z*c by simp [val,ZC],
    show val (⟨z,a,b,c,h⟩ : Point R) Z3=z^3 by simp [val,Z3]] at h18
  refine ⟨-(eval ⟨z,a,b,c,h⟩ (quo Z3 (rem ZC R18)))*q,?_⟩
  linear_combination q*h18 - z*c*hq

end MF01.Whole7.PureChart
