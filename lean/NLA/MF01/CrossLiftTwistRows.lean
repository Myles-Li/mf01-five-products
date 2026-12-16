import NLA.MF01.CrossLiftTwistGap

open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [CommRing F] {z g f : F} {H A M B : F[X]}

namespace Weight

lemma terminal (v : Fˣ) (h : ThickRows z g f H A M B) :
    quad (twist v 8 B).coeff (twist v 6 M).coeff
      (packet (wtU v 1 z) (wtU v 19 g) (wtU v (-38) f)
        (twist v (-3) A) (twist v 6 M) (twist v 8 B))=(0,0) := by
  have hh := h.terminal
  rw [packet_w]
  simp only [quad,Prod.mk.injEq,coeff] at hh ⊢
  norm_num [mul,sub,twice,add]
  rw [hh.1,hh.2,zero,zero]
  exact ⟨rfl,rfl⟩

lemma eq_high (v : Fˣ) (h : ThickRows z g f H A M B) (i : ℕ) :
    (twist v 6 M).coeff i=(twist v 3 H^2).coeff i+
      2*wtU v 19 g*(twist v 3 H*twist v (-3) A).coeff (i+13) := by
  rw [sq,← prod,← prod,coeff,coeff,coeff,twice,mul,
    show (19+(3+ -3-↑(i+13)):ℤ)=6-i by omega,show (3+3:ℤ)=6 by decide,
    add,h.high,← sq]

lemma eq_mid (v : Fˣ) (h : ThickRows z g f H A M B) (i : ℕ) (hi : i<13) :
    2*(twist v 3 H*twist v (-3) A).coeff i=(C (1:F)).coeff i+
      wtU v 19 g*(wtU v (-38) f*(entire (wtU v 1 z)*twist v 6 M).coeff (i+13)-
        (twist v (-3) A^2).coeff (i+13)) := by
  rw [entire_w,sq,← prod,← prod,← prod,coeff,coeff,coeff,twice,mul,
    show (-38+(26+6-↑(i+13)):ℤ)= -3+ -3-↑(i+13) by omega,
    sub,mul,show (19+(-3+ -3-↑(i+13)):ℤ)=3+ -3-i by omega,h.mid i hi,← sq,← add]
  congr 1
  by_cases hi0 : i=0
  · rw [hi0,Nat.cast_zero,show (3+ -3-0:ℤ)=0 by decide,iden]
  rw [coeff_C,if_neg hi0,zero]

end Weight

theorem ThickRows.dilate (h : ThickRows z g f H A M B) (v : Fˣ) :
    ThickRows (wtU v 1 z) (wtU v 19 g) (wtU v (-38) f)
      (twist v 3 H) (twist v (-3) A) (twist v 6 M) (twist v 8 B) := by
  refine ⟨(v^(1:ℤ)).isUnit.mul h.unit,(v^(-38:ℤ)).isUnit.mul h.scale,
    by rw [Weight.pow,h.small,Weight.zero],Weight.deg _ _ _ _ h.degH,
    ?_,Weight.deg _ _ _ _ h.degA,Weight.deg _ _ _ _ h.degM,Weight.deg _ _ _ _ h.degB,
    ?_,Weight.eq_high v h,Weight.eq_mid v h,?_,?_,?_,Weight.terminal v h⟩
  · norm_num [Weight.coeff,h.topH,Weight.iden]
  · norm_num [Weight.coeff,h.topB,Weight.iden]
  · intro i hi
    rw [Weight.root_w,sq,← Weight.prod,Weight.coeff,Weight.coeff,← sq,h.root i hi]
    rfl
  · simp only [Weight.packet_w,h.first,Weight.zero]
  simp only [Weight.packet_w,h.second,Weight.zero]

end MF01.LastGate.CrossLift
