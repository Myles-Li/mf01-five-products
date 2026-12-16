import NLA.MF01.JetAxialNormal19

open Polynomial
namespace MF01.JetRadix.Axial

/-! The degree-five outer rows are exactly proportional before
    reduction. The two projected inner columns have unit determinant. -/

def quintic {R : Type*} [CommRing R] (z a : R) :=
  (-338829120:R)*(19*z)*z^4+a*((-235417964332320)*z^4-
    16317594125272440000*z^3*a+605799889182521683650000*z^2*a^2+
    72600153209208359695898437500*z*a^3+1552082375383060917758764746093750*a^4)

def fifth (k : ℤ) : Terms :=
  [(⟨0,5,0,0⟩,k*1552082375383060917758764746093750),
   (⟨0,4,0,1⟩,k*72600153209208359695898437500),
   (⟨0,3,0,2⟩,k*605799889182521683650000),
   (⟨0,2,0,3⟩,k*(-16317594125272440000)),
   (⟨0,1,0,4⟩,k*(-235417964332320)),
   (⟨0,0,0,5⟩,k*(-6437753280))]

def firstFour (l r : ℤ) : Seq :=
  [[],[(⟨0,1,0,0⟩,l)],[],[(⟨0,0,0,3⟩,r)]]

structure Tail (x : Select) (k l r : ℤ) : Prop where
  valid : JetRadix.valid true 9 (x az)
  entries : ∀ i : Fin 9, (x az).getD i.val []=if i.val=5 then fifth k else []
  other : x qb=firstFour l r

set_option maxRecDepth 12000

lemma tail1 : Tail Tables.r17 16 16464000 8220835840 := by
  constructor <;> try unfold JetRadix.valid
  all_goals decide +kernel
lemma tail2 : Tail Tables.r21 (-12) (-4116000) (-9248440320) := by
  constructor <;> try unfold JetRadix.valid
  all_goals decide +kernel
lemma tail3 : Tail Tables.r25 5 3087000 4771020800 := by
  constructor <;> try unfold JetRadix.valid
  all_goals decide +kernel

variable {R : Type*} [CommRing R] (z a b u v : R)

lemma outer_value {x : Select} {k l r : ℤ}
    (h : EvenNegligible z a 8) (ht : Tail x k l r) :
    (outer z a u x).coeff 0=(k:R)*quintic z a*u := by
  rw [outer,coeff_mul_C,JetRadix.sum,Finset.sum_range_succ]
  have hh : apply z a 0 (x az) 9=0 :=
    eval_zero (h.kills z a) (by decide : 8<9) (valid_get ht.valid (by decide))
  rw [hh,add_zero,Finset.sum_eq_single_of_mem 5 (show 5∈Finset.range 9 by decide)]
  · have he := ht.entries ⟨5,by decide⟩
    change (x az).getD 5 []=if (5:ℕ)=5 then _ else _ at he
    rw [JetRadix.apply,he,if_pos rfl]
    norm_num [fifth,JetRadix.eval,JetRadix.val,coeff_add,coeff_monomial,coeff_zero_eq_eval_zero,quintic]
    ring
  intro i hi hn
  have he := ht.entries ⟨i,Finset.mem_range.mp hi⟩
  change (x az).getD i []=if i=5 then _ else _ at he
  rw [JetRadix.apply,he,if_neg hn,JetRadix.eval]

lemma joint_value {x : Select} {k l r : ℤ}
    (h : EvenNegligible z a 8) (ht : Tail x k l r) :
    (joint z a b u v x).coeff 0=(k:R)*quintic z a*u+((l:R)*b+(r:R)*z^57)*v := by
  have hz : EvenNegligible (0:R) 0 8 := by
    refine ⟨fun i j _ hj => ?_,by norm_num⟩
    rw [zero_pow hj.ne',mul_zero]
  rw [joint,coeff_sub,coeff_add,outer_value _ _ _ h ht,outer_value _ _ _ hz ht,inner,ht.other]
  norm_num [firstFour,JetRadix.sum,Finset.sum_range_succ,JetRadix.apply,List.getD,
    JetRadix.eval,JetRadix.val,coeff_add,coeff_monomial,coeff_zero_eq_eval_zero,quintic,coeff_mul_C]
  ring

lemma annihilate (hu : u*(az.d:R)=1) (hv : v*(qb.d:R)=1)
    (hG : IsUnit (22900899840:R)) (h16 : IsUnit (16:R))
    (h : EvenNegligible z a 8)
    (e1 : (joint z a b u v Tables.r17).coeff 0=0)
    (e2 : (joint z a b u v Tables.r21).coeff 0=0)
    (e3 : (joint z a b u v Tables.r25).coeff 0=0) :
    b=0 ∧ z^57=0 ∧ quintic z a=0 := by
  rw [joint_value _ _ _ _ _ h tail1] at e1
  rw [joint_value _ _ _ _ _ h tail2] at e2
  rw [joint_value _ _ _ _ _ h tail3] at e3
  norm_num only [Int.cast_neg,Int.cast_ofNat] at e1 e2 e3
  change v*((32928000:ℤ):R)=1 at hv
  rw [Int.cast_ofNat] at hv
  have ht : (22900899840:R)*(z^57*v)=0 := by linear_combination -2*e1+4*e2+16*e3
  have hq := hG.mul_right_eq_zero.mp ht
  have hz : z^57=0 := by linear_combination 32928000*hq-z^57*hv
  have hb : b=0 := by linear_combination 3*e1+4*e2+12331253760*hq-b*hv
  have hf : (16:R)*(quintic z a*u)=0 := by
    rw [hb,hz] at e1
    linear_combination e1
  have he := h16.mul_right_eq_zero.mp hf
  refine ⟨hb,hz,?_⟩
  linear_combination (az.d:R)*he-quintic z a*hu

end MF01.JetRadix.Axial
