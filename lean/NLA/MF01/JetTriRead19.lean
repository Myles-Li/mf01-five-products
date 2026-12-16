import NLA.MF01.JetTriInt19

open Polynomial
namespace MF01.JetRadix.Tri.Even
open Co

def term (p : ℤ) (i j : ℕ) : Terms :=
  if p=0 then [] else [(⟨0,i,0,j⟩,p)]

def outerList (p : ℕ → ℤ) : Seq :=
  [[],[],[],
    term (p 3) 3 0++term (p 2) 2 1++term (p 1) 1 2++term (p 0) 0 3,
    [],
    term (p 9) 5 0++term (p 8) 4 1++term (p 7) 3 2++term (p 6) 2 3++
      term (p 5) 1 4++term (p 4) 0 5]

def innerList (p : ℕ → ℤ) : Seq :=
  [[],term (p 10) 1 0++term (p 11) 0 1]

structure FitsPacket (e : Packet) (x : Select) : Prop where
  az0 : (x az).c=outerList (fun i => (e i).c)
  az1 : (x az).x=outerList (fun i => (e i).x)
  az2 : (x az).y=outerList (fun i => (e i).y)
  qb0 : (x qb).c=innerList (fun i => (e i).c)
  qb1 : (x qb).x=innerList (fun i => (e i).x)
  qb2 : (x qb).y=innerList (fun i => (e i).y)

variable {R : Type*} [CommRing R] (z a b v u w : R)

lemma term_eval (p : ℤ) (i j : ℕ) :
    JetRadix.eval z a 0 (term p i j)=C (z^j*a^i*(p:R)) := by
  by_cases he : p=0
  · simp [term,he,JetRadix.eval]
  simp only [term,if_neg he,JetRadix.eval,JetRadix.val,pow_zero,mul_one,monomial_zero_left,add_zero]

def readOuter (p : ℕ → ℤ) :=
  z^3*p 0+z^2*a*p 1+z*a^2*p 2+a^3*p 3+
    z^5*p 4+z^4*a*p 5+z^3*a^2*p 6+z^2*a^3*p 7+z*a^4*p 8+a^5*p 9

lemma read_outer (p : ℕ → ℤ) :
    sum z a 0 5 (outerList p)=C (readOuter z a p) := by
  simp only [JetRadix.sum,Finset.sum_range_succ,Finset.sum_range_zero,JetRadix.apply]
  simp [outerList,List.getD,eval_append,term_eval,JetRadix.eval,readOuter]
  ring

lemma read_inner (p : ℕ → ℤ) :
    sum (z^19) b 0 1 (innerList p)=C ((p 10:R)*b+(p 11:R)*z^19) := by
  simp only [JetRadix.sum,Finset.sum_range_succ,Finset.sum_range_zero,JetRadix.apply]
  simp [innerList,List.getD,eval_append,term_eval,JetRadix.eval]
  ring

set_option maxHeartbeats 600000 in
lemma outer_at {e : Packet} {x : Select} (h : FitsPacket e x) :
    (outer z a v u x).coeff 0=(cubic z a v e+quintic z a v e)*u := by
  simp only [outer,total,value,lift,h.az0,h.az1,h.az2,read_outer,← map_pow,coeff_mul_C,
    coeff_add,coeff_C_zero,readOuter,cubic,quintic,atV]
  ring

lemma inner_at {e : Packet} {x : Select} (h : FitsPacket e x) :
    (inner z b v w x).coeff 0=(atV v (e 10)*b+atV v (e 11)*z^19)*w := by
  simp only [inner,total,value,lift,h.qb0,h.qb1,h.qb2,read_inner,← map_pow,coeff_mul_C,
    coeff_add,coeff_C_zero,atV]
  ring

lemma read_packet {e : Packet} {x : Select} (h : FitsPacket e x) :
    (joint z a b v u w x).coeff 0=action z a b v u w e := by
  rw [joint,coeff_sub,coeff_add,outer_at _ _ _ _ h,inner_at _ _ _ _ h,
    outer_at _ _ _ _ h,action]
  simp [cubic,quintic]

end MF01.JetRadix.Tri.Even
