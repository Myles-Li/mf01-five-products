import NLA.MF01.ContactPair
import NLA.MF01.ContactMixed

/-! The product of the two mixed minors is invertible on the
quadratic locus. The tables for B and Q are those of Strong. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Pair.Strong
open Single CrossLift Digits13 Digits13.Form Mixed
variable {F : Type*} [Field F] [CharP F 13] {t : F}
local notation "ι" => (algebraMap F[X] (FractionRing F[X]))
local instance : CharP (FractionRing F[X]) 13 :=
  CharP.of_ringHom_of_ne_zero ((ι).comp C) 13 (by decide)

def sextic : Tables := [[],[[12,11,12]],[[5,8,3]],[[3,1,10]],[[10,8,1]],[[8,11]],[[1]]]

def cross2 (p q : Tables) := m.col p 6*m.col q 5-m.col p 5*m.col q 6

def aux : Form := table [[4,4,10,6,4,9,5,3,8,9,12,12,2,3,2,5,4,8,6,6,8,9]]

theorem product : test ⟨80,52,3⟩ 156
    ((12+3*X₁)*(cross2 m.k sextic*cross2 sextic m.q)+aux*f-1)=true := by decide +kernel

theorem read_sextic (t : F) : poly t 0 sextic=base t := by
  have hh : Single.Check (stk sextic) (X₃*(X₃-1)^3*(X₃-(X₁+1))^2) :=
    ⟨⟨32,3,1⟩,21,by decide +kernel⟩
  have he := hh.eq (ι (C t)) (ι (C 0)) (ι X)
  apply IsFractionRing.injective F[X] (FractionRing F[X])
  rw [eval_stk] at he
  rw [he]
  simp only [base,map_mul,map_sub,map_add,map_one,map_pow,
    ev_mul,ev_sub,ev_pow,ev_X₁,ev_X₃,ev_one,ev_add]

lemma read_cross (t : F) (p q : Tables) :
    ev t 0 0 (cross2 p q)=minor (poly t 0 m.b) (poly t 0 p) (poly t 0 q) := by
  simp only [cross2,ev_sub,ev_mul,Model.col_read,Mixed.minor]

theorem nonzero (ht : t^2-2*t+7=0) :
    minor (poly t 0 m.b) (poly t 0 m.k) (base t)*
    minor (poly t 0 m.b) (base t) (poly t 0 m.q)≠0 := by
  have hf : ev t 0 0 f=0 := by
    rw [f,ev_add,ev_sub,ev_pow,ev_X₁,ev_mul,ev_X₁,ev_num,ev_num,ht]
  intro hh
  have he := Form.same t 0 0 product
  rw [ev_add,ev_mul,ev_mul,read_cross,read_cross,read_sextic,
    hh,mul_zero,ev_mul,hf,mul_zero,zero_add,ev_one] at he
  exact zero_ne_one he

end MF01.LastGate.ContactLift.Pair.Strong
