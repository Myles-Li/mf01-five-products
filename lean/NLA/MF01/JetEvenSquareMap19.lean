import NLA.MF01.JetEvenSquareProof19
import NLA.MF01.JetSquareTransfer19

open Polynomial
namespace MF01.JetRadix.Bucket.EvenSquare

set_option maxRecDepth 22000

lemma shape : data.m.getD 0 [] =
    [(⟨4,0,0,0⟩,data.d),(⟨2,0,0,0⟩,2*data.d),(⟨0,0,0,0⟩,data.d)] := by decide +kernel

lemma fixed_power : onlyConstants data.r17=true := by decide +kernel

variable {R T : Type*} [CommRing R] [CommRing T] (z a b t : R)

lemma out_map (f : R →+* T) (xs : Seq) :
    (out z a b xs t).map f=out (f z) (f a) (f b) xs (f t) := by
  rw [out,Polynomial.map_mul,JetRadix.sum_map,map_C,out]

lemma origin_m (ht : t*(data.d:R)=1) :
    out (0:R) 0 0 data.m t=(1+X^2)^2 := by
  have h0 := accepted.2.1
  change valid false 27 data.m at h0
  rw [out,origin h0,JetRadix.apply,shape]
  have hh := congrArg (C (R:=R)) ht
  rw [map_mul,map_one] at hh
  simp only [JetRadix.eval,JetRadix.val,← C_mul_X_pow_eq_monomial,pow_zero,mul_one,
    one_mul,Int.cast_mul,Int.cast_ofNat,map_mul,map_ofNat,add_zero]
  linear_combination (1+X^2)^2*hh

lemma data_bounds (ht : t*(data.d:R)=1) :
    (out z a b data.m t).natDegree ≤ 4 ∧
    (out z a b data.s t).natDegree ≤ 16 ∧
    (out z a b data.b t).natDegree ≤ 8 ∧
    (out z a b data.m t).coeff 0=1 ∧ (out z a b data.m t).coeff 2=2 ∧
    (out z a b data.s t).coeff 0=1 ∧ (out z a b data.b t).coeff 0=1 := by
  obtain ⟨_,_,_,_,_,_,_,hs,hb⟩ := accepted
  have hm := out_normal z a b t (p:=system) (d:=27) (n:=4) (f:=data.m) ht first.1
  have hS := out_normal z a b t (p:=system) (d:=27) (n:=16) (f:=data.s) ht hs
  have hB := out_normal z a b t (p:=system) (d:=27) (n:=8) (f:=data.b) ht hb
  refine ⟨hm.1,hS.1,hB.1,hm.2,?_,hS.2,hB.2⟩
  rw [out,coeff_mul_C,linear,mul_assoc,mul_comm (data.d:R),ht,mul_one]

noncomputable def entry (xs : Seq) := (JetRadix.sum z a b 27 xs).coeff 0

lemma out_rows (ht : t*(data.d:R)=1) (hv : Negligible z a b 27) :
    Rows 1 (original z a b (out z a b data.m t))
      (out z a b data.s t) (out z a b data.b t) (out z a b data.l t)
      (C (entry z a b data.r17*t)*X^19)
      (entry z a b data.r21*t) (entry z a b data.r25*t) := by
  have hh := (normalized z a b ht hv).2.2.2
  have he : JetRadix.sum z a b 27 data.r17=C (entry z a b data.r17) :=
    sum_const z a b 27 fixed_power
  rw [he,mul_right_comm (C _),← map_mul] at hh
  exact hh

end MF01.JetRadix.Bucket.EvenSquare
