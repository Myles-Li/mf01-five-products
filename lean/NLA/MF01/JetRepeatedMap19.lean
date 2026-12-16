import NLA.MF01.JetRepeatedProof19
import NLA.MF01.JetTransfer19

open Polynomial
namespace MF01.JetRadix.Bucket.Repeated

set_option maxRecDepth 12000

lemma shape : data.m.getD 0 [] =
    [(⟨4,0,0,0⟩,4194304),(⟨3,0,0,0⟩,33554432),(⟨2,0,0,0⟩,100663296),
      (⟨1,0,0,0⟩,134217728),(⟨0,0,0,0⟩,67108864)] := by decide +kernel

lemma fixed_power : onlyConstants data.r17=true := by decide +kernel

variable {R T : Type*} [CommRing R] [CommRing T] (z a b t : R)

lemma out_map (f : R →+* T) (xs : Seq) :
    (out z a b xs t).map f=out (f z) (f a) (f b) xs (f t) := by
  rw [out,Polynomial.map_mul,JetRadix.sum_map,map_C,out]

lemma origin_m {u : R} (hu : 2*u=1) (ht : t*(data.d:R)=1) :
    out (0:R) 0 0 data.m t=(1+C u*X)^4 := by
  have h0 := accepted.2.1
  change valid false 20 data.m at h0
  rw [out,origin h0,JetRadix.apply,shape]
  change t*((67108864:ℤ):R)=1 at ht
  have hc := congrArg (C (R:=R)) hu
  have hh := congrArg (C (R:=R)) ht
  rw [map_mul,map_ofNat,map_one] at hc
  rw [Int.cast_ofNat,map_mul,map_ofNat,map_one] at hh
  norm_num [JetRadix.eval,JetRadix.val,← C_mul_X_pow_eq_monomial,map_ofNat]
  have eq : 2*(1+C u*X)=2+X := by linear_combination X*hc
  have hm := congrArg (fun v : R[X] => v^4) eq
  linear_combination (1+C u*X)^4*hh - (4194304*C t)*hm

lemma data_bounds (ht : t*(data.d:R)=1) :
    (out z a b data.m t).natDegree ≤ 4 ∧
    (out z a b data.s t).natDegree ≤ 16 ∧
    (out z a b data.b t).natDegree ≤ 8 ∧
    (out z a b data.m t).coeff 0=1 ∧ (out z a b data.m t).coeff 1=2 ∧
    (out z a b data.s t).coeff 0=1 ∧ (out z a b data.b t).coeff 0=1 := by
  obtain ⟨_,_,_,_,_,_,_,hs,hb⟩ := accepted
  have hm := out_normal z a b t (p:=system) (d:=20) (n:=4) (f:=data.m) ht first.1
  have hS := out_normal z a b t (p:=system) (d:=20) (n:=16) (f:=data.s) ht hs
  have hB := out_normal z a b t (p:=system) (d:=20) (n:=8) (f:=data.b) ht hb
  refine ⟨hm.1,hS.1,hB.1,hm.2,?_,hS.2,hB.2⟩
  rw [out,coeff_mul_C,linear,mul_assoc,mul_comm (data.d:R),ht,mul_one]

noncomputable def entry (xs : Seq) := (JetRadix.sum z a b 20 xs).coeff 0

lemma out_rows (ht : t*(data.d:R)=1) (hv : Negligible z a b 20) :
    Rows 1 (original z a b (out z a b data.m t))
      (out z a b data.s t) (out z a b data.b t) (out z a b data.l t)
      (C (entry z a b data.r17*t)*X^19)
      (entry z a b data.r21*t) (entry z a b data.r25*t) := by
  have hh := (normalized z a b ht hv).2.2.2
  have he : JetRadix.sum z a b 20 data.r17=C (entry z a b data.r17) :=
    sum_const z a b 20 fixed_power
  rw [he,mul_right_comm (C _),← map_mul] at hh
  exact hh

end MF01.JetRadix.Bucket.Repeated
