import NLA.MF01.JetTriTable19

open Polynomial
namespace MF01.JetRadix.Tri
open Expr Hermite19.Jets.Cubic

variable {R : Type*} [CommRing R] (z a b v : R)
variable {d : ℕ} {strict : Bool}

lemma finish_pure (f : Seq) :
    finish z a b v d (fun i => pure (Axial.atDeg f i))=sum z a b d f := by
  simp only [finish,point_pure,JetRadix.sum,Axial.atDeg,atPoint,JetRadix.apply]

namespace System
variable (p : System)

set_option maxHeartbeats 900000 in
theorem rows {rad : ℕ} (hr : relation v) (hk : Kills z a b strict d) (hs : p.support strict d)
    (h : ∀ i : Fin (d+1), p.mainRow rad i.val=true)
    (g : ∀ i : Fin (d+1), p.rest rad i.val=true) :
    Rows (p.d:R)
      (sum z a b d p.base*total z a b v d p.m+sum z a b d p.extra*C (p.d:R))
      (total z a b v d p.s) (total z a b v d p.b) (total z a b v d p.l)
      (total z a b v d p.r19*X^19)
      ((total z a b v d p.r21).coeff 0) ((total z a b v d p.r25).coeff 0) := by
  obtain ⟨hx,hm,hs,hb,hl,hb1,hl0,hss,hbb⟩ := hs
  obtain ⟨hds,hs'⟩ := total_norm z a b v hss
  obtain ⟨hdb,hb'⟩ := total_norm z a b v hbb
  simp only [rest,Bool.and_eq_true] at g
  refine ⟨hs',hb',hds,hdb,?_,?_,?_,?_⟩
  · intro i hi
    have he := aggregate z a b v rad 26 (cross p.s p.s) p.rhs h i hi
    unfold rhs at he
    rw [finish_cross _ _ _ _ hr hk hs hs,finish_join,finish_multiple,finish_join,
      finish_part _ _ _ _ hk hm hx,finish_multiple,finish_pure,finish_join,finish_multiple,
      finish_at,finish_multiple,finish_cross _ _ _ _ hr hk hb hl] at he
    simp only [Int.cast_one,map_one,one_mul,pow_zero,mul_one] at he
    rw [sq,he]
    congr 1
    ring
  · intro i hi
    have he := aggregate z a b v rad 10 (cross p.b p.b)
      (fun i => multiple 0 p.d (atN p.s i)) (d:=d) (fun j => (g j).1.1) i hi
    rw [finish_cross _ _ _ _ hr hk hb hb,finish_multiple,finish_at,pow_zero,mul_one] at he
    rw [sq,he]
  · have he := aggregate z a b v rad 1
      (fun i => multiple 0 (2*p.d) (atN (take 1 p.l) i)) p.skew (d:=d)
      (fun j => (g j).1.2) 0 (by decide)
    unfold skew at he
    rw [finish_multiple,finish_at,finish_join,finish_cross _ _ _ _ hr hk hb1 hl0,
      finish_multiple,finish_at,take_coeff,take_coeff,take_coeff,pow_zero,mul_one,
      ← map_mul,← map_mul,coeff_C_zero,coeff_add,coeff_C_zero,coeff_mul_C,
      Int.cast_mul,Int.cast_ofNat] at he
    exact he
  have he := aggregate z a b v rad 1 (atN (take 5 p.l)) (atN p.r25) (d:=d)
    (fun j => (g j).2) 0 (by decide)
  rwa [finish_at,finish_at,take_coeff,coeff_C_zero] at he

theorem scaled {rad : ℕ} {t : R} (hr : relation v) (hk : Kills z a b strict d)
    (hs : p.support strict d) (ht : t*(p.d:R)=1)
    (h : ∀ i : Fin (d+1), p.mainRow rad i.val=true)
    (g : ∀ i : Fin (d+1), p.rest rad i.val=true) :
    Rows 1 (sum z a b d p.base*(total z a b v d p.m*C t)+sum z a b d p.extra)
      (total z a b v d p.s*C t) (total z a b v d p.b*C t) (total z a b v d p.l*C t)
      (total z a b v d p.r19*X^19*C t)
      ((total z a b v d p.r21).coeff 0*t) ((total z a b v d p.r25).coeff 0*t) := by
  have he := (p.rows z a b v hr hk hs h g).unit ht
  have hu : C (p.d:R)*C t=1 := by rw [← map_mul,mul_comm,ht,map_one]
  rw [add_mul,mul_assoc,mul_assoc (sum _ _ _ _ p.extra),hu,mul_one] at he
  exact he

end System
end MF01.JetRadix.Tri
