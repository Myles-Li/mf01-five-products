import NLA.MF01.CrossLiftSlope

open Polynomial
namespace MF01.LastGate.CrossLift

variable {F R : Type*} [Field F] [CommRing R] {ρ : R →+* F} {σ : R →+* R}
    {d : Diff ρ σ} {z g f : R} {H A M B : R[X]}
    {dz dg df : F} {dH dA dM dB : F[X]}

lemma Diff.has.prod_null {x : R} {y : F} (h : d.has x y) (he : σ x=0) (t : R) :
    d.has (x*t) (y*ρ t) := by
  obtain ⟨w,hw,rfl⟩ := h
  rw [he,sub_zero] at hw
  exact ⟨w*t,by rw [map_mul,he,zero_mul,sub_zero,hw,mul_assoc],map_mul ρ _ _⟩

lemma Diff.has.twice {x : R} {y : F} (h : d.has x y) : d.has (2*x) (2*y) :=
  h.scale 2

lemma Diff.poly.next {P : R[X]} {D : F[X]} (h : d.poly P D)
    {i : ℕ} (hp : P.natDegree≤ i+1) (ht : P.coeff (i+1)=1) : D.natDegree≤ i := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  by_cases hi : k=i+1
  · rw [hi]
    exact (h _).unique (d.const (by rw [ht,map_one]))
  exact coeff_eq_zero_of_natDegree_lt ((h.deg hp).trans_lt (by omega))

namespace Variation
variable (v : Variation d z g f H A M B dz dg df dH dA dM dB)
  (h : Point ρ z g f H A M B)
include h v

lemma high (hn : σ g=0) (i : ℕ) :
    dM.coeff i=2*(H.map ρ*dH).coeff i+2*dg*(H.map ρ*A.map ρ).coeff (i+13) := by
  have he := v.M' i
  rw [h.high,mul_assoc] at he
  have hh := he.unique ((v.H'.sq i).add
    ((v.g'.prod_null hn ((H*A).coeff (i+13))).twice))
  rw [coeff_C_mul,← coeff_map,Polynomial.map_mul,← mul_assoc] at hh
  exact hh

lemma mid (hn : σ g=0) (i : ℕ) (hi : i<13) :
    2*(dH*A.map ρ+H.map ρ*dA).coeff i=
      dg*(ρ f*(even ((ρ z)^2)*M.map ρ).coeff (i+13)-((A.map ρ)^2).coeff (i+13)) := by
  have he := ((v.H'.mul v.A') i).twice
  rw [h.mid i hi] at he
  have hc : d.has ((C (1:R)).coeff i) 0 := by
    apply d.const
    rw [coeff_C]
    split <;> simp
  have hh := he.unique (hc.add (v.g'.prod_null hn _))
  rw [zero_add,map_sub,map_mul,← coeff_map,← coeff_map,Polynomial.map_pow,Polynomial.map_mul,
    entire_map,even_eq] at hh
  exact hh

lemma root (i : ℕ) (hi : 6 < i) :
    2*(B.map ρ*dB).coeff i=(X^13*dH+C dg*A.map ρ).coeff i := by
  have he := v.B'.sq i
  rw [h.root i hi] at he
  have hh := he.unique ((((d.Xpow 13).mul v.H').add (v.g'.C.mul v.A')) i)
  rw [coeff_C_mul,Polynomial.map_pow,map_X,zero_mul,zero_add,map_C,h.bar,map_zero,
    zero_mul,add_zero] at hh
  exact hh

theorem slope (hn : σ g=0) :
    Slope (initial ρ z f H A M B) (motion ρ z dz dg df dH dA dM dB)
      0 ⟨0,0,0,0⟩ := by
  have hh : dH.natDegree≤1 := by
    have hd := v.H'.next (i:=2) h.degH h.topH
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases he : i=2
    · rw [he]
      exact (v.H' _).unique (d.const (by rw [h.norm,map_one]))
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  refine ⟨hh,v.A'.deg h.degA,v.B'.next h.degB h.topB,v.high h hn,v.mid h hn,
    fun i hi => v.root h i (by omega),?_,v.output_zero h⟩
  change 2*(B.map ρ*dB).coeff 7-dg*(A.map ρ).coeff 7=0
  rw [v.root h 7 (by decide),coeff_add,coeff_X_pow_mul',if_neg (by decide),zero_add,
    coeff_C_mul,sub_self]

end Variation
end MF01.LastGate.CrossLift
