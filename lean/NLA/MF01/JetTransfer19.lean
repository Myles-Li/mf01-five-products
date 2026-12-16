import NLA.MF01.JetMapping19

open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets
open JetDifference JetRadix

variable {R T : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
  [PreValuationRing R] [CommRing T]

local notation "π" => residue R

omit [IsLocalRing R] [PreValuationRing R] [NoZeroDivisors R] in
lemma same_image (f : R →+* T) {x y : R[X]} (h : agrees (RingHom.ker f) x y) :
    x.map f=y.map f := by
  ext i
  rw [coeff_map,coeff_map]
  have he := RingHom.mem_ker.mp (h i)
  rwa [map_sub,sub_eq_zero] at he

theorem Repeated.transfer (f : R →+* T) {z a b : R} {D : (ResidueField R)[X]}
    (h : Repeated (RingHom.ker f) z a b D) (h2 : IsUnit (2:R))
    {m s q l u v w : R[X]} {L : T[X]} {x y r : T}
    (hm : m.natDegree ≤ 4) (hm0 : m.coeff 0=1) (hm1 : m.coeff 1=2)
    (hρ : m.map π=D^4)
    (he : JetRadix.Rows 1 (original z a b m) s q l 0 0 0)
    (hu : u.natDegree ≤ 4) (hv : v.natDegree ≤ 16) (hw : w.natDegree ≤ 8)
    (hu0 : u.coeff 0=1) (hu1 : u.coeff 1=2) (hv0 : v.coeff 0=1) (hw0 : w.coeff 0=1)
    (huρ : u.map π=D^4)
    (ht : JetRadix.Rows 1 (original (f z) (f a) (f b) (u.map f))
      (v.map f) (w.map f) L (C x*X^19) y r) :
    x=0 ∧ y=0 ∧ r=0 := by
  have hi (c : R) (hc : f c=0) : c ∈ RingHom.ker f := RingHom.mem_ker.mpr hc
  have hh := he.map f
  rw [map_original,Polynomial.map_zero,map_zero] at hh
  have ga := approx_mod f hi hu hv hw hu0 hu1 hv0 hw0 ht
  have ha := approx_mod (z:=z) (a:=a) (b:=b) (u:=0) f hi hm he.degS he.degB
    hm0 hm1 he.s0 he.b0 (L:=l.map f) (v:=0) (w:=0) (by rw [map_zero,zero_mul];exact hh)
  obtain ⟨hM,hS,hQ⟩ := h.unique ha ga hρ huρ
  rw [same_image f hM,same_image f hS,same_image f hQ] at hh
  exact hh.errors ht (by simpa only [map_ofNat] using h2.map f)

end MF01.Hermite19.Jets
