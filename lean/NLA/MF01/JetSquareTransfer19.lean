import NLA.MF01.JetSquareObstruction19

/-! Direct comparison of two rows, both valid modulo ker f, when the
    first normalized coefficient of M is fixed at index j. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets
open JetDifference JetRadix

variable {R T : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
  [PreValuationRing R] [CommRing T] [CharP (ResidueField R) 19]

local notation "π" => residue R

theorem square_transfer (f : R →+* T) {z a b : R} {D : (ResidueField R)[X]} {j : ℕ}
    (hf : ∀ c ∈ RingHom.ker f, π c=0) (h2 : IsUnit (2:R))
    (hz : π z=0) (ha : π a=0) (hb : π b=0)
    (hd : D.natDegree=2) (hd0 : D.coeff 0=1) (hr : RegularSquare D j)
    {m s q l u v w : R[X]} {L : T[X]} {x y r : T}
    (hm : m.natDegree ≤ 4) (hm0 : m.coeff 0=1) (hm1 : m.coeff j=2)
    (hρ : m.map π=D^2)
    (he : JetRadix.Rows 1 (original z a b m) s q l 0 0 0)
    (hu : u.natDegree ≤ 4) (hv : v.natDegree ≤ 16) (hw : w.natDegree ≤ 8)
    (hu0 : u.coeff 0=1) (hu1 : u.coeff j=2) (hv0 : v.coeff 0=1) (hw0 : w.coeff 0=1)
    (huρ : u.map π=D^2)
    (ht : JetRadix.Rows 1 (original (f z) (f a) (f b) (u.map f))
      (v.map f) (w.map f) L (C x*X^19) y r) :
    x=0 ∧ y=0 ∧ r=0 := by
  have hh := he.map f
  rw [map_original,Polynomial.map_zero,map_zero] at hh
  have h2' : (2:ResidueField R)≠0 := by simpa only [map_ofNat] using (h2.map π).ne_zero
  let I := RingHom.ker f
  have low {M S Q : R[X]} {P : T[X]} {X' Y' Z' : T}
      (h : JetRadix.Rows 1 (original (f z) (f a) (f b) (M.map f))
        (S.map f) (Q.map f) P (C X'*X^19) Y' Z') :
      (∀ i, i≤18 → (S^2-original z a b M).coeff i∈I) ∧
      (∀ i, i≤9 → (Q^2-S).coeff i∈I) := by
    constructor
    · intro i hi
      apply RingHom.mem_ker.mpr
      rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,map_original]
      exact (rows_low h).1 i hi
    intro i hi
    apply RingHom.mem_ker.mpr
    rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow]
    exact (rows_low h).2 i hi
  obtain ⟨asq,art⟩ := low (M:=m) (S:=s) (Q:=q) (P:=l.map f)
    (X':=0) (Y':=0) (Z':=0) (by rw [map_zero,zero_mul];exact hh)
  obtain ⟨bsq,brt⟩ := low ht
  have one (p : R[X]) (hp : p.coeff 0=1) : (p.map π).coeff 0=1 := by rw [coeff_map,hp,map_one]
  have first {M S : R[X]} (h : ∀ i, i≤18 → (S^2-original z a b M).coeff i∈I)
      (hS : S.natDegree≤16) (h0 : S.coeff 0=1) (hM : M.map π=D^2) : S.map π=D := by
    apply unique_root h2' (natDegree_map_le.trans hS) (hd.le.trans (by decide)) (one _ h0) hd0
    intro i hi
    have heq := hf _ (h i (by omega))
    rwa [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,map_original,hz,ha,hb,
      original_zero,hM,coeff_sub,sub_eq_zero] at heq
  have hS := first asq he.degS he.s0 hρ
  have hV := first bsq hv hv0 huρ
  have second {Q S : R[X]} (h : ∀ i, i≤9 → (Q^2-S).coeff i∈I) (h' : S.map π=D) :
      ∀ i, i≤9 → ((Q.map π)^2-D).coeff i=0 := by
    intro i hi
    have heq := hf _ (h i hi)
    rwa [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,h'] at heq
  have hq := second art hS
  have hw' := second brt hV
  have hQ : q.map π=w.map π := by
    apply unique_root h2' (natDegree_map_le.trans he.degB) (natDegree_map_le.trans hw)
      (one _ he.b0) (one _ hw0)
    intro i hi
    have e := hq i (by omega)
    have e' := hw' i (by omega)
    rw [coeff_sub,sub_eq_zero] at e e'
    exact e.trans e'.symm
  have heq : agrees I m u ∧ agrees I s v ∧ agrees I q w := by
    apply three I hm he.degS he.degB hu hv hw (hρ.trans huρ.symm) (hS.trans hV.symm) hQ
    intro d U V W hI nd rd hU hV' hW
    apply linear_square h2' hd hd0 (one _ hw0) hw' hr
      (hU.degree nd hm hu) (hV'.degree nd he.degS hv) (hW.degree nd he.degB hw)
      (hU.rigid nd (hm0.trans hu0.symm)) (hU.rigid nd (hm1.trans hu1.symm))
    · intro i hi
      have hh' := (hV'.square rd).sub (linear_input (a:=a) (b:=b) hU rd hz)
      rw [hV] at hh'
      exact (hh' i).zero_mod hI (I.sub_mem (asq i hi) (bsq i hi))
    intro i hi
    exact (((hW.square rd).sub hV') i).zero_mod hI (I.sub_mem (art i hi) (brt i hi))
  rw [same_image f heq.1,same_image f heq.2.1,same_image f heq.2.2] at hh
  exact hh.errors ht (by simpa only [map_ofNat] using h2.map f)

end MF01.Hermite19.Jets
