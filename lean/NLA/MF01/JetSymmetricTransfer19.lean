import NLA.MF01.JetSymmetricRegular19

open Polynomial IsLocalRing
namespace MF01.JetRadix

variable {R T : Type*} [CommRing R] [CommRing T]
variable {P S B L G L' : R[X]} {v w : R}

lemma Rows.errors_at {index : ℕ} (hindex : index<20) (h : Rows 1 P S B L 0 0 0) {u : R}
    (g : Rows 1 P S B L' (C u*X^index) v w) (h2 : IsUnit (2:R)) :
    u=0 ∧ v=0 ∧ w=0 := by
  have eq (i : ℕ) (hi : i<26) :
      (B*L*X^20).coeff i=(C u*X^index).coeff i+(B*L'*X^20).coeff i := by
    have he := (h.sq i hi).symm.trans (g.sq i hi)
    simp only [map_one,mul_one,zero_add,coeff_add] at he
    exact add_left_cancel he
  have hu := eq index (by omega)
  rw [high_shift _ (by omega),high_shift (B*L') (by omega),add_zero,
    coeff_C_mul_X_pow,if_pos rfl] at hu
  have he : ∀ i, i≤5 → L.coeff i=L'.coeff i := by
    intro i hi
    apply sub_eq_zero.mp
    rw [← coeff_sub]
    apply low_cancel (n:=5) h.b0 _ i hi
    intro j hj
    have hz := eq (j+20) (by omega)
    rw [coeff_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),zero_add,coeff_mul_X_pow] at hz
    rw [mul_sub,coeff_sub,hz,sub_self]
  have hv := h.odd
  rw [he 1 (by decide),he 0 (by decide),g.odd,zero_mul] at hv
  have hvan := add_left_cancel hv
  rw [mul_one] at hvan
  refine ⟨hu.symm,?_,g.last.symm.trans ((he 5 (by decide)).symm.trans h.last)⟩
  obtain ⟨t,ht⟩ := h2.exists_right_inv
  simpa only [mul_assoc,ht,mul_one,zero_mul] using congrArg (fun x => x*t) hvan

lemma Rows.low {i : ℕ} {x : R} (h : Rows 1 P S B L (C x*X^i) v w) :
    (∀ k, k≤19 → k≠i → (S^2-P).coeff k=0) ∧ (∀ k, k≤9 → (B^2-S).coeff k=0) := by
  constructor
  · intro k hk hki
    rw [coeff_sub,h.sq k (by omega),map_one,mul_one,mul_one,coeff_add,coeff_add,
      high_shift (B*L) (by omega),coeff_C_mul_X_pow,if_neg (by omega),add_zero,add_zero,sub_self]
  intro k hk
  rw [coeff_sub,h.fourth k (by omega),map_one,mul_one,sub_self]

lemma Rows.exact_low (h : Rows 1 P S B L 0 0 0) :
    X^20 ∣ S^2-P ∧ X^10 ∣ B^2-S := by
  constructor
  · rw [X_pow_dvd_iff]
    intro k hk
    rw [coeff_sub,h.sq k (by omega),map_one,mul_one,mul_one,zero_add,coeff_add,
      high_shift _ hk,add_zero,sub_self]
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub,h.fourth k (by omega),map_one,mul_one,sub_self]

end MF01.JetRadix

namespace MF01.Hermite19.Jets
open JetDifference JetRadix

variable {R T : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
  [PreValuationRing R] [CommRing T] [CharP (ResidueField R) 19]

local notation "π" => residue R

theorem symmetric_transfer (f : R →+* T) {z a b : R} {D : (ResidueField R)[X]} {i j : ℕ}
    (hf : ∀ c ∈ RingHom.ker f, π c=0) (h2 : IsUnit (2:R))
    (hz : π z=0) (ha : π a=0) (hb : π b=0)
    (hi : 17 ≤ i) (hi' : i<20) (hr : SymmetricRegular D i j)
    {m s q l u v w : R[X]} {L : T[X]} {x y r : T}
    (hm : m.natDegree ≤ 4) (hm0 : m.coeff 0=1) (hm1 : m.coeff j=1)
    (hρ : m.map π=D)
    (he : JetRadix.Rows 1 (original z a b m) s q l 0 0 0)
    (hu : u.natDegree ≤ 4) (hv : v.natDegree ≤ 16) (hw : w.natDegree ≤ 8)
    (hu0 : u.coeff 0=1) (hu1 : u.coeff j=1) (hv0 : v.coeff 0=1) (hw0 : w.coeff 0=1)
    (huρ : u.map π=D)
    (ht : JetRadix.Rows 1 (original (f z) (f a) (f b) (u.map f))
      (v.map f) (w.map f) L (C x*X^i) y r) :
    x=0 ∧ y=0 ∧ r=0 := by
  have hh := he.map f
  rw [map_original,Polynomial.map_zero,map_zero] at hh
  have hh' := he.map π
  rw [map_original,hz,ha,hb,original_zero,hρ,Polynomial.map_zero,map_zero] at hh'
  obtain ⟨hs0,hq0⟩ := hh'.exact_low
  have h2' : (2:ResidueField R)≠0 := by simpa only [map_ofNat] using (h2.map π).ne_zero
  let I := RingHom.ker f
  have low {M S Q : R[X]} {P : T[X]} {X' Y' Z' : T}
      (h : JetRadix.Rows 1 (original (f z) (f a) (f b) (M.map f))
        (S.map f) (Q.map f) P (C X'*X^i) Y' Z') :
      (∀ k, k≤19 → k≠i → (S^2-original z a b M).coeff k∈I) ∧
      (∀ k, k≤9 → (Q^2-S).coeff k∈I) := by
    constructor
    · intro k hk hki
      apply RingHom.mem_ker.mpr
      rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,map_original]
      exact h.low.1 k hk hki
    intro k hk
    apply RingHom.mem_ker.mpr
    rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow]
    exact h.low.2 k hk
  obtain ⟨asq,art⟩ := low (M:=m) (S:=s) (Q:=q) (P:=l.map f)
    (X':=0) (Y':=0) (Z':=0) (by rw [map_zero,zero_mul];exact hh)
  obtain ⟨bsq,brt⟩ := low ht
  have one (p : R[X]) (hp : p.coeff 0=1) : (p.map π).coeff 0=1 := by rw [coeff_map,hp,map_one]
  have hS : s.map π=v.map π := by
    apply unique_root h2' (natDegree_map_le.trans he.degS) (natDegree_map_le.trans hv)
      (one _ he.s0) (one _ hv0)
    intro k hk
    have ev := hf _ (bsq k (by omega) (by omega))
    rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,map_original,hz,ha,hb,
      original_zero,huρ,coeff_sub,sub_eq_zero] at ev
    have es := X_pow_dvd_iff.mp hs0 k (by omega)
    rw [coeff_sub,sub_eq_zero] at es
    exact es.trans ev.symm
  have hQ : q.map π=w.map π := by
    apply unique_root h2' (natDegree_map_le.trans he.degB) (natDegree_map_le.trans hw)
      (one _ he.b0) (one _ hw0)
    intro k hk
    have ew := hf _ (brt k (by omega))
    rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,← hS,coeff_sub,sub_eq_zero] at ew
    have eq := X_pow_dvd_iff.mp hq0 k (by omega)
    rw [coeff_sub,sub_eq_zero] at eq
    exact eq.trans ew.symm
  have heq : agrees I m u ∧ agrees I s v ∧ agrees I q w := by
    apply three I hm he.degS he.degB hu hv hw (hρ.trans huρ.symm) hS hQ
    intro d U V W hI nd rd hU hV hW
    apply symmetric_linear hi hr (one _ he.s0) (one _ he.b0) hs0 hq0
      (hU.degree nd hm hu) (hV.degree nd he.degS hv) (hW.degree nd he.degB hw)
      (hU.rigid nd (hm0.trans hu0.symm)) (hU.rigid nd (hm1.trans hu1.symm))
      (hV.rigid nd (he.s0.trans hv0.symm))
    · intro k hk hki
      have h := (hV.square rd).sub (linear_input (a:=a) (b:=b) hU rd hz)
      rw [← hS] at h
      exact (h k).zero_mod hI (I.sub_mem (asq k hk hki) (bsq k hk hki))
    intro k hk
    have h := (hW.square rd).sub hV
    rw [← hQ] at h
    exact (h k).zero_mod hI (I.sub_mem (art k hk) (brt k hk))
  rw [same_image f heq.1,same_image f heq.2.1,same_image f heq.2.2] at hh
  exact hh.errors_at hi' ht (by simpa only [map_ofNat] using h2.map f)

end MF01.Hermite19.Jets
