import NLA.MF01.LastChart

open Polynomial IsLocalRing
namespace MF01.LastGate

variable {K : Type*} [Field K] {n : ℕ} {P S B L E : K[X]}

lemma scaled_factor (z : K) {D F : K[X]} (hn : n≤32)
    (hd : D.natDegree=n) (hf : F.natDegree=32) (h : D∣F) :
    dil z n D ∣ dil z 32 F := by
  obtain ⟨A,rfl⟩ := h
  have hne : D*A≠0 := ne_zero_of_natDegree_gt (show 0<(D*A).natDegree by omega)
  rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),hd] at hf
  refine ⟨dil z (32-n) A,?_⟩
  rw [← dil_mul z hd.le (show A.natDegree≤32-n by omega),Nat.add_sub_of_le hn]

lemma scale_contacts {a b : ℕ} {t : K} (z : K) (ha : a≤32) (hb : b≤32)
    (hd : P.natDegree=32)
    (hl : (X+1)^a∣P+C t) (hr : (X-1)^b∣P-C t) :
    (X+C z)^a∣dil z 32 P+C (t*z^32) ∧ (X-C z)^b∣dil z 32 P-C (t*z^32) := by
  have h1 : (X+1:K[X]).natDegree=1 := natDegree_X_add_C 1
  have h2 : (X-1:K[X]).natDegree=1 := natDegree_X_sub_C 1
  have left := scaled_factor z ha (by rw [natDegree_pow,h1,mul_one])
    (by rw [natDegree_add_C,hd]) hl
  have right := scaled_factor z hb (by rw [natDegree_pow,h2,mul_one])
    (by rw [natDegree_sub_C,hd]) hr
  have hL := dil_pow z h1.le a
  have hR := dil_pow z h2.le b
  rw [mul_one,dil_X_add_one] at hL
  rw [mul_one,dil_X_sub_one] at hR
  rw [hL,dil_add z hd.le (by rw [natDegree_C];decide),dil_C] at left
  rw [hR,dil_sub z hd.le (by rw [natDegree_C];decide),dil_C] at right
  exact ⟨left,right⟩

structure LocalData (V : ValuationSubring K) (a b : ℕ) where
  z : V
  t : V
  P : V[X]
  S : V[X]
  B : V[X]
  L : V[X]
  E : V[X]
  hz : z≠0
  ht : t≠0
  norm : normalized V P z t
  prog : PrimitiveRows P S B L E
  left : (X+C z)^a∣P+C t
  right : (X-C z)^b∣P-C t

lemma unit_two (V : ValuationSubring K) {p : ℕ} [CharP (ResidueField V) p]
    (hp : 2 < p) : IsUnit (2:V) := by
  rw [← residue_ne_zero_iff_isUnit,map_ofNat]
  exact_mod_cast (show ((2:ℕ):ResidueField V)≠0 from fun he =>
    Nat.not_dvd_of_pos_of_lt (by decide) hp ((CharP.cast_eq_zero_iff _ p 2).mp he))

theorem local_data {a b p : ℕ} (hc : Candidate a b) (ha : a≤32) (hb : b≤32)
    (hp : Nat.Prime p) (ho : 2 < p) :
    ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) p ∧
      Nonempty (LocalData V a b) := by
  obtain ⟨P,S,B,L,E,w,t,h,ht,hl,hr⟩ := hc
  let f := algebraMap ℝ AlgClosureReal
  have hm := h.full.map f f.injective
  have hL := Polynomial.map_dvd f hl
  have hR := Polynomial.map_dvd f hr
  simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_C,
    Polynomial.map_X,Polynomial.map_one] at hL hR
  obtain ⟨V,hV,A,z,r,hz,hR0,hA,htr,hN⟩ :=
    normalize hm.degP hm.topP ((map_ne_zero f).mpr ht) hp
  have hz' : (z:AlgClosureReal)≠0 := fun he => hz (Subtype.ext he)
  have hs := hm.dilate hz'
  rw [← hA] at hs
  obtain ⟨s,c,l,e,hrows,_⟩ := hs.integral V (unit_two V ho)
  obtain ⟨gl,gr⟩ := scale_contacts (z:AlgClosureReal) ha hb
    ((natDegree_map_eq_of_injective f.injective P).trans h.degreeP) hL hR
  refine ⟨V,hV,⟨⟨z,r,A,s,c,l,e,hz,hR0,hN,hrows,?_,?_⟩⟩⟩
  · apply (Polynomial.map_dvd_map V.subtype Subtype.val_injective
      ((monic_X_add_C z).pow a)).mp
    rw [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_add,Polynomial.map_X,
      Polynomial.map_C,Polynomial.map_C,hA]
    change (X+C (z:AlgClosureReal))^a∣dil (z:AlgClosureReal) 32 (P.map f)+C (r:AlgClosureReal)
    rw [htr]
    exact gl
  · apply (Polynomial.map_dvd_map V.subtype Subtype.val_injective
      ((monic_X_sub_C z).pow b)).mp
    rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_C,Polynomial.map_C,hA]
    change (X-C (z:AlgClosureReal))^b∣dil (z:AlgClosureReal) 32 (P.map f)-C (r:AlgClosureReal)
    rw [htr]
    exact gr

end MF01.LastGate
