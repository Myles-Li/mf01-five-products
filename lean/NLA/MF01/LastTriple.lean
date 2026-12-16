import NLA.MF01.LastEven

/-! The even differential case cannot survive a triple right contact
in the sextic with distinct endpoints and equal endpoint values. -/
open Polynomial
namespace MF01.LastGate
namespace Depressed
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

lemma exact_square {p B S L E D : F[X]} (hp : FullRows p S B L E)
    (hm : D.Monic) (hd : D.natDegree=16) (he : p=D^2) : S^2-p=0 := by
  have hh : (S+D).natDegree=16 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_add_le_of_degree_le hp.degS hd.le)
    have h := hm.coeff_natDegree
    rw [hd] at h
    rw [coeff_add,hp.topS,h,one_add_one_eq_two]
    exact two_unit13
  have hg := hp.degG
  rw [he,sq_sub_sq] at hg ⊢
  have hn : S+D≠0 := ne_zero_of_natDegree_gt (show 0<(S+D).natDegree by omega)
  by_cases hz : S-D=0
  · rw [hz,mul_zero]
  rw [natDegree_mul hn hz,hh] at hg
  omega

theorem triple_forces_zero (r : Core F a b)
    (hu : r.top.natDegree≤6) (ht : r.θ=0) (hd : r.d=1) (hb : 16≤b) :
    r.gap.coeff 0=0 := by
  by_contra hg
  have hm := triple r hu ht hg hd hb
  have hc := (midpoint r hu ht hg).1.trans hd
  let D := ((X+C (center r))*(X-C (center r)))^8
  have hp : P r=D^2 := by
    have hx : X+C (center r)-1=X-C (center r) := by
      have h2 := congrArg (C : F →+* F[X]) hc
      rw [map_mul,map_ofNat,map_one] at h2
      linear_combination h2
    rw [P,shift,ht,zero_mul,neg_zero,map_zero,add_zero,rawP,universal,ht,hd,
      map_one,map_zero,zero_mul,add_zero,d_split r hu,taylor_mul,taylor_mul,
      taylor_X_pow,taylor_pow,map_sub,taylor_X,taylor_one,map_one,hx,taylor_mul,taylor_X_pow,
      ← M,hm]
    unfold D
    generalize X+C (center r)=Y
    generalize X-C (center r)=Z
    ring
  have hx : D.Monic := ((monic_X_add_C _).mul (monic_X_sub_C _)).pow 8
  have hn : D.natDegree=16 := by
    unfold D
    rw [natDegree_pow,(monic_X_add_C _).natDegree_mul (monic_X_sub_C _),
      natDegree_X_add_C,natDegree_X_sub_C]
  have he := exact_square (rows r) hx hn hp
  apply hg
  rw [← gap_const r,G,he,reflect_zero,coeff_zero]

end Depressed
end MF01.LastGate
