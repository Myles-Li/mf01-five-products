import NLA.MF01.Support7
import NLA.MF01.SpecialTests7

/-! Reduction to a five-dimensional linear question at a separated endpoint.
The input is already integral and the endpoint distance is one. -/

open Polynomial
namespace MF01.Sep7
open SquareError

variable {R F : Type*} [CommRing R] [IsDomain R] [PreValuationRing R]
  [Field F] [CharP F 7]
  {D Y A H S B L E : R[X]} {g t : R} {n k l : ℕ}

omit [CharP F 7] in
theorem local_reduction (π : R →+* F) (hu : IsUnit (2:R))
    (hk : 21+k=2*n) (hl : n+l=16) (hD : D.Monic) (hd : D.natDegree=k)
    (hY : Y.Monic) (hy : Y.natDegree=l) (hDπ : D.map π = X^k)
    (hg : g ≠ 0) (hgπ : π g = 0) (htπ : π t = 0)
    (hs : Six (X^21*D*Y^2 + C t * A + C g * H) S B L E) :
    ∃ (Q W : R[X]) (d u v : R),
      Approx (X^21*D) Q n ∧ Q.map π = X^n ∧ d ≠ 0 ∧
      Q^2-X^21*D = C d*W ∧ t=d*v ∧
      (π u = 0 → π v = 0 → W.map π = 0 → False) ∧
      S.map π = X^n * Y.map π ∧
      FirstOrder (X^n * Y.map π) (B.map π)
        (W.map π * (Y.map π)^2 - C (π v)*A.map π - C (π u)*H.map π) := by
  have hm := (monic_X_pow 21).mul hD
  have hdeg : (X^21*D).natDegree = 2*n := by
    rw [(monic_X_pow 21).natDegree_mul hD,natDegree_X_pow,hd,hk]
  obtain ⟨Q,hq⟩ := exists_approx hu hdeg.le (by rw [← hdeg];exact hm.coeff_natDegree)
  have hQ := hq.reduce π hu (by rw [Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,hDπ,← pow_add,hk])
  have ha : (Q^2-X^21*D).map π = 0 := by
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,
      Polynomial.map_X,hQ,hDπ,← pow_add,hk,← pow_mul,Nat.mul_comm n,sub_self]
  obtain ⟨d,u,v,W,hn,hπ,hg',ht',hw,hnz⟩ := SquareError.normalize π hg hgπ htπ ha
  have hqm := monic_of_natDegree_le_of_coeff_eq_one n hq.deg hq.top
  have hT : (Q*Y).natDegree = 16 := by
    rw [hqm.natDegree_mul hY,natDegree_eq_of_le_of_coeff_ne_zero hq.deg
      (show Q.coeff n ≠ 0 by rw [hq.top]; exact one_ne_zero),hy,hl]
  have ht : (Q*Y).coeff 16 = 1 := by rw [← hT];exact (hqm.mul hY).coeff_natDegree
  have he : (Q*Y)^2 - (X^21*D*Y^2 + C t*A + C g*H) =
      C d * (W*Y^2 - C v*A - C u*H) := by
    rw [hg',ht',map_mul C d u,map_mul C d v]
    linear_combination Y^2 * hw
  obtain ⟨hS,ho⟩ := hs.first_order hu hT.le ht hn he π hπ
  rw [Polynomial.map_mul,hQ] at hS
  simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_C,hQ] at ho
  exact ⟨Q,W,d,u,v,hq,hQ,hn,hw,ht',hnz,hS,ho⟩

theorem triple_impossible (π : R →+* F) (hu : IsUnit (2:R))
    (hD : D.Monic) (hd : D.natDegree=3) (hDπ : D.map π = X^3)
    (hg : g ≠ 0) (hgπ : π g = 0) (hH : H.map π = h)
    (hs : Six (X^21*D*(X+1)^8 + C g * H) S B L E) : False := by
  have hY : (X+1:R[X]).Monic := by simpa using (monic_X_add_C (1:R))
  have hy : ((X+1:R[X])^4).natDegree = 4 := by
    rw [hY.natDegree_pow,show (X+1:R[X]).natDegree = 1 from natDegree_X_add_C 1]
  have hs' : Six (X^21*D*((X+1)^4)^2 + C (0:R) * 0 + C g * H) S B L E := by
    rwa [← pow_mul,show 4*2=8 from rfl,mul_zero,add_zero]
  obtain ⟨Q,W,d,u,v,hq,hQ,hn,hw,ht,hnz,hS,ho⟩ :=
    local_reduction π hu (n:=12) rfl rfl hD hd (hY.pow 4) hy hDπ hg hgπ (map_zero π) hs'
  obtain ⟨x0,x1,x2,x3,hW⟩ := triple_support π hq hQ hDπ hn hw
  simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,Polynomial.map_one,
    Polynomial.map_zero,mul_zero,sub_zero,hH] at ho hS
  have hj := (hs.map π).degJ
  rw [hS] at hj
  obtain ⟨_,hb,hbt,_⟩ := properties (F:=F)
  have he : B.map π = b := by
    apply unique_eight (by exact isUnit_iff_ne_zero.mp (by simpa only [map_ofNat] using hu.map π))
      (hs.map π).degB (hs.map π).topB hb.le hbt (hj.trans (by decide))
    rw [show (b:F[X])^2 - X^12*(X+1)^4 = 0 by dsimp [b];ring]
    simp
  rw [he,hW,show (C x0*X^11+C x1*X^10+C x2*X^9+C x3*X^3) * ((X+1)^4)^2 -
      C (π u)*h = C x0*(X^11*(X+1)^8) + C x1*(X^10*(X+1)^8) +
        C x2*(X^9*(X+1)^8) + C x3*(X^3*(X+1)^8) + C (-π u)*h by
          rw [map_neg];ring] at ho
  obtain ⟨r0,r1,r2,r3,ru⟩ := independent x0 x1 x2 x3 (-π u) ho
  refine hnz (neg_eq_zero.mp ru) ?_ ?_
  · rw [(mul_eq_zero.mp ht.symm).resolve_left hn,map_zero]
  · simp [hW,r0,r1,r2,r3]

end MF01.Sep7
