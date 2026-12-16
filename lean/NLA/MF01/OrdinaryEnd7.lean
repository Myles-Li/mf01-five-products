import NLA.MF01.OrdinaryObstruction7
import NLA.MF01.IntegralRoots

/-! The ordinary roots require no enumeration of residue field elements. -/
open Polynomial
namespace MF01.Sep7

variable {V : ValuationSubring Hermite19.K} {F : Type*} [Field F] [CharP F 7]
  {D H S B L E : V[X]} {g : V} {c : F}

theorem ordinary_impossible (π : V →+* F) (hu : IsUnit (2:V))
    (hD : D.Monic) (hDπ : D.map π = X*(X-C c)^2) (hc : c^2+c-1 = 0)
    (hg : g ≠ 0) (hgπ : π g = 0) (hH : H.map π = h)
    (hs : Six (X^21*D*(X+1)^8 + C g*H) S B L E) : False := by
  have h2 : (2:F) ≠ 0 := isUnit_iff_ne_zero.mp (by simpa only [map_ofNat] using hu.map π)
  have he : D.map π = (X-C 0)*(X-C c)^2 := by rw [map_zero,sub_zero,hDπ]
  obtain ⟨r,N,hr,hN,hn,hNπ⟩ := Hermite19.peel_root π hD he
  obtain ⟨q,t,hq,ht,hM⟩ := Hermite19.peel_pair π hn hNπ hu h2
  have hY : (X+1:V[X]).Monic := by simpa using (monic_X_add_C (1:V))
  have hy : ((X+1)^4*(X-C q)).natDegree = 5 := by
    rw [(hY.pow 4).natDegree_mul (monic_X_sub_C q),hY.natDegree_pow,
      show (X+1:V[X]).natDegree = 1 from natDegree_X_add_C 1,natDegree_X_sub_C]
  have hD' : (X-C r).map π = X^1 :=
    by rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,hr,map_zero,sub_zero,pow_one]
  have hs' : Six (X^21*(X-C r)*((X+1)^4*(X-C q))^2 +
      C t * (X^21*(X-C r)*(X+1)^8) + C g*H) S B L E := by
    convert hs using 1
    rw [hN,hM];ring
  obtain ⟨Q,W,d,u,v,ha,hQ,hnd,hw,_,hnz,hS,ho⟩ :=
    local_reduction π hu (n:=11) rfl rfl (monic_X_sub_C r) (natDegree_X_sub_C r)
      ((hY.pow 4).mul (monic_X_sub_C q)) hy hD' hg hgπ ht hs'
  obtain ⟨x0,x1,x2,hW⟩ := simple_support π ha hQ hD' hnd hw
  simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,Polynomial.map_one,
    Polynomial.map_sub,Polynomial.map_C,Polynomial.map_mul,hq,hr,hH,map_zero,sub_zero,
    ← mul_assoc] at ho hS
  have hj := (hs.map π).degJ
  rw [hS] at hj
  have hh : FirstOrder (X^11*(X+1)^4*(X-C c)) (B.map π)
      (C x0*(X^10*(X+1)^8*(X-C c)^2)+C x1*(X^8*(X+1)^8*(X-C c)^2)+
       C x2*(X*(X+1)^8*(X-C c)^2)+C (-π v)*(X^22*(X+1)^8)+C (-π u)*h) := by
    convert ho using 1
    rw [hW,map_neg,map_neg]
    ring
  obtain ⟨r0,r1,r2,rv,ru⟩ := Ord7.obstruction c hc (hs.map π).degB (hs.map π).topB
    hj x0 x1 x2 (-π v) (-π u) hh
  apply hnz (neg_eq_zero.mp ru) (neg_eq_zero.mp rv)
  simp [hW,r0,r1,r2]

end MF01.Sep7
