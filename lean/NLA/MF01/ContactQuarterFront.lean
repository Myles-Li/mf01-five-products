import NLA.MF01.ContactQuarterScale
import NLA.MF01.ContactQuarterWr

/-! The first nonzero gap in the fourth-power case. The two
exceptional endpoint parameters are deliberately left open. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

structure Front (c : IntegralUnit V 12 14) (t : ResidueField V) : Prop where
  octic : c.reduce.B=oct t
  scale : ∃ (d u : V) (A J : V[X]), d≠0 ∧ π d=0 ∧
    c.θ=d*u ∧ c.S^2-c.P=C d*A ∧ c.B^2-c.S=C d*J ∧
    π u=0 ∧ A.map π=0 ∧ J.map π≠0 ∧
    ∃ R : (ResidueField V)[X], R.natDegree≤1 ∧ J.map π=X^3*(X-1)^2*R

theorem front (c : IntegralUnit V 12 14) {t : ResidueField V}
    (ht : t≠0) (ht' : 1+t≠0) (hs : c.reduce.S=oct t^2)
    (hP : c.reduce.S^2=c.reduce.P) : Front c t := by
  have hb := octic c.reduce.prog.toSix hs
  have he : c.B.map π^2=c.S.map π := by change c.reduce.B^2=c.reduce.S;rw [hb,hs]
  obtain ⟨d,u,A,J,hd,hθ,hg,hj,hn⟩ := scaled (c.S^2-c.P) (c.B^2-c.S) c.ne
  have h0 : π d=0 := by
    by_contra hd0
    have hz := (square_value c.reduce hP).1
    change π c.θ=0 at hz
    rw [hθ,map_mul] at hz
    have hx := congrArg (Polynomial.map π) hg
    have hy := congrArg (Polynomial.map π) hj
    change (c.S.map π)^2=c.P.map π at hP
    rw [Polynomial.map_sub,Polynomial.map_pow,hP,sub_self,Polynomial.map_mul,Polynomial.map_C] at hx
    rw [Polynomial.map_sub,Polynomial.map_pow,he,sub_self,Polynomial.map_mul,Polynomial.map_C] at hy
    exact hn.elim (fun h => h ((mul_eq_zero.mp hz).resolve_left hd0))
      (fun h => h.elim (fun h => h ((mul_eq_zero.mp hx.symm).resolve_left (C_ne_zero.mpr hd0)))
        (fun h => h ((mul_eq_zero.mp hy.symm).resolve_left (C_ne_zero.mpr hd0))))
  obtain ⟨hu,ha⟩ := both_zero c ht ht' hs hb hd h0 hθ hg hj
  have hJ : J.map π≠0 := by simpa [hu,ha] using hn
  refine ⟨hb,d,u,A,J,hd,h0,hθ,hg,hj,hu,ha,hJ,?_⟩
  have hl := lower_wr (n:=11) (S:=c.S) hd monic_X hj ha (by
    rw [← hg,sub_sub_cancel];exact c.left)
  have hr := lower_wr (n:=13) (S:=c.S) (A:=A+C u) hd
    (show (X-1:V[X]).Monic by simpa using monic_X_sub_C (1:V)) hj
    (by rw [Polynomial.map_add,Polynomial.map_C,ha,hu,map_zero,add_zero])
    (by rw [mul_add,← sub_sub,← hg,sub_sub_cancel,← map_mul,← hθ];exact c.right)
  rw [← he,Polynomial.map_X] at hl
  rw [← he,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one] at hr
  change c.B.map π=oct t at hb
  have hx : X^3∣J.map π := by
    have hm := lift_order (W:=(X-1)^4*(X+C t)) (s:=3) (t:=0) (B:=c.B.map π)
      (J:=J.map π) (by simp [ht]) (by decide) (by decide)
      (by rw [hb,oct,map_zero,sub_zero,mul_assoc]) (by rw [map_zero,sub_zero];exact hl)
    rwa [map_zero,sub_zero] at hm
  have hy : (X-1)^2∣J.map π := by
    have hm := lift_order (W:=X^3*(X+C t)) (s:=4) (t:=1) (B:=c.B.map π)
      (J:=J.map π) (by simp [ht']) (by decide) (by decide)
      (by rw [hb,oct,map_one];ring) (by rw [map_one];exact hr)
    rwa [map_one] at hm
  obtain ⟨R,hR⟩ := coprime01.pow.mul_dvd hx hy
  have hnR : R≠0 := fun h => hJ (by rw [hR,h,mul_zero])
  have hdJ := c.prog.degJ
  rw [hj,natDegree_C_mul hd] at hdJ
  have hr' : (J.map π).natDegree≤6 := natDegree_map_le.trans hdJ
  have hdeg : (X^3*(X-1)^2:(ResidueField V)[X]).natDegree=5 := by
    rw [(monic_X.pow 3).natDegree_mul ((show (X-1:(ResidueField V)[X]).Monic by
      simpa using monic_X_sub_C (1:ResidueField V)).pow 2),natDegree_X_pow,deg_right]
  rw [hR,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<(X^3*(X-1)^2:(ResidueField V)[X]).natDegree))
    hnR,hdeg] at hr'
  exact ⟨R,by omega,hR⟩

end MF01.LastGate.ContactLift.Quarter
