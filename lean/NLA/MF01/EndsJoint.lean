import NLA.MF01.EndsOrders
import NLA.MF01.ContactLiftTrace

/-! No simultaneous leading upper and lower error at either endpoint. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends
open Quarter
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V
variable (c : IntegralUnit V 12 14) {d u : V} {A J : V[X]}

lemma pair (hs : c.reduce.S=X^8*(X-1)^8) (hb : c.reduce.B=X^4*(X-1)^4)
    (hd : d≠0) (hz : π d=0) (hθ : c.θ=d*u)
    (hg : c.S^2-c.P=C d*A) (hj : c.B^2-c.S=C d*J) :
    π u=0 ∧ A.map π=0 := by
  have ha := c.prog.degG
  rw [hg,natDegree_C_mul hd] at ha
  apply pair_zero (natDegree_map_le.trans ha)
  · have he : c.S.map π=(c.B.map π)^2 := by
      change c.reduce.S=c.reduce.B^2
      rw [hs,hb];ring
    have hh : ((X:V[X]).map π)^4∣c.B.map π := by
      rw [Polynomial.map_X];change X^4∣c.reduce.B
      rw [hb];exact dvd_mul_right _ _
    have h := extra (n:=11) (k:=3) (A:=A) hd monic_X hj
      (by rw [← hg,sub_sub_cancel];exact c.left) (by decide) hh he
    rw [Polynomial.map_X] at h
    rw [← hs];exact h
  let W := (X:(ResidueField V)[X])^4
  have hw : W.eval 1≠0 := by simp [W]
  have hm := monic_of_natDegree_le_of_coeff_eq_one 32 c.prog.degP c.prog.topP
  have hm' : (taylor 1 (c.P-C c.θ)).Monic := by
    rw [Monic,leadingCoeff_taylor]
    apply hm.sub_of_left
    apply degree_C_le.trans_lt
    rw [degree_eq_natDegree hm.ne_zero,natDegree_eq_of_le_of_coeff_ne_zero
      c.prog.degP (c.prog.topP.trans_ne one_ne_zero)]
    norm_num
  have hb' : (taylor 1 c.B).map π=X^4*taylor 1 W := by
    have hb0 : c.B.map π=(X-1)^4*W := by
      change c.B.map π=_ at hb
      rw [hb];unfold W;ring
    rw [map_taylor,map_one,hb0,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_one,
      map_one,add_sub_cancel_right]
  have hs' : (taylor 1 c.S).map π=X^8*(taylor 1 W)^2 := by
    have h0 : c.S.map π=(c.B.map π)^2 := by
      change c.reduce.S=c.reduce.B^2
      rw [hs,hb];ring
    rw [← show (4:ℕ)*2=8 by decide,pow_mul,← mul_pow,← hb',map_taylor,map_taylor,h0,taylor_pow]
  have hw' : (taylor 1 W).eval 0≠0 := by simp [taylor_apply,eval_comp,hw]
  have hg' : (taylor 1 c.S)^2-taylor 1 (c.P-C c.θ)=C d*taylor 1 (A+C u) := by
    rw [← taylor_pow,← map_sub,show c.S^2-(c.P-C c.θ)=c.S^2-c.P+C c.θ by ring,hg,
      hθ,map_mul,← mul_add,taylor_mul,taylor_C]
  have hj' : (taylor 1 c.B)^2-taylor 1 c.S=C d*taylor 1 J := by
    rw [← taylor_pow,← map_sub,hj,taylor_mul,taylor_C]
  have hh := improve hd hz hm' (Local.shift.mp c.right) hb' hs' hw' hj' hg'
  rw [map_taylor,map_one,Polynomial.map_add,Polynomial.map_C] at hh
  exact Local.shift.mpr hh


lemma triple (hs : c.reduce.S=X^6*(X-1)^10) (hb : c.reduce.B=X^3*(X-1)^5)
    (hp : c.reduce.P=X^12*(X-1)^20)
    (hd : d≠0) (hθ : c.θ=d*u) (hg : c.S^2-c.P=C d*A) (hj : c.B^2-c.S=C d*J) :
    π u=0 ∧ A.map π=0 := by
  have ha := c.prog.degG
  rw [hg,natDegree_C_mul hd] at ha
  have hx : X^6∣A.map π := by
    have hn : (X^6:V[X])≠1 := by intro he;simpa using congrArg (eval 0) he
    have hh : (X^6)^2∣c.S^2-C d*A := by rw [← hg,sub_sub_cancel,← pow_mul];exact c.left
    have hl : c.S.map π=(X^6:V[X]).map π*(X-1)^10 := by
      rw [Polynomial.map_pow,Polynomial.map_X];exact hs
    have hc : IsCoprime ((X^6:V[X]).map π) ((X-1)^10) := by
      rw [Polynomial.map_pow,Polynomial.map_X];exact coprime01.pow
    simpa only [Polynomial.map_pow,Polynomial.map_X] using regular hd (monic_X.pow 6) hn hh hl hc
  have hy : (X-1)^7∣A.map π+C (π u) := by
    have he : c.S.map π=(c.B.map π)^2 := by
      change c.reduce.S=c.reduce.B^2
      rw [hs,hb];ring
    have hh : ((X-1:V[X]).map π)^5∣c.B.map π := by
      rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one]
      change (X-1)^5∣c.reduce.B
      rw [hb];exact dvd_mul_left _ _
    have h := extra (n:=13) (k:=4) (A:=A+C u) hd
      (show (X-1:V[X]).Monic by simpa using monic_X_sub_C (1:V)) hj
      (by rw [mul_add,← sub_sub,← hg,sub_sub_cancel,← map_mul,← hθ];exact c.right)
      (by decide) hh he
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,Polynomial.map_add,Polynomial.map_C] at h
    apply triple_right
    rw [← hs];exact h
  have he := interpolate (natDegree_map_le.trans ha) hx hy
  have h := skew c.prog.toSix
  rw [hg,coeff_C_mul,coeff_C_mul,mul_left_comm,mul_left_comm (3*c.P.coeff 31)] at h
  have hr := congrArg π (mul_left_cancel₀ hd h)
  have ht : (c.P.map π).coeff 31= -20 := by
    change c.reduce.P.coeff 31=_
    rw [hp,coeff_X_pow_mul _ 12 19,show (X-1:(ResidueField V)[X])=X+C (-1) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow]
    norm_num [Nat.choose]
  simp only [map_mul,map_ofNat,← coeff_map,he,coeff_neg,coeff_C_mul,headJ.1,headJ.2,ht] at hr
  have hu : π u=0 := by
    have hn : (252:ResidueField V)≠0 := by
      exact_mod_cast (show ((252:ℕ):ResidueField V)≠0 from fun h => (by decide : ¬13∣252)
        ((CharP.cast_eq_zero_iff _ 13 _).mp h))
    apply mul_left_cancel₀ hn
    linear_combination -hr
  exact ⟨hu,by rw [he,hu,map_zero,zero_mul,neg_zero]⟩

end MF01.LastGate.ContactLift.Ends
