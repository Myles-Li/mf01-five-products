import NLA.MF01.ContactTwice
import NLA.MF01.ContactBoth

/-! At a fourth power with one outside root, the octic square gap
appears strictly before the other gap and the value difference. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter
variable {F : Type*} [Field F] [CharP F 13] {P B S L E A : F[X]} {t u : F}
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

noncomputable def oct (t : F) := X^3*(X-1)^4*(X+C t)

lemma octic (hp : Six P S B L E) (hs : S=oct t^2) : B=oct t := by
  have hm : (oct t).Monic := ((monic_X.pow 3).mul
    ((show (X-1:F[X]).Monic by simpa using monic_X_sub_C (1:F)).pow 4)).mul (monic_X_add_C _)
  have hn : (oct t).natDegree=8 := by
    have hy : (X-1:F[X]).Monic := by simpa using monic_X_sub_C (1:F)
    rw [oct,((monic_X.pow 3).mul (hy.pow 4)).natDegree_mul (monic_X_add_C _),
      (monic_X.pow 3).natDegree_mul (hy.pow 4),natDegree_X_pow,deg_right,natDegree_X_add_C]
  have h8 : (oct t).coeff 8=1 := by rw [← hn]; exact hm.coeff_natDegree
  have hh : (B+oct t).natDegree=8 := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_add_le_of_degree_le hp.degB hn.le)
    (by rw [coeff_add,hp.topB,h8,one_add_one_eq_two];exact two_unit13)
  by_contra he
  have hd := hp.degJ
  rw [hs,sq_sub_sq,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<(B+oct t).natDegree))
      (sub_ne_zero.mpr he),hh] at hd
  omega

lemma contacts_zero (ha : A.natDegree≤12) (hl : X^6∣A)
    (hr : (X-1)^8∣A+C u) : u=0 ∧ A=0 := by
  have h13 : (X-1:F[X])^13=X^13-1 := by rw [sub_pow_char (p:=13),one_pow]
  have hd : X^6*(X-1)^8∣A+C u*X^13 := by
    apply coprime01.pow.mul_dvd
    · exact dvd_add hl (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _)
    have hy : (X-1:F[X])^8∣X^13-1 := by rw [← h13];exact pow_dvd_pow _ (by decide)
    convert dvd_add hr (dvd_mul_of_dvd_right hy (C u)) using 1
    ring
  have he : A+C u*X^13=0 := by
    by_contra hn
    have hh := natDegree_le_of_dvd hd hn
    rw [(monic_X.pow 6).natDegree_mul ((show (X-1:F[X]).Monic by
      simpa using monic_X_sub_C (1:F)).pow 8),natDegree_X_pow,deg_right] at hh
    have hu : (A+C u*X^13).natDegree≤13 :=
      natDegree_add_le_of_degree_le (ha.trans (by decide))
        ((natDegree_C_mul_le _ _).trans (natDegree_X_pow 13).le)
    omega
  have hu := congrArg (fun p : F[X] => p.coeff 13) he
  simp [coeff_add,coeff_eq_zero_of_natDegree_lt (ha.trans_lt (by decide : 12<13))] at hu
  exact ⟨hu,by simpa [hu] using he⟩

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

lemma both_zero (c : IntegralUnit V 12 14)
    {d u : V} {A J : V[X]} {t : ResidueField V} (ht : t≠0) (ht' : 1+t≠0)
    (hs : c.reduce.S=oct t^2) (hb : c.reduce.B=oct t)
    (hd : d≠0) (hz : π d=0) (hθ : c.θ=d*u)
    (hg : c.S^2-c.P=C d*A) (hj : c.B^2-c.S=C d*J) :
    π u=0 ∧ A.map π=0 := by
  have ha := c.prog.degG
  rw [hg,natDegree_C_mul hd] at ha
  apply contacts_zero (natDegree_map_le.trans ha)
  · have hx : (X^6:V[X])≠1 := by
      intro he
      simpa using congrArg (eval 0) he
    have hh : (X^6)^2∣c.S^2-C d*A := by
      rw [← hg,sub_sub_cancel,← pow_mul];exact c.left
    let U := (X-1)^8*(X+C t)^2
    have hu : c.S.map π=(X^6:V[X]).map π*U := by
      change c.S.map π=_ at hs
      rw [hs,oct,Polynomial.map_pow,Polynomial.map_X]
      unfold U
      ring
    have hc : IsCoprime ((X^6:V[X]).map π) U := by
      rw [Polynomial.map_pow,Polynomial.map_X]
      have h0 : IsCoprime X (X+C t) := irreducible_X.coprime_iff_not_dvd.mpr (by
        rw [X_dvd_iff,coeff_zero_eq_eval_zero];simpa using ht)
      exact coprime01.pow.mul_right h0.pow
    simpa only [Polynomial.map_pow,Polynomial.map_X] using regular hd (monic_X.pow 6) hx hh hu hc
  let W := X^3*(X+C t)
  have hw : W.eval 1≠0 := by simp [W,ht']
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
      rw [hb,oct];unfold W;ring
    rw [map_taylor,map_one,hb0,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_one,
      map_one,add_sub_cancel_right]
  have hs' : (taylor 1 c.S).map π=X^8*(taylor 1 W)^2 := by
    have h0 : c.S.map π=(c.B.map π)^2 := by
      change c.reduce.S=c.reduce.B^2
      rw [hs,hb]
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

end MF01.LastGate.ContactLift.Quarter
