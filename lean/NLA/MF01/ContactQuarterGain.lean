import NLA.MF01.ContactQuarterSharp
import NLA.MF01.ContactQuarterScale

/-! If the right cubic contact survives, the first octic
error is divisible by the third power at the right as well. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter
open Local
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V
variable {d e k : V} {S P A B J : V[X]} {U : (ResidueField V)[X]}

lemma sharp_local (he0 : e≠0) (hde : d=e*k) (hk : π k=0)
    {z : ResidueField V} (hz' : z≠0) (h₃ : X^6∣A.map π-C z*X^3*(U^2)^2)
    (hd : d≠0) (hz : π d=0)
    (hm : P.Monic) (hx : X^14∣P) (hB : B.map π=X^4*U)
    (hs : S.map π=X^8*U^2) (hu : U.eval 0≠0)
    (hj : B^2-S=C e*J) (he : S^2-P=C d*A) : X^3∣J.map π := by
  obtain ⟨r,s,W,hr,hs0,hw,hp⟩ := extract (m:=7) hm hx hs he hz
  have h2 := unit_two V (by decide : 2<13)
  obtain ⟨a,ha⟩ := (h2.dvd : (2:V)∣r)
  obtain ⟨b,hb⟩ := (h2.dvd : (2:V)∣s)
  subst r s
  rw [map_mul,map_ofNat] at hr hs0
  rw [hp] at he
  exact sharp hd he0 hde hk hz' h₃ ((mul_eq_zero.mp hr).resolve_left two_unit13)
    ((mul_eq_zero.mp hs0).resolve_left two_unit13) hu hB hs hw hj he

lemma gain (c : IntegralUnit V 12 14) {u : V} {t : ResidueField V}
    (ht' : 1+t≠0) (hs : c.reduce.S=oct t^2) (hb : c.reduce.B=oct t)
    (hd : d≠0) (hz : π d=0) (hθ : c.θ=d*u)
    (he0 : e≠0) (hde : d=e*k) (hk : π k=0)
    (hg : c.S^2-c.P=C d*A) (hj : c.B^2-c.S=C e*J)
    (h : Jet c.reduce.S c.reduce.B (A.map π) (π u)) :
    (X-1)^6∣A.map π+C (π u) ∨ (X-1)^3∣J.map π := by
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
  have hj' : (taylor 1 c.B)^2-taylor 1 c.S=C e*taylor 1 J := by
    rw [← taylor_pow,← map_sub,hj,taylor_mul,taylor_C]
  have hU : (W^2).eval 1≠0 := by simp [hw]
  have hS : c.reduce.S=(X-C 1)^8*W^2 := by
    rw [hs,map_one,oct]
    unfold W
    ring
  obtain ⟨z,hY⟩ := one_term (s:=8) (d:=13) (A:=A.map π+C (π u)) hU
    (by rw [← hS,map_one];exact h.right) (by decide) (by decide) (by decide) (by decide)
  rw [map_one] at hY
  change (X-1)^6∣A.map π+C (π u)-C z*(X-1)^3*(W^2)^2 at hY
  by_cases h0 : z=0
  · exact .inl (by simpa [h0] using hY)
  have h3 : X^6∣(taylor 1 (A+C u)).map π-C z*X^3*((taylor 1 W)^2)^2 := by
    have hh := Local.shift.mp hY
    simp only [map_sub,map_add,taylor_mul,taylor_pow,taylor_X,taylor_one,taylor_C,map_one,
      add_sub_cancel_right] at hh
    rw [map_taylor,map_one,Polynomial.map_add,Polynomial.map_C,map_add,taylor_C]
    exact hh
  have hh := sharp_local he0 hde hk h0 h3 hd hz hm' (Local.shift.mp c.right) hb' hs' hw' hj' hg'
  rw [map_taylor,map_one] at hh
  exact .inr (Local.shift.mpr hh)

end MF01.LastGate.ContactLift.Quarter
