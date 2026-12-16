import NLA.MF01.ContactQuarterBoth
import NLA.MF01.ContactRetain
import NLA.MF01.ContactNextScale

/-! Read the two simultaneous nonzero coefficients from the
local square root of a factor of the actual right endpoint. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter
open Local
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

lemma Front.right_order {c : IntegralUnit V 12 14} {t : ResidueField V}
    (h : Front c t) (ht : t≠0) (ht' : 1+t≠0) (hS : c.reduce.S=oct t^2) :
    ∃ (d u : V) (A : V[X]) (z : ResidueField V),
      d≠0 ∧ π d=0 ∧ c.θ=d*u ∧ c.S^2-c.P=C d*A ∧ z≠0 ∧
      (X-1)^6∣A.map π+C (π u)-C z*(X-1)^3*((X^3*(X+C t))^2)^2 ∧
      ¬(X-1)^7∣A.map π+C (π u)-C z*(X-1)^3*((X^3*(X+C t))^2)^2 := by
  let D := (X-1)*(X+C t)^2
  have hs : c.reduce.S=T (ResidueField V)*D := by
    rw [hS,oct,T];unfold D;ring
  have hD : X-1∣D := dvd_mul_right _ _
  obtain ⟨d',u',A',J,hd',hd0,-,hg',hj,-,ha',hJ,R,hr,hR⟩ := h.scale
  obtain ⟨hp,hn⟩ := shape_j h.octic hJ hr hR
  obtain ⟨d,u,A,hd,hθ,hg,hg0⟩ := jet c
  have ha : Active c.reduce.S c.reduce.B D (A.map π) (π u) := by
    refine ⟨hg0,hg0.nonconstant c.reduce.prog.degS c.reduce.prog.topS hs,?_,fun h => (h hD).elim⟩
    intro hn
    have hx : (X^6:V[X])≠1 := by
      intro he
      simpa using congrArg (eval 0) he
    have hh : (X^6)^2∣c.S^2-C d*A := by rw [← hg,sub_sub_cancel,← pow_mul];exact c.left
    have hl : c.S.map π=(X^6:V[X]).map π*((X-1)^7*D) := by
      rw [Polynomial.map_pow,Polynomial.map_X,← mul_assoc];exact hs
    have hc : IsCoprime ((X^6:V[X]).map π) ((X-1)^7*D) := by
      rw [Polynomial.map_pow,Polynomial.map_X]
      exact coprime01.pow.mul_right (irreducible_X.coprime_iff_not_dvd.mpr hn).pow_left
    simpa only [Polynomial.map_pow,Polynomial.map_X] using regular hd (monic_X.pow 6) hx hh hl hc
  obtain ⟨⟨L,hL⟩,⟨E,hE⟩⟩ := c.prog.toSix.tail_divisible (show C d∣c.S^2-c.P from ⟨A,hg⟩)
  have htail : TailSpace c.B c.L c.E :=
    ⟨c.prog.degL,c.prog.zeroL,c.prog.skewL,c.prog.degE,c.prog.skewE⟩
  rw [hL,hE] at htail
  have he : A=c.B*L+E := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hd)
    rw [← hg,c.prog.quotient,hL,hE]
    ring
  obtain ⟨x,y,hxy,hroot⟩ := c.prog.full.root
  rw [hL,hE] at hroot
  have hxy' := hxy.imp_right (mul_ne_zero hd)
  have hroot' := change_root hroot
  have h8 := natDegree_eq_of_le_of_coeff_ne_zero c.reduce.prog.degB
    (c.reduce.prog.topB.trans_ne one_ne_zero)
  have hT : Tail c.reduce.S c.reduce.B (A.map π) (L.map π) (E.map π) :=
    ⟨(htail.cancel hd).map π,by rw [he,Polynomial.map_add,Polynomial.map_mul];rfl,
      reduce_pair hxy' hroot'⟩
  have hA : A.map π≠0 := by simpa using ha.variable_gap 0
  obtain ⟨k,-,hk,hde⟩ := Pair.later hd' hd (hg'.symm.trans hg) hA ha'
  have hd1 : π d=0 := by rw [hde,map_mul,hd0,zero_mul]
  have hx : ¬X∣D := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero];simp [D,ht]
  have hside := (relation hxy' hroot' hd' hd0 hj).either hp hn
  obtain ⟨h6,h7⟩ := necessary_pair (u:=π u) ht ht' h.octic h8 ha.degree hA (ha.left_full hx) hT hside
  have hu : ((X+C t)^2).eval 1≠0 := by simp [ht']
  obtain ⟨z,hz⟩ := hg0.at_one (i:=1) le_rfl (by decide) hs
    (U:=(X+C t)^2) (by rw [pow_one]) hu
  change (X-1)^6∣A.map π+C (π u)-C z*(X-1)^3*(X^6*(X+C t)^2)^2 at hz
  have hz' : z≠0 := by intro he;apply h6;simpa [he] using hz
  exact ⟨d,u,A,z,hd,hd1,hθ,hg,hz',by rw [mul_pow,← pow_mul];exact hz,h7 z⟩

lemma Front.simultaneous {c : IntegralUnit V 12 14} {t : ResidueField V}
    (h : Front c t) (ht : t≠0) (ht' : 1+t≠0) (hs : c.reduce.S=oct t^2) :
    ∃ (d u a b : V) (A L : V[X]),
      d≠0 ∧ π d=0 ∧ c.θ=d*u ∧ c.S^2-c.P=C d*A ∧
      Local.block 7 a b∣taylor 1 (c.P-C c.θ) ∧ π a=0 ∧
      low8 a b=C d*L ∧ π (L.coeff 3)≠0 ∧ π (L.coeff 6)≠0 := by
  obtain ⟨d,u,A,z,hd,hz,hθ,hg,h0,hY,hY'⟩ := h.right_order ht ht' hs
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
  have hs' : (taylor 1 c.S).map π=X^8*taylor 1 (W^2) := by
    have h0 : c.S.map π=(X-1)^8*W^2 := by
      change c.reduce.S=_
      rw [hs,oct];unfold W;ring
    rw [map_taylor,map_one,h0,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_one,
      map_one,add_sub_cancel_right]
  have hw' : (taylor 1 (W^2)).eval 0≠0 := by simp [taylor_apply,eval_comp,hw]
  have hg' : (taylor 1 c.S)^2-taylor 1 (c.P-C c.θ)=C d*taylor 1 (A+C u) := by
    rw [← taylor_pow,← map_sub,show c.S^2-(c.P-C c.θ)=c.S^2-c.P+C c.θ by ring,hg,
      hθ,map_mul,← mul_add,taylor_mul,taylor_C]
  have hh (i : ℕ) :
      (X-1)^i∣A.map π+C (π u)-C z*(X-1)^3*(W^2)^2 ↔
      X^i∣(taylor 1 (A+C u)).map π-C z*X^3*(taylor 1 (W^2))^2 := by
    rw [Local.shift,map_taylor,map_one,Polynomial.map_add,Polynomial.map_C]
    simp only [map_sub,taylor_mul,taylor_pow,taylor_X,taylor_one,taylor_C,map_one,
      add_sub_cancel_right]
  obtain ⟨a,b,L,hp,ha,hL,hdiv⟩ := pull_factor (n:=7) root8 low8 monic8 sq8 gap8
    (image8 π) hm' (Local.shift.mp c.right) hs' hw' hd hz hg'
  have h3 := (hh 6).mp hY
  have he := read_local hw' hdiv h3 (by decide) (by decide)
  rw [coeff_map] at he
  refine ⟨d,u,a,b,A,L,hd,hz,hθ,hg,hp,ha,hL,he.trans_ne h0,?_⟩
  intro h6
  exact hY' ((hh 7).mpr (next_local hw' hdiv h3 (by decide) (by decide)
    (by rw [coeff_map,h6])))

end MF01.LastGate.ContactLift.Quarter
