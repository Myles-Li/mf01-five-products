import NLA.MF01.ExtraElim7

/-! The cutoff ideal is the maximal ideal times a common principal ideal.
Its use requires no hypothesis on the rank of the value group. -/

open Polynomial IsLocalRing
namespace MF01.Extra7

variable {R : Type*} [CommRing R] [IsDomain R] [PreValuationRing R]
  {u w v g d : R}

def cutoff (d : R) := Ideal.span {d} * maximalIdeal R

lemma survive (hd : d ≠ 0) : Ideal.Quotient.mk (cutoff d) d ≠ 0 := by
  intro h
  obtain ⟨x,hx,he⟩ := Ideal.mem_span_singleton_mul.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h1 := mul_left_cancel₀ hd (he.trans (mul_one d).symm)
  exact one_ne_zero (by simpa only [h1,map_one] using (residue_eq_zero_iff _).mpr hx :
    (1:ResidueField R)=0)

lemma mixed (hd : d ≠ 0) (hu : residue R u = 0) (h7 : d ∣ u^7) (h2 : d ∣ w^2) :
    u^4*w ∈ cutoff d := by
  obtain ⟨y,hy⟩ := h7
  obtain ⟨z,hz⟩ := h2
  have he : (u^4*w)^2 = d^2*(u*y*z) := by
    calc
      _ = u*u^7*w^2 := by ring
      _ = _ := by rw [hy,hz];ring
  rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing R)).total
      d (u^4*w) with ⟨a,ha⟩ | ⟨a,ha⟩
  · rw [ha,mul_pow] at he
    have eqn := congrArg (residue R) (mul_left_cancel₀ (pow_ne_zero 2 hd) he)
    simp only [map_pow,map_mul,hu,zero_mul] at eqn
    exact Ideal.mem_span_singleton_mul.mpr ⟨a,
      (residue_eq_zero_iff _).mp (eq_zero_of_pow_eq_zero eqn),ha.symm⟩
  · have hn : u^4*w ≠ 0 := left_ne_zero_of_mul (ha ▸ hd : u^4*w*a ≠ 0)
    rw [ha,mul_pow (u^4*w),mul_assoc] at he
    have eqn := congrArg (residue R) (mul_left_cancel₀ (pow_ne_zero 2 hn)
      ((mul_one ((u^4*w)^2)).trans he))
    simp only [map_one,map_mul,map_pow,hu,zero_mul,mul_zero] at eqn
    exact (one_ne_zero eqn).elim

lemma quotient_point (hd : d ≠ 0)
    (hu : residue R u=0) (hw : residue R w=0) (hv : residue R v=0)
    (hg : residue R g=0) (hs : residue R 7=0)
    (du : d ∣ u^7) (dw : d ∣ w^2) (dv : d ∣ v) (dg : d ∣ g) (ds : d ∣ 7) :
    let f := Ideal.Quotient.mk (cutoff d)
    ∃ p : Point (R ⧸ cutoff d), p.u = f u ∧ p.w = f w ∧ p.v = f v ∧ p.g = f g := by
  let f := Ideal.Quotient.mk (cutoff d)
  have prod {a b : R} (ha : d ∣ a) (hb : residue R b=0) :
      f a * f b = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_mul (Ideal.mem_span_singleton.mpr ha) ((residue_eq_zero_iff _).mp hb))
  have h4 : f u ^ 4 * f w = 0 := by
    rw [← map_pow,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mixed hd hu du dw)
  refine ⟨⟨f u,f w,f v,f g,?_,h4,?_,?_,?_,?_,?_,?_,prod dv hv,prod dv hg,prod dg hg,
    ?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · rw [show 8=7+1 from rfl,pow_succ,← map_pow]; exact prod du hu
  · rw [mul_comm,← map_pow];exact prod dw hu
  · rw [show 3=2+1 from rfl,pow_succ,← map_pow];exact prod dw hw
  · rw [mul_comm];exact prod dv hu
  · rw [mul_comm];exact prod dg hu
  · rw [mul_comm];exact prod dv hw
  · rw [mul_comm];exact prod dg hw
  · simpa only [map_ofNat] using prod ds hs
  · simpa only [map_ofNat] using prod ds hu
  · simpa only [map_ofNat] using prod ds hw
  · simpa only [map_ofNat] using prod ds hv
  · simpa only [map_ofNat] using prod ds hg

variable {S B L E : R[X]}

theorem no_lift (hu : residue R u=0) (hw : residue R w=0) (hv : residue R v=0)
    (hg : residue R g=0) (hs : residue R 7=0) (h2 : IsUnit (2:R)) (hn : g ≠ 0)
    {r s t : R} (hr : r = 4+u) (hs' : s = 3*(5+u)^2+v-r)
    (ht : t = 6+u-u^2+w-s)
    (h : Six (X^21*Hermite7.cubic r s t*(X+1)^8+C g*Hermite7.H 1) S B L E) :
    False := by
  let xs := [u^7,w^2,v,g,7]
  obtain ⟨d,hmem,hdiv⟩ := Truncated19.choose_common xs (by simp [xs])
  have du := hdiv (u^7) (by simp [xs])
  have dw := hdiv (w^2) (by simp [xs])
  have dv := hdiv v (by simp [xs])
  have dg := hdiv g (by simp [xs])
  have ds := hdiv 7 (by simp [xs])
  have hd : d ≠ 0 := by intro e;rw [e,zero_dvd_iff] at dg;exact hn dg
  let f := Ideal.Quotient.mk (cutoff d)
  obtain ⟨p,hpu,hpw,hpv,hpg⟩ := quotient_point hd hu hw hv hg hs du dw dv dg ds
  have hu2 : IsUnit (2 : R ⧸ cutoff d) := by simpa only [map_ofNat] using h2.map f
  have hp := input_identity p
  have hp' : pol p input = (X^21*Hermite7.cubic r s t*(X+1)^8+C g*Hermite7.H 1).map f := by
    rw [hp,ht,hs',hr,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_add,
      Polynomial.map_X,Polynomial.map_one,Polynomial.map_C,Hermite7.H_map,
      map_one]
    simp only [Hermite7.cubic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C]
    simp only [hpu,hpw,hpv,hpg,map_sub f,map_add f,map_pow f,map_mul f,map_ofNat f]
    rfl
  have hh := h.map f
  rw [← hp'] at hh
  obtain ⟨zv,zu,zw,zg,z7⟩ := vanish p hu2 hh
  rw [hpu,← map_pow] at zu
  rw [hpw,← map_pow] at zw
  rw [hpv] at zv
  rw [hpg] at zg
  apply survive hd
  change f d = 0
  simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with h'|h'|h'|h'|h' <;> refine (congrArg f h').trans ?_
  · exact zu
  · exact zw
  · exact zv
  · exact zg
  · rw [map_ofNat];exact z7


open Hermite7
variable {V : ValuationSubring Hermite19.K} [CharP (ResidueField V) 7]
local notation "π" => residue V

theorem avoid_extra (y : Input V) (hz : y.z=1) (hg : π y.g=0)
    (hr : π y.r=4) (hs : π y.s=1) (ht : π y.t=5) : False := by
  let a := y.r-4
  let b := y.r+y.s-3*(5+a)^2
  let c := y.s+y.t-6-a+a^2
  have h7 : (7 : ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField V) 7
  have ha : π a = 0 := by rw [show a = y.r-4 from rfl,map_sub,hr,map_ofNat,sub_self]
  have hb : π b = 0 := by
    dsimp only [b]
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,ha,hr,hs]
    linear_combination (-10)*h7
  have hc : π c = 0 := by
    dsimp only [c]
    simp only [map_add,map_sub,map_pow,map_ofNat,ha,hs,ht]
    ring
  have h := y.rows
  rw [hz,map_one] at h
  apply no_lift ha hc hb hg (by rw [map_ofNat,h7]) (Hermite7.two V) y.hg _ _ _ h
  · dsimp [a];ring
  · dsimp [b];ring
  · dsimp [c];ring

end MF01.Extra7
