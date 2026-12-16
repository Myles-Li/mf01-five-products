import NLA.MF01.TwinsHighReduced

/-! A quadratic identity over a valuation ring. Comparing the unknown
entry with t, then cancelling t², gives the stronger zero at order t. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V
variable {a b c d e f t : V}

lemma deep_minor [CharP (ResidueField V) 13] (ht : t≠0) (hs : π t=0)
    (ha : π a≠0) (hc : π c≠0) (hf : π f=0)
    (h : t^4*(a*d-c*b)^2-4*(a*e-t*f*b)*(t*f*d-c*e)=0) :
    AtOrder t e 0 := by
  have h4 : (4:ResidueField V)≠0 := by
    rw [show (4:ResidueField V)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  have kill (δ k u : V) (hn : δ≠0) (hk : t=δ*k) (hu : e=δ*u) : π u=0 := by
    have he : t^2*k^2*(a*d-c*b)^2-4*(a*u-k*f*b)*(k*f*d-c*u)=0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hn)
      rw [hk,hu] at h
      rw [hk]
      linear_combination h
    have hh := congrArg π he
    simp only [map_sub,map_mul,map_pow,map_zero,map_ofNat,hs,hf,
      zero_pow (by decide : (2:ℕ)≠0),zero_mul,mul_zero,sub_zero,zero_sub,neg_eq_zero] at hh
    by_contra hv
    exact mul_ne_zero (mul_ne_zero h4 (mul_ne_zero ha hv))
      (neg_ne_zero.mpr (mul_ne_zero hc hv)) hh
  rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total t e with
    ⟨u,hu⟩|⟨k,hk⟩
  · exact ⟨u,hu,kill t 1 u ht (mul_one _).symm hu⟩
  have hn : e≠0 := fun hz => ht (by rw [hk,hz,zero_mul])
  have hh := kill e k 1 hn hk (mul_one _).symm
  exact (one_ne_zero ((map_one π).symm.trans hh)).elim

lemma Common.deep_transverse [CharP (ResidueField V) 13]
    {A E Q : Row → V} {l : V} {x y : ResidueField V}
    (h : Common A E Q 1 1) (ht : t≠0) (hs : π t=0)
    (ha : AtOrder t (tilt l A .fifth) x) (hb : t^2∣transverse l A)
    (hq : AtOrder t (tilt l Q .fifth) y) (hr : t^2∣transverse l Q)
    (hx : x≠0) (hy : y≠0) (hf : π (tilt l E .fifth)=0) :
    AtOrder t (transverse l E) 0 := by
  let f (i : Row) := (⟨tilt l A i,tilt l E i,tilt l Q i⟩ : Quad V)
  let g := (⟨transverse l A,transverse l E,transverse l Q⟩ : Quad V)
  obtain ⟨u,v,hn,he⟩ := h
  have h5 : (f .fifth).atPair u v=0 := by
    simp only [f,Quad.atPair,tilt]
    linear_combination he .fifth-3*l*he .sixth
  have h3 : g.atPair u v=0 := by
    simp only [g,Quad.atPair,transverse,tilt]
    linear_combination he .skew+6*he .fifth+(10*l^3-18*l)*he .sixth
  obtain ⟨a,ha,ha'⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc,hc'⟩ := hq
  obtain ⟨d,hd⟩ := hr
  have hz := resultant_zero hn h5 h3
  simp only [resultant2,f,g,ha,hb,hc,hd] at hz
  have hh : t^4*(a*d-c*b)^2-
      4*(a*transverse l E-t*tilt l E .fifth*b)*(t*tilt l E .fifth*d-c*transverse l E)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination hz
  exact deep_minor ht hs (ha'.trans_ne hx) (hc'.trans_ne hy) hf hh

end MF01.LastGate.ContactLift.Ends.Twins
