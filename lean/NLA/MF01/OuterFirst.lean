import NLA.MF01.OuterJoin

/-! The first interpolation condition, with the same normalization
as the last multiplication. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Outer
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
variable {R : Type*} [CommRing R] [CharP R 13] {φ : V →+* R}
variable {a w r u : V} {c : IntegralUnit V 12 14} {A N : V[X]} {t : ResidueField V}
local notation "π" => residue V

omit [CharP (ResidueField V) 13] in
lemma interp_div (h : Quarter.Layer c a w r u A N) (hw : Window φ a w)
    {H : V[X]} (hx : X^12∣H) (hy : Pair.qy a w∣H-1) :
    X^6*r8 (φ a)∣X^13-H.map φ := by
  apply replace_interp hw.third
  · simpa only [Polynomial.map_pow,Polynomial.map_X] using Polynomial.map_dvd φ hx
  have ht := congrArg (Polynomial.map φ) (big_square h)
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_C,hw.big,
    map_pow,disappears hw.third 13 (by decide),map_zero,zero_mul,sub_eq_zero] at ht
  rw [ht]
  simpa only [Polynomial.map_sub,Polynomial.map_one] using Polynomial.map_dvd φ hy

lemma first_lift (h : Quarter.Layer c a w r u A N) (hw : Window φ a w)
    (ht : t≠0) (ht' : 1+t≠0) (hs : c.reduce.S=Quarter.oct t^2) :
    ∃ (D K : V[X]) (f g : R), c.S=major a w*D+C (a^13)*K ∧
      X^6*r8 (φ a)∣C (10:R)*A.map φ+C (10*φ u)*X^13-
        X^12*(D.map φ)^2*input (φ a) f g := by
  obtain ⟨H,W,he,hx,hy⟩ := get_first h
  have hm : (major a w).Monic := (monic_X.pow 6).mul (Pair.monic_ry a w)
  have hp : (major a w).map π=X^6*(X-1)^8 := by
    rw [major,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Pair.ry0 h.small]
  have hs' : c.S.map π=(major a w).map π*(X+C t)^2 := by
    change c.reduce.S=_
    rw [hs,Quarter.oct,hp]
    ring
  have hc : IsCoprime ((major a w).map π) ((X+C t)^2) := by
    rw [hp]; exact (outside ht ht' 6 8).pow_right
  have hn := (Pair.product_ne hm hp (by decide)).2
  have hφ : φ (a^13)=0 := by rw [map_pow,disappears hw.third 13 (by decide)]
  obtain ⟨D,K,hD,-,-,hW,hZ⟩ := lift_square (pow_ne_zero 13 h.live) hm hn hφ he hs' hc
  rw [major,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,hw.big,
    firstGap,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,hW] at hZ
  obtain ⟨f,g,hN⟩ := hw.upper h
  refine ⟨D,K,f,g,hD,?_⟩
  have hdv := dvd_add hZ (dvd_mul_of_dvd_right (interp_div h hw hx hy) (C (φ u)))
  rw [← hN,map_mul]
  convert dvd_mul_of_dvd_right hdv (C (10:R)) using 1
  ring

end MF01.LastGate.ContactLift.Outer
