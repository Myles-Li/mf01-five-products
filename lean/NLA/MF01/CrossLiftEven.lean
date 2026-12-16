import NLA.MF01.CrossLiftJetRead

open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [CommRing F]

noncomputable def even (y : F) : F[X] :=
  C (y^12)*X^2-C (6*y^11)*X^4+C (22*y^10)*X^6-C (55*y^9)*X^8+
    C (99*y^8)*X^10-C (132*y^7)*X^12+C (132*y^6)*X^14-C (99*y^5)*X^16+
    C (55*y^4)*X^18-C (22*y^3)*X^20+C (6*y^2)*X^22-C y*X^24

noncomputable def vel (y : F) : F[X] :=
  C (12*y^11)*X^2-C (6*11*y^10)*X^4+C (22*10*y^9)*X^6-C (55*9*y^8)*X^8+
    C (99*8*y^7)*X^10-C (132*7*y^6)*X^12+C (132*6*y^5)*X^14-C (99*5*y^4)*X^16+
    C (55*4*y^3)*X^18-C (22*3*y^2)*X^20+C (6*2*y)*X^22-X^24

noncomputable def odd (y : F) : F[X] :=
  C (2*y^3)*X^7+C (3*y^2)*X^9+C (6*y)*X^11

lemma even_eq (z : F) : entire z=even (z^2) := by
  simp only [entire,pascal,even,← pow_mul]

lemma odd_eq (z : F) : tail z=odd (z^2) := by
  simp only [tail,odd,← pow_mul]

lemma even_map {T : Type*} [CommRing T] (ρ : F →+* T) (y : F) :
    (even y).map ρ=even (ρ y) := by
  simp only [even,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,map_mul ρ,map_ofNat ρ,map_pow ρ]

lemma odd_map {T : Type*} [CommRing T] (ρ : F →+* T) (y : F) :
    (odd y).map ρ=odd (ρ y) := by
  simp only [odd,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,map_mul ρ,map_ofNat ρ,map_pow ρ]

namespace Diff
variable {R T : Type*} [CommRing R] [Field T] {ρ : R →+* T} {σ : R →+* R}
    {d : Diff ρ σ} {y : R} {dy : T}

lemma has.shift {a : R} {x : T} (h : d.has a x) (i : ℕ) :
    d.poly (Polynomial.C a*X^i) (Polynomial.C x*X^i) := by
  simpa only [Polynomial.map_pow,map_X,mul_zero,add_zero] using h.C.mul (d.Xpow i)

lemma has.scale {a : R} {x : T} (h : d.has a x) (n : ℕ) : d.has (n*a) (n*x) := by
  simpa only [zero_mul,zero_add,map_natCast] using (d.nat n).mul h

lemma has.odd (h : d.has y dy) : ∃ v, d.poly (odd y) v :=
  ⟨_,(((h.pow 3).scale 2).shift 7).add (((h.pow 2).scale 3).shift 9) |>.add
    ((h.scale 6).shift 11)⟩

set_option maxHeartbeats 800000 in
lemma has.even (h : d.has y dy) : d.poly (even y) (Polynomial.C dy*vel (ρ y)) := by
  have he := ((h.pow 12).shift 2).sub (((h.pow 11).scale 6).shift 4)
    |>.add (((h.pow 10).scale 22).shift 6) |>.sub (((h.pow 9).scale 55).shift 8)
    |>.add (((h.pow 8).scale 99).shift 10) |>.sub (((h.pow 7).scale 132).shift 12)
    |>.add (((h.pow 6).scale 132).shift 14) |>.sub (((h.pow 5).scale 99).shift 16)
    |>.add (((h.pow 4).scale 55).shift 18) |>.sub (((h.pow 3).scale 22).shift 20)
    |>.add (((h.pow 2).scale 6).shift 22) |>.sub (h.shift 24)
  convert he using 1
  · norm_num [CrossLift.even]
  simp only [vel,map_mul,map_pow,map_ofNat,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

end Diff
end MF01.LastGate.CrossLift
