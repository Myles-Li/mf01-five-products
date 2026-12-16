import NLA.MF01.LiftTests

/-! Connect the non-discrete first-order lemma with both explicit families
of directions. In the ordinary case all amplitudes must vanish. -/
open Polynomial

namespace MF01.Six

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [CharP F 19]
  {P S B L E T W : R[X]} {d : R} (π : R →+* F)

theorem ordinary_lift (h : Six P S B L E) (hu : IsUnit (2:R))
    (ht : T.natDegree ≤ 16) (htop : T.coeff 16 = 1)
    (hd : d ≠ 0) (hw : T^2-P = C d * W) (hπ : π d = 0)
    {c : F} (hc : Terms19.Packed.Sep.quintic 1 c = 0)
    (hs : T.map π = X^5*(X-1)^10*(X-C c))
    {x0 x1 x2 x3 x4 : F}
    (hr : W.map π = C x0*(X^10*(X-1)^20)+C x1*X^19+C x2*(X^4*(X-1)^20*(X-C c)^2)+
        C x3*(X^10*(X-1)^9*(X-C c)^2)+C x4*(X^10*(X-1)*(X-C c)^2)) :
    x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 := by
  obtain ⟨he,hfo⟩ := h.first_order hu ht htop hd hw π hπ
  have hj := (h.map π).degJ
  rw [he,hs] at hj
  rw [hs,hr] at hfo
  exact Ordinary19.obstruction c hc (h.map π).degB (h.map π).topB hj _ _ _ _ _ hfo

theorem special_lift (h : Six P S B L E) (hu : IsUnit (2:R))
    (ht : T.natDegree ≤ 16) (htop : T.coeff 16 = 1)
    (hd : d ≠ 0) (hw : T^2-P = C d * W) (hπ : π d = 0)
    (hs : T.map π = X^6*(X-1)^10)
    {x0 x1 x2 x3 x4 x5 : F}
    (hr : W.map π = C x0*(X^5*(X-1)^20)+C x1*(X^4*(X-1)^20)+C x2*(X^3*(X-1)^20)+
        C x3*X^19+C x4*(X^12*(X-1)^9)+C x5*(X^12*(X-1))) :
    x0=10*x5 ∧ x1=4*x5 ∧ x2=7*x5 ∧ x3=2*x5 ∧ x4=14*x5 := by
  obtain ⟨he,hfo⟩ := h.first_order hu ht htop hd hw π hπ
  have hj := (h.map π).degJ
  rw [he,hs] at hj
  rw [hs,hr] at hfo
  exact Special19.obstruction (h.map π).degB (h.map π).topB hj _ _ _ _ _ _ hfo

end MF01.Six
