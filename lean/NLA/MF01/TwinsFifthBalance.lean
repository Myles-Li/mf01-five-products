import NLA.MF01.TwinsCubeBound

/-! A single choice of m measures the transition at s^5 and covers
the boundary t of order s^3. One of p and q is exactly one. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}
variable {m p q : V}


structure FifthBalance (t s v m p q : V) : Prop where
  cube : t=s^3*v
  main : v=m*p
  other : s^2=m*q
  mark : p=1 ∨ q=1

lemma fifth_balance {t : V} (h : t=s^3*v) : ∃ m p q, FifthBalance t s v m p q := by
  rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total
    v (s^2) with ⟨q,hq⟩|⟨p,hp⟩
  · exact ⟨v,1,q,h,(mul_one _).symm,hq,.inl rfl⟩
  exact ⟨s^2,p,1,h,hp,(mul_one _).symm,.inr rfl⟩

lemma FifthBalance.fifth {t : V} (h : FifthBalance t s v m p q) :
    t=s^3*m*p ∧ s^5=s^3*m*q := by
  constructor
  · rw [h.cube,h.main,mul_assoc]
  rw [mul_assoc,← h.other,← pow_add]

lemma InnerRight.response (a : InnerRight z s P U) (h : Flexible z I)
    (e : FifthBalance z.t s v m p q) :
    Response z I ((s^3*m)^2) ((π p)^2*((z.P.map π)^2).coeff 4)
      ((π q)^2*((P.map π)^2).coeff 6) := by
  apply h
  · exact ⟨p^2,by rw [e.fifth.1,mul_pow],map_pow _ _ _⟩
  refine ⟨q^2*(P^2).coeff 6,?_,?_⟩
  · rw [a.six,show s^10=(s^5)^2 by ring,e.fifth.2,mul_pow,mul_assoc]
  rw [map_mul,map_pow,← coeff_map,Polynomial.map_pow]

lemma InnerRight.seventh (a : InnerRight z s P U) (h : Flexible z I)
    (e : FifthBalance z.t s v m p q) :
    ((P.map π)^2).coeff 7= -2*(π v)^3*((z.P.map π)^2).coeff 4 := by
  obtain ⟨w,hw,hw'⟩ := (a.response h e).right7
  have he : (P^2).coeff 7=v*m^2*w := by
    apply mul_left_cancel₀ (pow_ne_zero 9 a.live)
    rw [← a.seven,hw,e.cube];ring
  have hz : π m*π q=0 := by rw [← map_mul,← e.other,map_pow,a.small];ring
  rw [← Polynomial.map_pow,coeff_map,he,map_mul,map_mul,map_pow,hw',e.main,map_mul]
  linear_combination 3*(π m*π p)*((P.map π)^2).coeff 6*(π m*π q)*hz

end MF01.LastGate.ContactLift.Ends.Twins
