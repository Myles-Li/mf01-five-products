import NLA.MF01.TwinsPureNoCube

/-! Homogeneous coefficients of the two high quadratic inputs. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

variable [CharP F 13]

lemma ShortTwo.axis (a : ShortTwo P U 0 y) :
    P.coeff 0=9*y^4 ∧ P.coeff 1=0 ∧ P.coeff 2=9*y^3 ∧
    P.coeff 3=0 ∧ P.coeff 4=8*y^2 ∧ P.coeff 5=0 ∧
    P.coeff 6=7*y ∧ P.coeff 7=0 ∧ U.coeff 0=6*y^2 ∧
    U.coeff 1=0 ∧ U.coeff 2=10*y ∧ U.coeff 3=0 := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,u0,u1,u2,u3⟩ := a.raw
  have hp := Outer.thirteen (R:=F)
  simp only [p0,p1,p2,p3,p4,p5,p6,p7,u0,u1,u2,u3]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination 2*y^4*hp
  · simp
  · linear_combination 2*y^3*hp
  · simp
  · linear_combination 1*y^2*hp
  · simp
  · simp
  · simp
  · linear_combination 3*y^2*hp
  · simp
  · simp
  · simp

lemma ShortTwo.inclined (a : ShortTwo P U x (6*x^2)) :
    P.coeff 0=6*x^8 ∧ P.coeff 1=2*x^7 ∧ P.coeff 2=x^6 ∧
    P.coeff 3=0 ∧ P.coeff 4=4*x^4 ∧ P.coeff 5=x^3 ∧
    P.coeff 6=11*x^2 ∧ P.coeff 7=7*x ∧ U.coeff 0=12*x^4 ∧
    U.coeff 1=10*x^3 ∧ U.coeff 2=x^2 ∧ U.coeff 3=10*x := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,u0,u1,u2,u3⟩ := a.raw
  have hp := Outer.thirteen (R:=F)
  simp only [p0,p1,p2,p3,p4,p5,p6,p7,u0,u1,u2,u3]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination 7272*x^8*hp
  · linear_combination 2927*x^7*hp
  · linear_combination 1212*x^6*hp
  · linear_combination 357*x^5*hp
  · linear_combination 109*x^4*hp
  · linear_combination 22*x^3*hp
  · linear_combination 4*x^2*hp
  · trivial
  · linear_combination 306*x^4*hp
  · linear_combination 50*x^3*hp
  · linear_combination 8*x^2*hp
  · trivial

omit [CharP F 13] in
lemma rho_high (hu : U.Monic) (hd : U.natDegree=4) (h7 : (P^2).coeff 7=0) :
    rho P U=(P^2).coeff 3-U.coeff 1*(P^2).coeff 6-
      U.coeff 2*((P^2).coeff 5-U.coeff 3*(P^2).coeff 6)-
      U.coeff 3*((P^2).coeff 4-U.coeff 3*((P^2).coeff 5-U.coeff 3*(P^2).coeff 6)-
        U.coeff 2*(P^2).coeff 6) := by
  obtain ⟨e3,e2,e1,e0⟩ := short_high P hu hd
  rw [rho,(short_low P U).2.2.2,e0,e1,e2,e3,h7];ring

end MF01.LastGate.ContactLift.Ends.Twins
