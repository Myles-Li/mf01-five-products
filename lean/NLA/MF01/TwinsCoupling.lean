import NLA.MF01.TwinsFourLow

/-! Determine the whole leading lower polynomial and couple the second
right cubic with the left quadratic reading. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}
variable {m p q : V}


noncomputable def Chart.leftTwo (z : Chart r) := ((z.U.map π)^2-z.P.map π).coeff 2

noncomputable def innerThree (P U : V[X]) := ((U.map π)^2-P.map π).coeff 3

lemma InnerRight.lower_coeff (a : InnerRight z s P U) (i : ℕ) :
    (z.W^2-z.Q).coeff i=s^(8-i)*(U^2-P).coeff i := by
  rw [coeff_sub,a.quartic.sq_coeff,a.octic.coeff,coeff_sub,show (4:ℕ)+4=8 by decide]
  ring

variable [CharP (ResidueField V) 13]

theorem Rezoom.four_low (a : Rezoom z I s v m p q P U) (h : Silent z H j I Z Q w)
    (hH : H=0) (h4 : ((z.P.map π)^2).coeff 4≠0) :
    FourLow z (s^3*m) (π p*z.leftTwo) (π q*innerThree P U) := by
  have ht := a.balance.fifth.1
  refine ⟨⟨p,ht⟩,?_,?_,?_,?_⟩
  · refine ⟨p*(z.U^2-z.P).coeff 2,by rw [ht,mul_assoc],?_⟩
    rw [map_mul,← coeff_map,Polynomial.map_sub,Polynomial.map_pow,Chart.leftTwo]
  · rw [← mul_assoc];exact a.left_cubic h hH h4
  · refine ⟨p*(z.W^2-z.Q).coeff 2,by rw [ht,mul_assoc],?_⟩
    rw [a.lower_coeff 2,map_mul,map_mul,map_pow,a.small,zero_pow (by decide : 8-2≠(0:ℕ)),
      zero_mul,mul_zero]
  refine ⟨q*(U^2-P).coeff 3,?_,?_⟩
  · rw [a.lower_coeff 3,show (8:ℕ)-3=5 by decide,a.balance.fifth.2,mul_assoc]
  rw [map_mul,← coeff_map,Polynomial.map_sub,Polynomial.map_pow,innerThree]

structure Coupling (z : Chart r) (I : V[X]) (s v m p q : V) (P U : V[X]) : Prop
    extends Rezoom z I s v m p q P U where
  normalized : ∃ β, z.b=s^3*m*β ∧
    C (π β)*f.J.map π= -C (π p*z.leftTwo)*X^2*(X-1)^3
  lower : π q*innerThree P U= -(π p*z.leftTwo)

theorem Rezoom.couple (a : Rezoom z I s v m p q P U) (h : Silent z H j I Z Q w)
    (hH : H=0) (h4 : ((z.P.map π)^2).coeff 4≠0) : Coupling z I s v m p q P U := by
  have he := (a.four_low h hH h4).split
  exact ⟨a,he.1,he.2⟩

end MF01.LastGate.ContactLift.Ends.Twins
