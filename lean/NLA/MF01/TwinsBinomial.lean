import NLA.MF01.TwinsLeftFifth

/-! A first-order right square root in the original valuation ring.
The binomial identity is over the integers; reduction modulo thirteen
is used only through its known divisibility by t squared. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


lemma thirteen_binomial (x y : R) : (13:R)∣(x+y)^13-x^13-y^13 := by
  refine ⟨x^12*y+x*y^12+6*(x^11*y^2+x^2*y^11)+22*(x^10*y^3+x^3*y^10)+
    55*(x^9*y^4+x^4*y^9)+99*(x^8*y^5+x^5*y^8)+132*(x^7*y^6+x^6*y^7),?_⟩
  ring

noncomputable def rightRoot (a b : R) :=
  X*(X+C a)^7+C (7*b)*(X+C a)^6

lemma rightRoot_bound (a b : R) :
    (rightRoot a b).natDegree≤8 ∧ (rightRoot a b).coeff 8=1 := by
  constructor
  · unfold rightRoot;compute_degree
  have hn : (C (7*b)*(X+C a)^6).natDegree≤6 := by compute_degree
  rw [rightRoot,coeff_add,coeff_X_mul,coeff_X_add_C_pow,
    coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 6<8))]
  norm_num

lemma rightRoot_sq {t a β η : R} (ht : 13=t^2*η) :
    C (t^2) ∣ rightRoot a (t*β)^2-X^14*quadBase a (t*β)-
      C (a^13)*(X^3+C a*X^2+C (t*β)*X) := by
  obtain ⟨K,hK⟩ := thirteen_binomial (X : R[X]) (C a)
  have hh : (13:R[X])=C (t^2)*C η := by rw [← map_mul,← ht,map_ofNat]
  rw [hh] at hK
  refine ⟨C η*K*(X^2*(X+C a)+C (t*β)*X)+
    C η*C (t*β)*X*(X+C a)^13+49*C β^2*(X+C a)^12,?_⟩
  unfold rightRoot quadBase
  simp only [map_ofNat,map_mul,map_pow] at hK hh ⊢
  linear_combination (X^2*(X+C a)+C t*C β*X)*hK+
    C t*C β*X*(X+C a)^13*hh

end MF01.LastGate.ContactLift.Ends.Twins
