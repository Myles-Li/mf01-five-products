import NLA.MF01.TwinsLowerAt

/-! The normalization of the lower link follows from four local readings.
An earlier normalization would contradict primitivity. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}
variable {m p q : V}


structure FourLow (z : Chart r) (δ : V) (x y : ResidueField V) : Prop where
  time : δ∣z.t
  left2 : AtOrder δ (z.t*(z.U^2-z.P).coeff 2) x
  left3 : AtOrder δ ((z.U^2-z.P).coeff 3) (5*x)
  right2 : AtOrder δ (z.t*(z.W^2-z.Q).coeff 2) 0
  right3 : AtOrder δ ((z.W^2-z.Q).coeff 3) y

lemma FourLow.change {d a : V} (h : FourLow z δ x y) (he : δ=d*a) :
    FourLow z d (π a*x) (π a*y) := by
  refine ⟨(show d∣δ from ⟨a,he⟩).trans h.time,h.left2.change he,?_,?_,h.right3.change he⟩
  · rw [mul_left_comm];exact h.left3.change he
  simpa only [mul_zero] using h.right2.change he

lemma FourLow.read {β : V} (h : FourLow z δ x y) (hb : z.b=δ*β) :
    C (π β)*f.J.map π= -C x*X^2*(X-1)^3 ∧ y= -x := by
  have ht : δ≠0 := fun hz => f.hb (by rw [z.lower,hb,hz,zero_mul,zero_mul])
  have h1 : C z.b*r.lower.T=C δ*(C β*r.lower.T) := by rw [hb,map_mul,mul_assoc]
  have h2 : taylor 1 (C z.b*r.lower.D)=C δ*taylor 1 (C β*r.lower.D) := by
    rw [hb,map_mul C,mul_assoc,taylor_mul,taylor_C]
  have hl := z.lowL.lower_at ht h.time h1 ((natDegree_C_mul_le _ _).trans_lt r.lower.degT)
    h.left2 h.left3
  have hr := z.lowR.lower_at ht h.time h2
    (by rw [natDegree_taylor];exact (natDegree_C_mul_le _ _).trans_lt r.lower.degD)
    h.right2 h.right3
  rw [Polynomial.map_mul,Polynomial.map_C] at hl
  rw [map_taylor,map_one,Polynomial.map_mul,Polynomial.map_C,map_zero,zero_mul,zero_add] at hr
  have hy := congrArg (taylor (-1:ResidueField V)) hr
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C,taylor_pow,taylor_X,
    map_neg,map_one,← sub_eq_add_neg] at hy
  apply lower_five_shape ((natDegree_C_mul_le _ _).trans f.degreeJ)
  · rw [← hl];exact multiply_condition (π β) r.lowerL
  rw [← hy];exact multiply_condition (π β) r.lowerR

lemma FourLow.split (h : FourLow z δ x y) :
    (∃ β, z.b=δ*β ∧ C (π β)*f.J.map π= -C x*X^2*(X-1)^3) ∧ y= -x := by
  have hh : δ∣z.b := by
    rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total
      δ z.b with hh|⟨a,ha⟩
    · exact hh
    have hu : π a≠0 := by
      intro hz
      have he := ((h.change ha).read (mul_one _).symm).1
      rw [map_one,map_one,one_mul,hz,zero_mul,map_zero,neg_zero,zero_mul,zero_mul] at he
      exact f.liveJ he
    obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit _).mp hu).exists_right_inv
    exact ⟨v,by rw [ha,mul_assoc,hv,mul_one]⟩
  obtain ⟨β,hβ⟩ := hh
  exact ⟨⟨β,hβ,(h.read hβ).1⟩,(h.read hβ).2⟩

end MF01.LastGate.ContactLift.Ends.Twins
