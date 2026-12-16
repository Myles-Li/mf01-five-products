import NLA.MF01.TwinsSevenLow

/-! Recover the entire first column and the right cubic at the finer scale.
In particular the inner lower cubic always vanishes in the residue field. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable {δ : V} {x y : ResidueField V}

lemma SevenLow.split (h : SevenLow z δ x y) :
    (∃ D : V[X], z.J=C δ*D ∧ D.map π=pureDir x y) ∧
    AtOrder δ ((z.W^2-z.Q).coeff 3) (-23*x-4*y) := by
  have hh : δ∣z.b := by
    rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total
      δ z.b with hh|⟨a,ha⟩
    · exact hh
    have hu : π a≠0 := by
      intro hz
      have he := ((h.change ha).read (mul_one _).symm).1
      simp only [map_one,one_mul,hz,zero_mul,pureDir,map_zero,neg_zero,add_zero] at he
      exact f.liveJ he
    obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit _).mp hu).exists_right_inv
    exact ⟨v,by rw [ha,mul_assoc,hv,mul_one]⟩
  obtain ⟨β,hβ⟩ := hh
  obtain ⟨he,hy⟩ := h.read hβ
  exact ⟨⟨C β*f.J,by rw [Chart.J,hβ,map_mul,mul_assoc],
    by rw [Polynomial.map_mul,Polynomial.map_C,he]⟩,hy⟩

noncomputable def innerTwo (P U : V[X]) := ((U.map π)^2-P.map π).coeff 2

variable [CharP (ResidueField V) 13]

lemma PureInput.seven_low (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    SevenLow z (z.t*s^6) ((π v)^2*d^2) (innerTwo P U) := by
  obtain ⟨h0,h1,h2,h3⟩ := a.left_fine n
  have hp := Outer.thirteen (R:=ResidueField V)
  refine ⟨h0,h1,?_,?_,?_,?_,?_⟩
  · rw [show (61:ResidueField V)=9 by linear_combination 4*hp];exact h2
  · rw [show (205:ResidueField V)=10 by linear_combination 15*hp];exact h3
  · refine ⟨s^2*z.t^2*(U^2-P).coeff 0,?_,by simp [n.small]⟩
    rw [n.lower_coeff];norm_num;ring
  · refine ⟨s*z.t*(U^2-P).coeff 1,?_,by simp [n.small]⟩
    rw [n.lower_coeff];norm_num;ring
  refine ⟨(U^2-P).coeff 2,?_,?_⟩
  · rw [n.lower_coeff];norm_num;ring
  rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,innerTwo]

theorem PureInput.direction (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    (∃ D : V[X], z.J=C (z.t*s^6)*D ∧ D.map π=pureDir ((π v)^2*d^2) (innerTwo P U)) ∧
    AtOrder (z.t*s) ((U^2-P).coeff 3) (3*((π v)^2*d^2)-4*innerTwo P U) ∧
    innerThree P U=0 := by
  obtain ⟨hD,k,hk,hk'⟩ := (a.seven_low n).split
  have he : (U^2-P).coeff 3=z.t*s*k := by
    apply mul_left_cancel₀ (pow_ne_zero 5 n.live)
    rw [n.lower_coeff,show (8:ℕ)-3=5 by decide] at hk
    linear_combination hk
  refine ⟨hD,⟨k,he,?_⟩,?_⟩
  · rw [hk'];linear_combination -2*((π v)^2*d^2)*(Outer.thirteen (R:=ResidueField V))
  rw [innerThree,← Polynomial.map_pow,← Polynomial.map_sub,coeff_map,he,map_mul,map_mul,
    n.small,mul_zero,zero_mul]

end MF01.LastGate.ContactLift.Ends.Twins
