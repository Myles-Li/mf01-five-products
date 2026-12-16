import NLA.MF01.TwinsOddExact

/-! The entire lower direction at the original scale, uniformly over
both even inputs including the thin right endpoint. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


structure OriginalRows (z : Chart r) : Prop where
  five : AtOrder z.t ((z.P^2).coeff 5) (-3*((z.P.map π)^2).coeff 4)
  seven : AtOrder z.t ((z.P^2).coeff 7) 0
  four : FourLow z z.t z.leftTwo (-z.leftTwo)
  lower : ∃ β, z.b=z.t*β ∧ C (π β)*f.J.map π= -C z.leftTwo*X^2*(X-1)^3
  first : ∃ D : V[X], z.J=C z.t*D ∧ D.map π= -C z.leftTwo*X^2*(X-1)^3

theorem Silent.original [CharP (ResidueField V) 13] (h : Silent z H j I Z Q w)
    (hH : H=0) (h4 : ((z.P.map π)^2).coeff 4≠0) : OriginalRows z := by
  obtain ⟨h5,hl,h7⟩ := h.odd_exact hH h4
  have hr : z.t∣(z.W^2-z.Q).coeff 3 := (dvd_add_right hl.dvd).mp z.lower_sum
  obtain ⟨u,hu⟩ := hr
  have hq := (h.even_form hH h4).2.1
  have hw := (h.right.pure hq).1
  have ht : FourLow z z.t z.leftTwo (π u) := by
    refine ⟨dvd_refl _,⟨_,rfl,?_⟩,hl,⟨_,rfl,?_⟩,⟨u,hu,rfl⟩⟩
    · rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,Chart.leftTwo]
    rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,hw,hq,← pow_mul,
      show (4:ℕ)*2=8 by decide,sub_self,coeff_zero]
  obtain ⟨⟨β,hb,hb'⟩,he⟩ := ht.split
  rw [he] at ht
  refine ⟨h5,h7,ht,⟨β,hb,hb'⟩,C β*f.J,?_,?_⟩
  · rw [Chart.J,hb,map_mul,mul_assoc]
  rw [Polynomial.map_mul,Polynomial.map_C,hb']

end MF01.LastGate.ContactLift.Ends.Twins
