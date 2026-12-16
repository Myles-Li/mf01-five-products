import NLA.MF01.TwinsPureRemainder

/-! Residue zero at s⁶ is insufficient for the middle column. Recover
divisibility over the valuation ring before changing to the common scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable [CharP (ResidueField V) 13]
variable {δ : V}

lemma PureInput.dvd_even (a : PureInput z d) (ht : δ∣z.t^2)
    (hs : δ∣(z.P^2).coeff 6) : δ∣z.P.coeff 6 ∧ δ∣z.P.coeff 2 := by
  obtain ⟨e10,e6⟩ := pure_even_rows z.fitP.degree z.fitP.top (z.exactL 10 (by decide) (by decide))
  obtain ⟨⟨x,hx,_⟩,⟨y,hy,_⟩,⟨u,hu,_⟩,⟨r,hr,_⟩⟩ := a.odd
  obtain ⟨k,hk⟩ := hs
  obtain ⟨w,hw⟩ := ht
  obtain ⟨_,_,ha,hn⟩ := a.pivot
  have h2 := unit_two V (by decide : 2<13)
  have hd := h2.mul ((residue_ne_zero_iff_isUnit _).mp (ha.trans_ne hn))
  rw [hx,hy,hu] at e10
  rw [hk,hr,hx,hu] at e6
  obtain ⟨l,hl⟩ := hd.exists_right_inv
  have h6 : δ∣z.P.coeff 6 := by
    let F := 2*r*x+u^2-z.P.coeff 4*(2*u*y+x^2)
    refine ⟨l*(k-w*F),?_⟩
    unfold F
    linear_combination l*(e6-z.P.coeff 4*e10)-
      l*(2*r*x+u^2-z.P.coeff 4*(2*u*y+x^2))*hw-z.P.coeff 6*hl
  refine ⟨h6,?_⟩
  obtain ⟨c,hc⟩ := h6
  obtain ⟨i,hi⟩ := h2.exists_right_inv
  rw [hc] at e10
  exact ⟨i*(-2*z.P.coeff 4*c-w*(2*u*y+x^2)),
    by linear_combination i*e10-i*(2*u*y+x^2)*hw-z.P.coeff 2*hi⟩

lemma PureInput.dvd_odd (a : PureInput z d) (h6 : δ∣z.P.coeff 6) (h2 : δ∣z.P.coeff 2)
    (hs : z.t*δ∣(z.P^2).coeff 7) : z.t*δ∣z.P.coeff 7 ∧ z.t*δ∣z.P.coeff 3 := by
  have e7 := (odd_system z.fitP.degree z.fitP.top (z.exactL 9 (by decide) (by decide))
    (z.exactL 11 (by decide) (by decide))).2
  have e3 := (pure_odd_rows z.fitP.degree z.fitP.top (z.exactL 9 (by decide) (by decide))
    (z.exactL 11 (by decide) (by decide))).1
  obtain ⟨x,hx,_⟩ := a.odd.1
  obtain ⟨l,hl⟩ := h6
  obtain ⟨u,hu⟩ := h2
  obtain ⟨k,hk⟩ := hs
  obtain ⟨h77,_,_,hn⟩ := a.pivot
  have ht := unit_two V (by decide : 2<13)
  obtain ⟨i,hi⟩ := (ht.mul ((residue_ne_zero_iff_isUnit _).mp (h77.trans_ne hn))).exists_right_inv
  let r := l*((z.P.coeff 6)^2-2*z.P.coeff 4)+u
  have hr : odd75 z.P=δ*r := by unfold odd75 r;rw [hl,hu];ring
  rw [hk,hx,hr] at e7
  have h7 : z.t*δ∣z.P.coeff 7 := ⟨i*(k-2*r*x),by linear_combination -i*e7-z.P.coeff 7*hi⟩
  refine ⟨h7,?_⟩
  obtain ⟨y,hy⟩ := h7
  rw [hx,hl,hy] at e3
  obtain ⟨w,hw⟩ := ht.exists_right_inv
  exact ⟨w*(-2*(x*l+z.P.coeff 4*y)),by linear_combination w*e3-z.P.coeff 3*hw⟩

end MF01.LastGate.ContactLift.Ends.Twins
