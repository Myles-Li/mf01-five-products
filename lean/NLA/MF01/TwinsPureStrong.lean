import NLA.MF01.TwinsPureDvd

/-! A stronger pair of divisibilities for the short remainder. -/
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

theorem PureInput.strong (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    let M := short z.P%ₘz.U
    (s^3*m)^2∣M.coeff 2 ∧ z.t*(s^3*m)^2∣M.coeff 3 := by
  let δ := (s^3*m)^2
  have ht : z.t^2=δ*p^2 := by rw [n.balance.fifth.1,mul_pow]
  obtain ⟨h6,h2⟩ := a.dvd_even ⟨_,ht⟩ n.data.left6.dvd
  obtain ⟨h7,h3⟩ := a.dvd_odd h6 h2 n.data.left7.dvd
  obtain ⟨x,hx⟩ := h6
  obtain ⟨y,hy⟩ := h2
  obtain ⟨r,hr⟩ := h7
  obtain ⟨l,hl⟩ := h3
  obtain ⟨u,hu,_⟩ := a.odd.2.2.2
  obtain ⟨k,hk,_⟩ := (a.quartic n).2.2
  obtain ⟨i,hi⟩ := (unit_two V (by decide : 2<13)).exists_right_inv
  obtain ⟨e7,e6,_⟩ := quartic_three z.fitU.degree z.fitU.top z.stepL
  have hc : z.U.coeff 3=z.t*δ*(r*i) := by
    rw [hr] at e7
    linear_combination i*e7-z.U.coeff 3*hi
  have hb : z.U.coeff 2=δ*((x-z.t^2*δ*(r*i)^2)*i) := by
    rw [hx,hc] at e6
    linear_combination i*e6-z.U.coeff 2*hi
  let b := (x-z.t^2*δ*(r*i)^2)*i
  let T := shortQuot z.P z.U
  obtain ⟨hm,hn⟩ := stretch_monic z.fitU
  obtain ⟨e3,e2,_,_⟩ := short_high z.P hm hn
  obtain ⟨q₁,hq₁,_⟩ := (a.tail n).2.1
  obtain ⟨q₃,hq₃,_⟩ := n.data.left7
  obtain ⟨w,hw,_⟩ := n.data.left6
  have t3 : T.coeff 3=z.t*δ*q₃ := e3.trans hq₃
  let q₂ := w-z.t^2*δ*(r*i)*q₃
  have t2 : T.coeff 2=δ*q₂ := by
    rw [e3,hq₃,hw,hc] at e2
    unfold q₂;linear_combination e2
  obtain ⟨_,_,m2,m3⟩ := short_low z.P z.U
  change z.U.coeff 2=δ*b at hb
  change T.coeff 1=z.t*q₁ at hq₁
  simp only [sq z.P,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,
    zero_add,hu,hy,hl,hc,hb,hk,show shortQuot z.P z.U=T from rfl,hq₁,t2,t3] at m2 m3
  refine ⟨⟨2*z.P.coeff 0*y+p^2*u^2-(z.U.coeff 0*q₂+p^2*k*q₁+b*T.coeff 0),?_⟩,
    ⟨2*(z.P.coeff 0*l+u*y)-(z.U.coeff 0*q₃+k*q₂+b*q₁+r*i*T.coeff 0),?_⟩⟩
  · linear_combination m2+(u^2-k*q₁)*ht
  linear_combination m3

end MF01.LastGate.ContactLift.Ends.Twins
