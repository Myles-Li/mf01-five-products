import NLA.MF01.TwinsPureStrong

/-! Reconcile the two integral readings before any division in the
residue field. In the singular case both target expressions are zero. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

lemma reconcile {η x y : V} {α : ResidueField V} (hn : η≠0) (hv : v=m*p)
    (he : x=η*m^2*y) (h : AtOrder η x ((π v)^2*α)) :
    π v*π y=π m*(π p)^3*α := by
  have hh := h.unique (show AtOrder η x (π (m^2*y)) from ⟨_,by rw [he,mul_assoc],rfl⟩) hn
  rw [hv,map_mul,map_mul,map_pow] at hh
  rw [hv,map_mul]
  by_cases hm : π m=0
  · rw [hm];ring
  apply mul_left_cancel₀ hm
  linear_combination -π p*hh

theorem PureInput.left_lift [CharP (ResidueField V) 13] (a : PureInput z d)
    (n : Rezoom z I s v m p q P U) :
    ∃ D : V[X], z.liftL=C (s^9*m^2)*D ∧
      D.map π=C (π m*(π p)^3*d^4)*(10-X-X^2+9*X^3) := by
  let M := short z.P%ₘz.U
  obtain ⟨h0,⟨x,hx,hx'⟩,h2,h3⟩ := a.short_rem n
  obtain ⟨⟨y,hy⟩,⟨u,hu⟩⟩ := a.strong n
  have h2' : π v*π y=π m*(π p)^3*(-d^4) := by
    apply reconcile (η:=s^6) (x:=M.coeff 2) (pow_ne_zero _ n.live) n.balance.main
    · rw [hy];ring
    convert h2 using 1;ring
  have h3' : π v*π u=π m*(π p)^3*(9*d^4) := by
    apply reconcile (η:=z.t*s^6) (x:=M.coeff 3) (mul_ne_zero z.live (pow_ne_zero _ n.live)) n.balance.main
    · rw [hu];ring
    convert h3 using 1;ring
  let D := C (m*p^3*M.coeff 0)+C (m*p^3*x)*X+C (v*y)*X^2+C (v*u)*X^3
  refine ⟨D,?_,?_⟩
  · simp only [Chart.liftL,thirdLift,pack,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,hx,hy,hu]
    unfold D M
    simp only [map_mul,map_pow]
    have he := congrArg (C : V →+* V[X]) n.balance.scales.1
    have hf := congrArg (C : V →+* V[X]) n.balance.cube
    simp only [map_mul,map_pow] at he hf
    linear_combination (C ((short z.P%ₘz.U).coeff 0)+C x*X)*he+
      C s^6*C m^2*(C y*X^2+C u*X^3)*hf
  unfold D M
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_X,map_mul π,map_pow π,h0,hx',h2',h3']
  simp only [map_mul,map_pow,map_neg,map_ofNat];ring

end MF01.LastGate.ContactLift.Ends.Twins
