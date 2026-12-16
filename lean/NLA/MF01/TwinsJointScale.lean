import NLA.MF01.TwinsFifthScale

/-! Choose one joint scale for the top two terms of the complete quotient
and the square of the original scale. At least one normalized term survives. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


lemma joint_scale {s h b : V} (hs : s≠0) :
    ∃ μ u k v : V, μ≠0 ∧ s=μ*u ∧ h=μ*k ∧ b=μ*v ∧
      (π u≠0 ∨ π k≠0 ∨ π v≠0) := by
  classical
  let S : Finset V := {s,h,b}
  obtain ⟨μ,hμ,e⟩ := least S ⟨s,by simp [S]⟩
  obtain ⟨u,hu⟩ := e s (by simp [S])
  obtain ⟨k,hk⟩ := e h (by simp [S])
  obtain ⟨v,hv⟩ := e b (by simp [S])
  have hn : μ≠0 := fun he => hs (by rw [hu,he,zero_mul])
  have unit (x : V) (hx : μ=μ*x) : π x≠0 := by
    have hh : x=1 := mul_left_cancel₀ hn (hx.symm.trans (mul_one _).symm)
    rw [hh,map_one];exact one_ne_zero
  refine ⟨μ,u,k,v,hn,hu,hk,hv,?_⟩
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hμ
  rcases hμ with hh|hh|hh
  · exact .inl (unit u (hh.trans hu))
  · exact .inr (.inl (unit k (hh.trans hk)))
  exact .inr (.inr (unit v (hh.trans hv)))

variable {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {μ u k b α : V} {L M N : V[X]}

structure JointScale (z : Chart r) (I : V[X]) (μ u k v : V) (L : V[X]) : Prop where
  live : μ≠0
  square : z.t^2=μ*u
  top : z.h=μ*k
  marked : π u≠0 ∨ π k≠0 ∨ π v≠0
  full : I=C μ*L
  leading : L.map π=C (π k)*(X^2*(X-1)^2)+C (π v)*(X*(X-1))+
    C (π u*((z.P.map π)^2).coeff 4)*(1-X)

theorem Measured.joint_scale (h : Measured z H j I Z Q w) (hH : H=0) :
    ∃ μ u k v L, JointScale z I μ u k v L := by
  obtain ⟨l,m,T,y,e,d,ha⟩ := h.affine hH
  obtain ⟨μ,u,k,v,hn,hu,hk,hv,hm⟩ :=
    Twins.joint_scale (h:=z.h) (b:=y) (pow_ne_zero 2 z.live)
  let L := C k*quadBase l m^2+C v*quadBase l m+C (u*e)*X+C (u*d)
  refine ⟨μ,u,k,v,L,hn,hu,hk,hm,?_,?_⟩
  · rw [ha.shape,hk,hv,hu];unfold L;simp only [map_mul];ring
  obtain ⟨hl,h0⟩ := ha.basis.linear_zero (z:=z)
  have hd : (quadBase l m).map π=X*(X-1) := by
    simp only [quadBase,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,hl,h0,map_neg,map_one,map_zero]
    ring
  unfold L
  rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,hd,Polynomial.map_C,
    Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,map_mul π,map_mul π,
    ha.slope,ha.constant]
  simp only [map_mul,map_neg];ring

end MF01.LastGate.ContactLift.Ends.Twins
