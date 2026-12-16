import NLA.MF01.TwinsDeepMinors

/-! The middle column has the same local weights as the two outer
columns after adding the normalized endpoint value on the right. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {B S A D : V[X]} {t x y : V} {k : ℕ}

lemma Window.value_jets (h : Window k t S B I Z A D) (hk : 3<k)
    (hx : I.coeff 0=t^2*x) (hy : I.coeff 1=t*y) :
    ∃ L : V[X], ∀ i, i≤3 → Z.coeff i=t^(3-i)*L.coeff i := by
  obtain ⟨F,hF,_⟩ := Window.tail t I
  let W := C x+C y*X+X^2*F.comp (C t*X)
  have hw : I.comp (C t*X)=C (t^2)*W := by
    rw [hF,hx,hy];unfold W;simp only [map_mul,map_pow];ring
  refine ⟨A^2-D*W,?_⟩
  intro i hi
  have he := X_pow_dvd_iff.mp h.contact i (by omega)
  rw [coeff_sub,sub_eq_zero] at he
  have hu := congrArg (fun a => a*t^i) he
  rw [← comp_C_mul_X_coeff,← comp_C_mul_X_coeff,pow_comp,h.top,mul_pow,← map_pow,
    mul_comp,C_comp,add_comp,mul_comp,h.bot,hw,mul_mul_mul_comm (C (t^4)) D,← map_mul,
    mul_comp,C_comp,coeff_C_mul,coeff_C_mul,coeff_add,coeff_C_mul,coeff_C_mul,
    comp_C_mul_X_coeff] at hu
  apply mul_right_cancel₀ (pow_ne_zero i h.live)
  rw [mul_right_comm (t^(3-i)),← pow_add,Nat.sub_add_cancel hi,coeff_sub]
  apply mul_left_cancel₀ (pow_ne_zero 13 h.live)
  linear_combination -hu

structure ValueJets (Z : V[X]) (t w : V) (L R : V[X]) : Prop where
  left : ∀ i, i≤3 → Z.coeff i=t^(3-i)*L.coeff i
  right : ∀ i, i≤3 → (taylor 1 Z+C w).coeff i=t^(3-i)*R.coeff i

lemma Measured.middle_jets (h : Measured z H j I Z Q w) :
    ∃ L R, ValueJets Z z.t w L R := by
  obtain ⟨x,y,u,v,e⟩ := h.endpoints
  obtain ⟨A,D,hA,_,hD,_⟩ := z.zoom_left
  obtain ⟨N,M,hN,_,hM,_⟩ := z.zoom_right
  have hl : Window 12 z.t c.S c.B I Z A D := by
    refine ⟨z.live,hA,hD,?_⟩
    rw [← h.full.quotient,← z.gap_eq,sub_sub_cancel];exact c.left
  have hr : Window 14 z.t (taylor 1 c.S) (taylor 1 c.B) (taylor 1 I)
      (taylor 1 Z+C w) N M := by
    refine ⟨z.live,hN,hM,?_⟩
    have ht : c.P-C c.θ=c.S^2-C (z.t^10)*(c.B*I+C (z.t^3)*(Z+C w)) := by
      rw [mul_add (C (z.t^3)),← add_assoc,← h.full.quotient,mul_add (C (z.t^10)),
        ← sub_sub,← z.gap_eq,sub_sub_cancel,h.full.endpoint]
      simp only [map_mul,map_pow];ring
    have hh := Local.shift.mp c.right
    rw [ht,map_sub,taylor_pow,taylor_mul,taylor_C,map_add,taylor_mul,taylor_mul,
      taylor_C,map_add,taylor_C] at hh
    exact hh
  obtain ⟨L,hL⟩ := hl.value_jets (by decide) e.left.constant e.left.linear
  obtain ⟨R,hR⟩ := hr.value_jets (by decide) e.right.constant e.right.linear
  exact ⟨L,R,hL,hR⟩

end MF01.LastGate.ContactLift.Ends.Twins
