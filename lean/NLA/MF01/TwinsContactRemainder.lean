import NLA.MF01.TwinsContactVariation

/-! Read the residual polynomial down to the first variation, retaining
the degree-two and degree-three data of the middle column. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {S B A D P U W K M N T L : V[X]} {t x y a : V} {k : ℕ}
variable {s d : ResidueField V}

lemma magnify_quotient (ht : π t=0) (hx : I.coeff 0=t^2*x) (hy : I.coeff 1=t*y) :
    ∃ E : V[X], I.comp (C t*X)=C (t^2)*(mainThree x y (I.coeff 2)+C t*E) ∧
      E.map π=C (π (I.coeff 3))*X^3 := by
  have hh : X^2∣I-C (I.coeff 0)-C (I.coeff 1)*X := by
    apply X_pow_dvd_iff.mpr
    intro i hi'
    interval_cases i <;> simp [coeff_C]
  obtain ⟨F,hF⟩ := hh
  have he : I=C (I.coeff 0)+C (I.coeff 1)*X+X^2*F := by linear_combination hF
  have hf (i : ℕ) : F.coeff i=I.coeff (i+2) := by
    rw [he]
    simp only [coeff_add,coeff_X_pow_mul,coeff_C_mul,coeff_C,coeff_X,if_neg
      (by omega : i+2≠0),if_neg (by omega : 1≠i+2),mul_zero,zero_add]
  obtain ⟨N,hN,hn⟩ := shrink_first ht F
  refine ⟨X^2*N,?_,?_⟩
  · have ha := congrArg (fun Q : V[X] => Q.comp (C t*X)) he
    simp only [add_comp,mul_comp,pow_comp,X_comp,C_comp,hN,hf 0,hx,hy] at ha
    rw [ha,mainThree];simp only [map_mul,map_pow];ring
  rw [Polynomial.map_mul,hn,hf,Polynomial.map_pow,Polynomial.map_X];ring

noncomputable def uncorrected (P U : V[X]) (x y a : V) :=
  P^2-U*mainThree x y a

noncomputable def drift (P U : V[X]) (x y a : V) (s d i : ResidueField V) :=
  ((uncorrected P U x y a).map π+3*(P.map π)^2)*(C d+C s*X)-U.map π*C i*X^3

structure ContactRows (t x y : V) (P U I Z : V[X]) (s d : ResidueField V) : Prop where
  move : ∃ N : V[X], N.map π=drift P U x y (I.coeff 2) s d (π (I.coeff 3)) ∧
    let R := uncorrected P U x y (I.coeff 2)
    Z.coeff 2=t*(R.coeff 2+t*N.coeff 2) ∧ Z.coeff 3=R.coeff 3+t*N.coeff 3 ∧
    R.coeff 5+t*N.coeff 5=t^2*Z.coeff 5 ∧ R.coeff 6+t*N.coeff 6=t^3*Z.coeff 6

lemma Variation.contact (a₀ : Variation t A D P U s d)
    (h : Window k t S B I Z A D) (hk : 6<k) (ht : π t=0)
    (hx : I.coeff 0=t^2*x) (hy : I.coeff 1=t*y) : ContactRows t x y P U I Z s d := by
  obtain ⟨E,he,he'⟩ := magnify_quotient ht hx hy
  obtain ⟨⟨G,hG,hg⟩,⟨M,hM,hm⟩⟩ := a₀
  let R := uncorrected P U x y (I.coeff 2)
  let F := mainThree x y (I.coeff 2)
  let N := G-M*F-D*E
  have hn : A^2-D*(F+C t*E)=R+C t*N := by
    unfold N R F uncorrected
    rw [hG,hM];ring
  have hr (i : ℕ) (hi : 1 ≤ i) (hi' : i<k) :
      t^2*(R.coeff i+t*N.coeff i)=t^(i-1)*Z.coeff i := by
    have hv := h.row i hi hi'
    change I.comp (C t*X)=C (t^2)*(F+C t*E) at he
    rw [he,mul_left_comm,coeff_C_mul] at hv
    rw [← coeff_C_mul,← coeff_add,← hn,coeff_sub]
    linear_combination -hv
  constructor
  refine ⟨N,?_,?_,?_,?_,?_⟩
  · unfold N F drift uncorrected
    rw [hM]
    simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_C,hg,hm,he',ht,map_zero]
    ring
  · apply mul_left_cancel₀ h.live
    linear_combination -hr 2 (by decide) (by omega)
  · apply mul_left_cancel₀ (pow_ne_zero 2 h.live)
    linear_combination -hr 3 (by decide) (by omega)
  · apply mul_left_cancel₀ (pow_ne_zero 2 h.live)
    linear_combination hr 5 (by decide) (by omega)
  apply mul_left_cancel₀ (pow_ne_zero 2 h.live)
  linear_combination hr 6 (by decide) (by omega)

end MF01.LastGate.ContactLift.Ends.Twins
