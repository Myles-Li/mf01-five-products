import NLA.MF01.TwinsDisplacements

/-! Directly read the global lower discrepancy in the two physical
coordinate systems. No hypothesis on the vanishing of either error. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

section
variable {A D B S J : V[X]} {t : V}

lemma lower_window (ht : t≠0) (hs : S.comp (C t*X)=C (t^8)*A)
    (hb : B.comp (C t*X)=C (t^4)*D) (he : B^2-S=C (t^5)*J) :
    J.comp (C t*X)=C (t^3)*(D^2-A) := by
  have hh := congrArg (fun F : V[X] => F.comp (C t*X)) he
  rw [sub_comp,pow_comp,hs,hb,mul_comp,C_comp] at hh
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 5 ht))
  simp only [map_pow] at hh ⊢
  linear_combination -hh

lemma lower_coefficients (ht : t≠0) (he : J.comp (C t*X)=C (t^3)*A)
    (i : ℕ) (hi : i≤3) : J.coeff i=t^(3-i)*A.coeff i := by
  have hh := congrArg (fun F : V[X] => F.coeff i) he
  rw [comp_C_mul_X_coeff,coeff_C_mul] at hh
  apply mul_right_cancel₀ (pow_ne_zero i ht)
  rw [hh,mul_right_comm,← pow_add,Nat.sub_add_cancel hi]
end

structure EndJets (J : V[X]) (t : V) (L R : V[X]) : Prop where
  left : ∀ i, i≤3 → J.coeff i=t^(3-i)*L.coeff i
  right : ∀ i, i≤3 → (taylor 1 J).coeff i=t^(3-i)*R.coeff i

lemma Chart.lower_jets (z : Chart r) :
    ∃ L R : V[X], EndJets z.J z.t L R ∧
      L.map π=(z.U.map π)^2-z.P.map π ∧ R.map π=(z.W.map π)^2-z.Q.map π := by
  obtain ⟨A,D,hA,ha,hD,hd⟩ := z.zoom_left
  obtain ⟨B,E,hB,hb,hE,he⟩ := z.zoom_right
  have hr := congrArg (taylor (1:V)) z.J_eq
  rw [map_sub,taylor_pow,taylor_mul,taylor_C] at hr
  refine ⟨D^2-A,E^2-B,⟨lower_coefficients z.live (lower_window z.live hA hD z.J_eq),
    lower_coefficients z.live (lower_window z.live hB hE hr)⟩,?_,?_⟩
  · rw [Polynomial.map_sub,Polynomial.map_pow,hd,ha]
  rw [Polynomial.map_sub,Polynomial.map_pow,he,hb]

lemma Chart.degreeJ (z : Chart r) : z.J.natDegree≤6 := by
  have hd := c.prog.degJ
  rwa [z.J_eq,natDegree_C_mul (pow_ne_zero _ z.live)] at hd

end MF01.LastGate.ContactLift.Ends.Twins
