import NLA.MF01.TwinsContactRemainder

/-! The fifth and sixth corrections enter one combination. Its coefficient
of the unknown constant of the opposite factor vanishes identically. -/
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

lemma Values.remainder_rows (e : Values t I (P.map π) (U.map π) H x y)
    (hd : U.natDegree≤4) (hu : U.coeff 4=1) (h6 : ((P.map π)^2).coeff 6=H) :
    let R := uncorrected P U x y (I.coeff 2)
    π (R.coeff 4)=0 ∧ π (R.coeff 5)=0 ∧ π (R.coeff 6)=0 := by
  have h4 : (U*mainThree x y (I.coeff 2)).coeff 4=
      x+U.coeff 3*y+U.coeff 2*I.coeff 2 := by
    simp only [mainThree,mul_add,← mul_assoc U (C y),← mul_assoc U (C (I.coeff 2)),
      coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_X_pow _ 2 2,hu];ring
  obtain ⟨h5,h6'⟩ := main_rows x y (I.coeff 2) hd hu
  simp only [uncorrected,coeff_sub,h4,h5,h6',map_sub,map_add,map_mul,e.second,
    ← coeff_map,Polynomial.map_pow,e.fourth,e.fifth,h6,sub_self,and_self]

lemma drift_row {n : ℕ} {i : ResidueField V}
    (h1 : π ((uncorrected P U x y a).coeff (n+3))=0)
    (h2 : π ((uncorrected P U x y a).coeff (n+2))=0) :
    (drift P U x y a s d i).coeff (n+3)=
      3*((P.map π)^2).coeff (n+3)*d+3*((P.map π)^2).coeff (n+2)*s-
      (U.map π).coeff n*i := by
  rw [drift,coeff_sub,coeff_mul_X_pow,coeff_mul_C,mul_add,← mul_assoc _ (C s),
    coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_C,coeff_add,coeff_add,coeff_map,coeff_map,
    h1,h2,zero_add,zero_add,show (3:(ResidueField V)[X])=C 3 by rw [map_ofNat],
    coeff_C_mul,coeff_C_mul]

noncomputable def oddResponse {R : Type*} [CommRing R] (P U : R[X]) :=
    2*(P^2).coeff 5-3*U.coeff 3*(P^2).coeff 6

noncomputable def fifthDrift {F : Type*} [Field F] (P U : F[X]) (s i : F) :=
    -6*(P^2).coeff 4*s+9*U.coeff 3*(P^2).coeff 5*s+
      (2*U.coeff 2-3*(U.coeff 3)^2)*i

lemma ContactRows.odd (a₀ : ContactRows t x y P U I Z s d)
    (e : Values t I (P.map π) (U.map π) H x y)
    (ht : π t=0) (hd : U.natDegree≤4) (hu : U.coeff 4=1)
    (h6 : ((P.map π)^2).coeff 6=H)
    (h5 : 2*((P.map π)^2).coeff 5=3*(U.map π).coeff 3*H) :
    AtOrder t (oddResponse P U-(2*y-U.coeff 3*I.coeff 2))
      (fifthDrift (P.map π) (U.map π) s (π (I.coeff 3))) := by
  obtain ⟨N,hN,_,_,r5,r6⟩ := a₀.move
  obtain ⟨h4,h5',h6'⟩ := e.remainder_rows hd hu h6
  obtain ⟨m5,m6⟩ := main_rows x y (I.coeff 2) hd hu
  refine ⟨2*(t*Z.coeff 5-N.coeff 5)-3*U.coeff 3*(t^2*Z.coeff 6-N.coeff 6),?_,?_⟩
  · simp only [uncorrected,coeff_sub,m5,m6] at r5 r6
    unfold oddResponse
    linear_combination 2*r5-3*U.coeff 3*r6
  simp only [map_sub,map_mul,map_ofNat,map_pow,ht,← coeff_map,hN]
  rw [drift_row (n:=2) h5' h4,drift_row (n:=3) h6' h5',h6,fifthDrift]
  linear_combination -3*d*h5

end MF01.LastGate.ContactLift.Ends.Twins
