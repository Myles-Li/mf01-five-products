import NLA.MF01.TwinsContactOdd

/-! The middle column at an even input. Both its second coefficient
and its first-order correction are read from the same unscaled data. -/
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

section
variable {F : Type*} [Field F]
structure EvenLow (P U : F[X]) : Prop where
  p1 : P.coeff 1=0
  p3 : P.coeff 3=0
  u1 : U.coeff 1=0
  u3 : U.coeff 3=0

lemma Read.even_low {P U : F[X]} {b d H : F}
    (a : Read P U (four 0 b 0 d) H 0) : EvenLow P U := by
  obtain ⟨_,_,_,_,_,_,p1,p3,u1,u3,_⟩ := a.even_full
  exact ⟨p1,p3,u1,u3⟩

noncomputable def middleX (P U : F[X]) (H : F) := (P^2).coeff 4-U.coeff 2*H
noncomputable def middleTwo (P U : F[X]) (H : F) :=
    (P^2).coeff 2-U.coeff 0*H-U.coeff 2*middleX P U H
noncomputable def middleDrift (P U : F[X]) (H s i : F) :=
    4*((middleTwo P U H+3*(P^2).coeff 2)*s-U.coeff 0*i-
      U.coeff 2*(3*(P^2).coeff 4*s-U.coeff 2*i))

noncomputable def middleThird (P U : F[X]) (H s i p q o m : F) :=
    valueOdd5 P H*p+valueOdd7 P U (middleX P U H) H*q-
      2*U.coeff 2*m*o+m*middleDrift P U H s i
end

lemma Values.even_remainder (e : Values t I (P.map π) (U.map π) H x y)
    (ev : EvenLow (P.map π) (U.map π)) (hy : π y=0) :
    let R := uncorrected P U x y (I.coeff 2)
    π x=middleX (P.map π) (U.map π) H ∧
    π (R.coeff 2)=middleTwo (P.map π) (U.map π) H ∧
    π (R.coeff 3)=0 ∧ ((P.map π)^2).coeff 3=0 := by
  have hx : π x=middleX (P.map π) (U.map π) H := by
    rw [middleX,e.fourth,hy];ring
  have h3 : ((P.map π)^2).coeff 3=0 := by
    simp only [sq (P.map π),conv_n,Finset.sum_range_succ,Finset.sum_range_zero,
      Nat.reduceSub,ev.p1,ev.p3];ring
  have hm : (mainThree x y (I.coeff 2)).map π=C (π x)+C H*X^2 := by
    simp only [mainThree,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X,hy,e.second,map_zero,zero_mul,add_zero]
  refine ⟨hx,?_,?_,h3⟩
  · rw [← coeff_map,uncorrected,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,hm,
      mul_add,← mul_assoc _ (C H),coeff_sub,coeff_add,coeff_mul_C,coeff_mul_X_pow _ 2 0,
      coeff_mul_C,hx,middleTwo];ring
  rw [← coeff_map,uncorrected,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,hm,
    mul_add,← mul_assoc _ (C H),coeff_sub,coeff_add,coeff_mul_C,coeff_mul_X_pow _ 2 1,
    coeff_mul_C,h3,ev.u3,ev.u1];ring

lemma Values.even_drift (e : Values t I (P.map π) (U.map π) H x y)
    (ev : EvenLow (P.map π) (U.map π)) (hy : π y=0)
    (hu : U.natDegree≤4) (ha : U.coeff 4=1) (h6 : ((P.map π)^2).coeff 6=H)
    (hn : N.map π=drift P U x y (I.coeff 2) s d (π (I.coeff 3))) :
    4*(π (N.coeff 3)-(U.map π).coeff 2*π (N.coeff 5))=
      middleDrift (P.map π) (U.map π) H s (π (I.coeff 3)) := by
  obtain ⟨_,h2,h3,h3'⟩ := e.even_remainder ev hy
  obtain ⟨h4,h5,_⟩ := e.remainder_rows hu ha h6
  rw [← coeff_map,← coeff_map,hn,drift_row (n:=2) h5 h4]
  rw [drift,coeff_sub,coeff_mul_X_pow _ 3 0,coeff_mul_C,mul_add,← mul_assoc _ (C s),
    coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_C,coeff_add,coeff_add,coeff_map,coeff_map,
    h2,h3,show (3:(ResidueField V)[X])=C 3 by rw [map_ofNat],coeff_C_mul,coeff_C_mul,h3',
    middleDrift,e.fifth,ev.u3,hy];ring

end MF01.LastGate.ContactLift.Ends.Twins
