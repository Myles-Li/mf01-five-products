import NLA.MF01.TwinsBoth

/-! An auxiliary monic quadratic which absorbs the first correction
of the octic. Its linear coefficient reproduces the exact skew row. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


noncomputable def quadBase (l m : R) := X^2+C l*X+C m

lemma quad_top (l m : R) :
    (quadBase l m).coeff 2=1 ∧ (quadBase l m).coeff 1=l ∧
    (quadBase l m).coeff 0=m := by
  simp [quadBase,coeff_X_pow,coeff_C]

lemma quad_square (l m : R) :
    (quadBase l m^2).coeff 4=1 ∧ (quadBase l m^2).coeff 3=2*l := by
  have hn : (quadBase l m).natDegree≤2 := by unfold quadBase;compute_degree
  obtain ⟨h4,h3⟩ := leading_pair hn hn
  rw [sq,h4,h3,(quad_top l m).1,(quad_top l m).2.1]
  constructor <;> ring

lemma quad_fourth (l m : R) : (quadBase l m^4).coeff 7=4*l := by
  have hn : (quadBase l m^2).natDegree≤4 := by unfold quadBase;compute_degree
  rw [show (4:ℕ)=2+2 by decide,pow_add,(leading_pair hn hn).2,
    (quad_square l m).1,(quad_square l m).2]
  ring

structure Basis (t : R) (B : R[X]) (l m : R) (T : R[X]) : Prop where
  linear : ∃ a : R, l= -1+t*a
  constant : ∃ a : R, m=t*a
  octic : B=quadBase l m^4+C (t^2)*T
  exact7 : B.coeff 7=4*l

lemma adjust {t l m e : R} {B T : R[X]} (he : 4*e=1) (hl : ∃ a, l= -1+t*a)
    (hm : ∃ a, m=t*a) (hb : B=quadBase l m^4+C (t^2)*T) :
    ∃ l' m' T', Basis t B l' m' T' := by
  let l' := l+t^2*(e*T.coeff 7)
  have hd : quadBase l' m-quadBase l m=C (t^2)*(C (e*T.coeff 7)*X) := by
    unfold quadBase l';simp only [map_mul,map_pow,map_add];ring
  obtain ⟨F,hF⟩ := (show C (t^2)∣quadBase l' m-quadBase l m from ⟨_,hd⟩).trans
    (sub_dvd_pow_sub_pow (quadBase l' m) (quadBase l m) 4)
  refine ⟨l',m,T-F,?_,hm,by linear_combination hb-hF,?_⟩
  · obtain ⟨a,ha⟩ := hl
    exact ⟨a+t*(e*T.coeff 7),by unfold l';linear_combination ha⟩
  rw [hb,coeff_add,quad_fourth,coeff_C_mul]
  unfold l';linear_combination -t^2*T.coeff 7*he

end MF01.LastGate.ContactLift.Ends.Twins
