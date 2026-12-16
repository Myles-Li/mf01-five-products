import NLA.MF01.ContactTransfer
import NLA.MF01.IntegralRoots

/-! Extract just two roots of the quotient by the prescribed
endpoint power. The local coordinates are chosen to clear all
denominators in both polynomial square roots. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Local

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

noncomputable def block {R : Type*} [CommRing R] (m : ℕ) (a b : R) : R[X] :=
  X^(2*m)*(X^2+C (4*a)*X+C (4*b))

lemma extract {m : ℕ} {P S A : V[X]} {d : V} {U : (ResidueField V)[X]}
    (hm : P.Monic) (hx : X^(2*m)∣P) (hs : S.map π=X^(m+1)*U)
    (he : S^2-P=C d*A) (hz : π d=0) :
    ∃ (a b : V) (W : V[X]), π a=0 ∧ π b=0 ∧ W.map π=U^2 ∧
      P=block m a b*W := by
  obtain ⟨Q,hq⟩ := hx
  have hQ : Q.Monic := (monic_X.pow (2*m)).of_mul_monic_left (hq ▸ hm)
  have h1 := congrArg (Polynomial.map π) he
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_C,
    hz,map_zero,zero_mul,sub_eq_zero,hs,hq,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X] at h1
  have hh : Q.map π=X*(X*U^2) := by
    apply mul_left_cancel₀ (pow_ne_zero (2*m) X_ne_zero)
    rw [← h1,mul_pow,← pow_mul,show (m+1)*2=2*m+2 by omega,pow_add]
    ring
  obtain ⟨x,R,hx,hr,hmR,hR⟩ := Hermite19.peel_root π hQ
    (a:=0) (N:=X*U^2) (by rw [map_zero,sub_zero,hh])
  obtain ⟨y,W,hy,hw,-,hW⟩ := Hermite19.peel_root π hmR
    (a:=0) (N:=U^2) (by rw [map_zero,sub_zero,hR])
  have h4 : IsUnit (4:V) := by
    rw [show (4:V)=(2:V)^2 by ring]
    exact (unit_two V (by decide : 2<13)).pow 2
  have hn := (residue_ne_zero_iff_isUnit (4:V)).mpr h4
  obtain ⟨a,ha⟩ := (h4.dvd : (4:V)∣-(x+y))
  obtain ⟨b,hb⟩ := (h4.dvd : (4:V)∣x*y)
  refine ⟨a,b,W,?_,?_,hW,?_⟩
  · apply mul_left_cancel₀ hn
    rw [← map_mul,← ha,map_neg,map_add,hx,hy]
    ring
  · apply mul_left_cancel₀ hn
    rw [← map_mul,← hb,map_mul,hx,hy]
    ring
  rw [hq,hr,hw,block,← ha,← hb,map_neg,map_add,map_mul]
  ring

end MF01.LastGate.ContactLift.Local
