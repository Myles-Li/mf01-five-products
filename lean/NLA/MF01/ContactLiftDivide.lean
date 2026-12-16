import NLA.MF01.ContactLiftHermite

/-! Scale the actual gap, the value difference and the remainder of
the square root together. Work over the valuation ring until the
scalar has been cancelled from the two monic divisibilities. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] {V : ValuationSubring K}
local notation "π" => residue V

lemma divide {P S A B Q : R[X]} {d u : R} (hd : d≠0) (ht : T R∣Q)
    (hs : S=C d*B+Q) (hg : S^2-P=C d*A)
    (hl : X^12 ∣ P) (hr : (X-1)^14 ∣ P-C (d*u)) :
    X^12 ∣ B*(S+Q)-A ∧ (X-1)^14 ∣ B*(S+Q)-A-C u := by
  have he : C d*(B*(S+Q)-A)=P-Q^2 := by
    linear_combination hg-(S+Q)*hs
  have hx : X^12∣Q^2 := by
    rw [show 12=6*2 by decide,pow_mul]
    exact pow_dvd_pow_of_dvd ((dvd_mul_right _ _).trans ht) 2
  have hy : (X-1)^14∣Q^2 := by
    rw [show 14=7*2 by decide,pow_mul]
    exact pow_dvd_pow_of_dvd ((dvd_mul_left _ _).trans ht) 2
  constructor
  · exact cancel_scalar hd (monic_X.pow 12) (he.symm ▸ dvd_sub hl hx)
  apply cancel_scalar hd ((show (X-1:R[X]).Monic by simpa using monic_X_sub_C (1:R)).pow 14)
  rw [mul_sub,he,← map_mul,sub_right_comm]
  exact dvd_sub hr hy

lemma first [CharP (ResidueField V) 13] (c : IntegralUnit V 12 14)
    {D : (ResidueField V)[X]} (hs : c.S.map π=T (ResidueField V)*D)
    (hc : IsCoprime (T (ResidueField V)) D) :
    ∃ (d u : V) (A : V[X]), d≠0 ∧ c.θ=d*u ∧ c.S^2-c.P=C d*A ∧
      π u≠0 ∧ A.map π= -(C (π u)*J (ResidueField V)) := by
  let W := c.S %ₘ T V
  let Q := T V*(c.S /ₘ T V)
  have he : W+Q=c.S := modByMonic_add_div _ _
  have hw : W.map π=0 := by
    rw [show W=_ from rfl,map_modByMonic π monicT,hs]
    have hm : (T V).map π=T (ResidueField V) := by simp [T]
    rw [hm]
    exact (modByMonic_eq_zero_iff_dvd monicT).mpr (dvd_mul_right _ _)
  have hq : Q.map π=T (ResidueField V)*D := by
    have ht := congrArg (Polynomial.map π) he
    rwa [Polynomial.map_add,hw,zero_add,hs] at ht
  have hdeg : W.natDegree≤12 := by
    have hn : T V≠1 := by
      intro ht
      have hy := degreeT (R:=V)
      rw [ht,natDegree_one] at hy
      contradiction
    have hh := natDegree_modByMonic_lt c.S monicT hn
    rw [degreeT] at hh
    exact Nat.le_of_lt_succ hh
  obtain ⟨d,u,A,B,hd,hu,hA,hB,hn⟩ := scaled (c.S^2-c.P) W c.ne
  have da := c.prog.degG
  rw [hA,natDegree_C_mul hd] at da
  rw [hB,natDegree_C_mul hd] at hdeg
  rw [hB] at he
  obtain ⟨hl,hr⟩ := divide hd (show T V∣Q from dvd_mul_right _ _) he.symm hA
    c.left (by rw [← hu];exact c.right)
  have l := Polynomial.map_dvd π hl
  have r := Polynomial.map_dvd π hr
  simp only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,
    Polynomial.map_X,Polynomial.map_one,Polynomial.map_C,hs,hq] at l r
  exact ⟨d,u,A,hd,hu,hA,direction hc (natDegree_map_le.trans da)
    (natDegree_map_le.trans hdeg) hn l r⟩

end MF01.LastGate.ContactLift
