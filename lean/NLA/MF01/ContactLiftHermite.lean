import NLA.MF01.ContactLiftScale
import NLA.MF01.LastShape

/-! A unique low-degree polynomial interpolates the two first-order
contacts. The cubic factor needs only to be coprime to the endpoints. -/
open Polynomial
namespace MF01.LastGate.ContactLift
variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]

noncomputable def T (R : Type*) [CommRing R] : R[X] := X^6*(X-1)^7

omit [IsDomain R] in
lemma monicT : (T R).Monic :=
  (monic_X.pow 6).mul ((show (X-1:R[X]).Monic by simpa using monic_X_sub_C (1:R)).pow 7)

lemma degreeT : (T R).natDegree=13 := by
  have h : (X-1:R[X]).Monic := by simpa using monic_X_sub_C (1:R)
  rw [T,(monic_X.pow 6).natDegree_mul (h.pow 7),natDegree_X_pow,natDegree_pow,
    show (X-1:R[X]).natDegree=1 from natDegree_X_sub_C 1]

lemma small_zero {A : R[X]} (ha : A.natDegree≤12) (ht : T R∣A) : A=0 := by
  by_contra hn
  have hh := natDegree_le_of_dvd ht hn
  rw [degreeT] at hh
  omega

noncomputable def J (F : Type*) [CommRing F] : F[X] := X^13-T F

lemma degreeJ : (J F).natDegree≤12 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [J,coeff_sub,coeff_X_pow]
  by_cases he : i=13
  · subst i
    have h := (monicT (R:=F)).coeff_natDegree
    rw [degreeT] at h
    simp [h]
  rw [coeff_eq_zero_of_natDegree_lt (by rw [degreeT];omega)]
  simp [he]

lemma headJ : (J F).coeff 12=7 ∧ (J F).coeff 11= -21 := by
  have he : (X-1:F[X])=X+C (-1) := by simp [sub_eq_add_neg]
  unfold J T
  rw [coeff_sub,coeff_sub,coeff_X_pow,coeff_X_pow,he,
    coeff_X_pow_mul _ 6 6,coeff_X_pow_mul _ 6 5,coeff_X_add_C_pow,coeff_X_add_C_pow]
  norm_num [Nat.choose]

variable [CharP F 13] {A B D : F[X]} {u : F}

lemma interpolate (ha : A.natDegree≤12) (hl : X^6∣A) (hr : (X-1)^7∣A+C u) :
    A= -(C u*J F) := by
  apply eq_neg_of_add_eq_zero_left
  apply small_zero (natDegree_add_le_of_degree_le ha
    ((natDegree_C_mul_le _ _).trans degreeJ))
  have hx : X^6∣J F := dvd_sub (pow_dvd_pow _ (by decide)) (dvd_mul_right _ _)
  have hy : (X-1)^7∣J F-1 := by
    rw [J,sub_right_comm,← frob13]
    exact dvd_sub (pow_dvd_pow _ (by decide)) (dvd_mul_left _ _)
  apply coprime01.pow.mul_dvd (dvd_add hl (dvd_mul_of_dvd_right hx _))
  rw [show A+C u*J F=A+C u+C u*(J F-1) by ring]
  exact dvd_add hr (dvd_mul_of_dvd_right hy _)

lemma direction (hd : IsCoprime (T F) D) (ha : A.natDegree≤12) (hb : B.natDegree≤12)
    (hn : u≠0 ∨ A≠0 ∨ B≠0)
    (hl : X^12 ∣ B*(T F*D+T F*D)-A)
    (hr : (X-1)^14 ∣ B*(T F*D+T F*D)-A-C u) :
    u≠0 ∧ A= -(C u*J F) := by
  have hg : T F∣B*(T F*D+T F*D) :=
    dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)) _
  have h1 : X^6∣A := (dvd_sub_right ((dvd_mul_right _ _).trans hg)).mp
    ((pow_dvd_pow X (by decide : 6≤12)).trans hl)
  have h2 : (X-1)^7∣A+C u := by
    rw [sub_sub] at hr
    exact (dvd_sub_right ((dvd_mul_left _ _).trans hg)).mp
      ((pow_dvd_pow _ (by decide : 7≤14)).trans hr)
  have he := interpolate ha h1 h2
  refine ⟨?_,he⟩
  intro hu
  rw [hu,map_zero,zero_mul,neg_zero] at he
  rw [hu,map_zero,he,sub_zero,sub_zero] at hr
  rw [he,sub_zero] at hl
  have ht := coprime01.pow.mul_dvd hl hr
  rw [show (X^12*(X-1)^14:F[X])=T F*T F by unfold T;ring,
    show B*(T F*D+T F*D)=T F*(D*(C 2*B)) by rw [map_ofNat];ring] at ht
  have hc := hd.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left monicT.ne_zero).mp ht)
  exact (hn.resolve_left (not_not.mpr hu) |>.resolve_left (not_not.mpr he))
    (small_zero hb (cancel_scalar two_unit13 monicT hc))

end MF01.LastGate.ContactLift
