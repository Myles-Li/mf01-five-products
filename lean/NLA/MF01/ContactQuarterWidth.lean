import NLA.MF01.ContactIdeal

/-! Exact divisibilities in the chosen valuation ring. Both
thirteenth and tenth terms are kept at the same scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter
open Local
variable {K : Type*} [Field K] {V : ValuationSubring K} [CharP (ResidueField V) 13]
local notation "π" => residue V

lemma width {a w l r : V} (ha : a≠0) (h0 : π a=0) (hw : π w=0)
    (hf : F8 a (a^2*w)=a^13*l) (hr : (13:V)=a^3*r) (hu : π r≠0) :
    ∃ v, w^2=a^3*v ∧ π v≠0 := by
  have h1 : a^12∣F8 a (a^2*w) := by
    rw [hf]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _
  have h2 : a^12∣13*a^9 := ⟨r,by rw [hr];ring⟩
  have hd := bound_right hw h1 h2
  rw [show (12:ℕ)=9+3 by decide,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ ha)] at hd
  obtain ⟨v,hv⟩ := hd
  refine ⟨v,hv,?_⟩
  have he : (w-1)*((-280*w+3080)*v+(-616*w+440)*r)=a*l := by
    apply mul_left_cancel₀ (pow_ne_zero 12 ha)
    calc
      _ = a^9*(w-1)*((-280*w+3080)*w^2+(-616*w+440)*13) := by rw [hv,hr];ring
      _ = F8 a (a^2*w) := by unfold F8;ring
      _ = _ := by rw [hf];ring
  intro hz
  have hx := congrArg π he
  simp only [map_mul,map_sub,map_add,map_ofNat,map_one,map_neg,hz,hw,h0] at hx
  norm_num at hx
  have h4 : (440:ResidueField V)≠0 := by
    exact_mod_cast (show ((440:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13∣440) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  exact (hx.resolve_left h4) ((residue_ne_zero_iff_isUnit _).mp hu)

omit [CharP (ResidueField V) 13] in
lemma beyond {a w v : V} (ha : a≠0) (h0 : π a=0) (hv : w^2=a^3*v) :
    ∃ r, w=a*r ∧ π r=0 := by
  have hd : a∣w := by
    by_contra hn
    obtain ⟨u,hu⟩ := ((PreValuationRing.iff_dvd_total.mp
      (inferInstance : PreValuationRing V)).total a w).resolve_left hn
    have h : w≠0 := fun hh => hn (by rw [hh];exact dvd_zero _)
    have he : 1=a*u^2*v := by
      apply mul_left_cancel₀ (pow_ne_zero 2 h)
      rw [mul_one,show w^2*(a*u^2*v)=(w*u)^2*a*v by ring,← hu,hv]
      ring
    have hx := congrArg π he
    rw [map_one,map_mul,map_mul,h0,zero_mul,zero_mul] at hx
    exact one_ne_zero hx
  obtain ⟨r,hr⟩ := hd
  have he : r^2=a*v := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [← mul_pow,← hr,hv]
    ring
  refine ⟨r,hr,eq_zero_of_pow_eq_zero (n:=2) ?_⟩
  rw [← map_pow,he,map_mul,h0,zero_mul]

end MF01.LastGate.ContactLift.Quarter
