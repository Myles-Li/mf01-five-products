import NLA.MF01.ContactRetain

/-! At the next scale only three high coefficients are needed.
These ideal memberships hold without a lower bound on the valuation. -/
open IsLocalRing
namespace MF01.LastGate.ContactLift.Local
variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V
variable {δ a b w v : V}

lemma cancel_unit {M x : V} (hm : π M≠0) (h : δ∣M*x) : δ∣x := by
  obtain ⟨z,hz⟩ := ((residue_ne_zero_iff_isUnit M).mp hm).exists_left_inv
  have hh := dvd_mul_of_dvd_right h z
  rwa [← mul_assoc,hz,one_mul] at hh

lemma eq_order {d : V} (hd : d≠0)
    (ha : ∃ i, a^13=d*i ∧ π i≠0) (hb : ∃ j, b^13=d*j ∧ π j≠0) : a∣b := by
  obtain ⟨i,hi,hi'⟩ := ha
  obtain ⟨j,hj,-⟩ := hb
  by_contra hn
  obtain ⟨r,hr⟩ := ((PreValuationRing.iff_dvd_total.mp
    (inferInstance : PreValuationRing V)).total a b).resolve_left hn
  have hr0 : π r=0 := by
    by_contra hh
    obtain ⟨x,hx⟩ := ((residue_ne_zero_iff_isUnit r).mp hh).exists_right_inv
    exact hn ⟨x,by rw [hr,mul_assoc,hx,mul_one]⟩
  rw [hr,mul_pow,hj,mul_assoc] at hi
  have he := mul_left_cancel₀ hd hi
  exact hi' (by rw [← he,map_mul,map_pow,hr0,zero_pow (by decide : 13≠0),mul_zero])

variable [CharP (ResidueField V) 13]

lemma bound_left (hw : π w=0) (hf : δ∣F7 a (a^2*w)) (hg : δ∣G7 a (a^2*w)) :
    δ∣13*a^9 ∧ δ∣a^9*w := by
  let A := 20*w^2-540*w+1980
  let B := -240*w^2+2000*w-4048
  let M := (w-1)*(176*A+132*B)
  have hn : π M≠0 := by
    simp only [M,A,B,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_one,hw]
    norm_num
    exact_mod_cast (show ((185856:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13∣185856) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  constructor
  · apply cancel_unit hn
    convert dvd_sub (dvd_mul_of_dvd_right hg A) (dvd_mul_of_dvd_right hf (B*a)) using 1
    unfold M A B F7 G7
    ring
  apply cancel_unit hn
  convert dvd_add (dvd_mul_of_dvd_right hf (176*a)) (dvd_mul_of_dvd_right hg 132) using 1
  unfold M A B F7 G7
  ring

lemma bound_right (hv : π v=0) (hf : δ∣F8 b (b^2*v)) (hh : δ∣13*b^9) :
    δ∣b^9*v^2 := by
  let M := (v-1)*(-280*v+3080)
  have hn : π M≠0 := by
    simp only [M,map_add,map_sub,map_mul,map_neg,map_ofNat,map_one,hv]
    norm_num
    exact_mod_cast (show ((3080:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13∣3080) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  apply cancel_unit hn
  convert dvd_sub hf (dvd_mul_of_dvd_right hh ((v-1)*(-616*v+440))) using 1
  unfold M F8
  ring

end MF01.LastGate.ContactLift.Local
