import NLA.MF01.LiftDirections
import NLA.MF01.Truncated19

/-! In the ordinary separated chart, no tuple with the prescribed root
residues can lift. The two simple roots are displaced by 4r and 4s. -/

open Polynomial
namespace MF01.Truncated19

variable {R F : Type*} [CommRing R] [Field F]

lemma choose_common [PreValuationRing R] (xs : List R) (h : xs ≠ []) :
    ∃ d, d ∈ xs ∧ ∀ y ∈ xs, d ∣ y := by
  induction xs with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    by_cases he : xs = []
    · subst xs
      exact ⟨x,by simp,by simp⟩
    obtain ⟨d,hd,hy⟩ := ih he
    rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing R)).total x d
        with hxd|hdx
    · refine ⟨x,by simp,?_⟩
      intro y hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact dvd_refl _
      exact hxd.trans (hy _ hm)
    · refine ⟨d,List.mem_cons_of_mem _ hd,?_⟩
      intro y hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact hdx
      exact hy _ hm

noncomputable def ordinaryP (H : R[X]) (r s c δ g : R) :=
  X^9*(X-1)^19*(X+C (4*r))*((X-1)+C (4*s))*((X-C c)^2+C δ) + C g*H

noncomputable def error (H : R[X]) (r s c t0 t1 t2 t3 t4 : R) : R[X] :=
  C t2*leftTerm X (C r) * (rightRoot (X-1) (C s))^2 * (X-C c)^2 +
  X^9*(X+4*C r)*(C t3*rightLow (X-1) (C s)+C t4*rightHigh (X-1) (C s))*(X-C c)^2 -
  X^9*(X+4*C r)*(X-1)^19*((X-1)+4*C s)*C t0 - C t1*H

variable {r s c δ g d t0 t1 t2 t3 t4 : R} {H : R[X]}

lemma error_eq (h0 : δ=d*t0) (h1 : g=d*t1) (h2 : r^6=d*t2)
    (h3 : 19*s^11=d*t3) (h4 : s^19=d*t4) :
    approx r s c ^ 2 - ordinaryP H r s c δ g =
      C d * error H r s c t0 t1 t2 t3 t4 := by
  have hl := left_sq X (C r)
  have hr := right_sq (X-1) (C s)
  rw [← map_pow C _ 6,h2,map_mul] at hl
  have h3' : 19*(C s)^11=C d*C t3 := by rw [← map_mul C,← h3,map_mul,map_pow,map_ofNat]
  rw [h3',← map_pow C _ 19,h4,map_mul] at hr
  rw [approx,ordinaryP,error,mul_pow,mul_pow,sub_eq_iff_eq_add.mp hl,
    sub_eq_iff_eq_add.mp hr,h0,h1,map_mul C d,map_mul C d,map_mul C 4,map_mul C 4,map_ofNat]
  ring

lemma error_residue (π : R →+* F) (hr : π r = 0) (hs : π s = 0) (hH : H.map π = X^19) :
    (error H r s c t0 t1 t2 t3 t4).map π =
      C (-(π t0)) * (X^10*(X-1)^20) + C (-(π t1))*X^19 +
      C (π t2*168)*(X^4*(X-1)^20*(X-C (π c))^2) +
      C (π t3*(-3536))*(X^10*(X-1)^9*(X-C (π c))^2) +
      C (π t4*(-55621280))*(X^10*(X-1)*(X-C (π c))^2) := by
  simp [error,leftTerm,rightRoot,rightLow,rightHigh,hr,hs,hH,map_ofNat]
  ring

variable [IsDomain R] [PreValuationRing R] [CharP F 19]

theorem no_ordinary (π : R →+* F) (hu : IsUnit (2:R))
    (hr : π r = 0) (hs : π s = 0) (hδ : π δ = 0) (hg : π g = 0)
    (hgn : g ≠ 0) (hc : Terms19.Packed.Sep.quintic 1 (π c) = 0)
    (hH : H.map π = X^19) {S B L E : R[X]}
    (h : Six (ordinaryP H r s c δ g) S B L E) : False := by
  let xs := [δ,g,r^6,19*s^11,s^19]
  obtain ⟨d,hd,hdvd⟩ := choose_common xs (by simp [xs])
  obtain ⟨t0,h0⟩ := hdvd δ (by simp [xs])
  obtain ⟨t1,h1⟩ := hdvd g (by simp [xs])
  obtain ⟨t2,h2⟩ := hdvd (r^6) (by simp [xs])
  obtain ⟨t3,h3⟩ := hdvd (19*s^11) (by simp [xs])
  obtain ⟨t4,h4⟩ := hdvd (s^19) (by simp [xs])
  have hn : d ≠ 0 := by
    intro he
    exact hgn (h1.trans (by rw [he,zero_mul]))
  have hπ : π d = 0 := by
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with he|he|he|he|he <;> simp [he,hr,hs,hδ,hg]
  obtain ⟨ht,htop⟩ := approx_top r s c
  obtain ⟨hδ',hg',hr',hs',hs''⟩ := h.ordinary_lift π hu ht htop hn
    (error_eq h0 h1 h2 h3 h4) hπ hc (approx_residue r s c π hr hs)
    (error_residue π hr hs hH)
  have h168 : (168:F) ≠ 0 := by exact_mod_cast (Hermite19.cast19_ne (F:=F) 168 (by decide))
  have h3536 : (3536:F) ≠ 0 := by exact_mod_cast (Hermite19.cast19_ne (F:=F) 3536 (by decide))
  have h556 : (55621280:F) ≠ 0 := by
    exact_mod_cast (Hermite19.cast19_ne (F:=F) 55621280 (by decide))
  have k0 : π t0 = 0 := neg_eq_zero.mp hδ'
  have k1 : π t1 = 0 := neg_eq_zero.mp hg'
  have k2 := (mul_eq_zero.mp hr').resolve_right h168
  have k3 := (mul_eq_zero.mp hs').resolve_right (neg_ne_zero.mpr h3536)
  have k4 := (mul_eq_zero.mp hs'').resolve_right (neg_ne_zero.mpr h556)
  have bad (u : R) (he : d=d*u) (hπu : π u = 0) : False := by
    have hu' := mul_left_cancel₀ hn ((mul_one d).trans he)
    rw [← hu',map_one] at hπu
    exact one_ne_zero hπu
  simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he|he|he|he|he
  · exact bad _ (he.trans h0) k0
  · exact bad _ (he.trans h1) k1
  · exact bad _ (he.trans h2) k2
  · exact bad _ (he.trans h3) k3
  · exact bad _ (he.trans h4) k4

end MF01.Truncated19
