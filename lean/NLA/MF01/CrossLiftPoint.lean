import NLA.MF01.CrossLiftTwistRows

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
open Digits13.Form

variable {R F : Type*} [CommRing R] [Field F]
structure Point (ρ : R →+* F) (z g f : R) (H A M B : R[X]) : Prop extends
    ThickRows z g f H A M B where
  nz : g≠0
  bar : ρ g=0
  norm : H.coeff 2=1
  hc : IsUnit (H.coeff 0)
  line : ρ (H.coeff 0)= -2-4*ρ (H.coeff 1)
  tests : Simple.Points (ρ (H.coeff 1)) ((ρ z)^2)
  ratio : ev (ρ (H.coeff 1)) ((ρ z)^2) 0 Simple.u.p.first=
    4*(ρ (H.coeff 0))^13*ρ f*(ρ z)^14*ev (ρ (H.coeff 1)) ((ρ z)^2) 0 Simple.u.q.first

lemma wt_map (ρ : R →+* F) (v : Rˣ) (n : ℤ) (x : R) :
    ρ (wtU v n x)=ρ v^n*ρ x := by
  rw [wtU,map_mul]
  have he := congrArg (fun u : Fˣ => (u:F)) (map_zpow (Units.map ρ.toMonoidHom) v n)
  rw [Units.val_zpow_eq_zpow_val] at he
  exact congrArg (·*ρ x) he

lemma wt_ne (v : Rˣ) (n : ℤ) {x : R} (h : x≠0) : wtU v n x≠0 :=
  fun he => h ((v^n).isUnit.mul_right_eq_zero.mp he)

variable [CharP F 13]

lemma move_line {a b c : F} (hn : a≠0) (hl : line a b c=0) :
    a⁻¹^3*c= -2-4*(a⁻¹^2*b) := by
  have hc : c= -2*a^3-4*a*b := by
    unfold line at hl
    linear_combination 2*hl-c*(zero13 (F:=F))
  rw [hc]
  field_simp

omit [CharP F 13] in
lemma move_ratio {a b c f w α z : F}
    (hw : w≠0) (h : Simple.Active b z (a/(4*c^13)) (α*w))
    (he : α=a*f) :
    ev b (z^2) 0 Simple.u.p.first=
      4*(w^3*c)^13*(w^(-38:ℤ)*f)*z^14*ev b (z^2) 0 Simple.u.q.first := by
  have ha : a≠0 := fun hh => h.left (by rw [hh,zero_div])
  have hc : 4*c^13≠0 := fun hh => h.left (by rw [hh,div_zero])
  have ht := h.relation
  rw [he] at ht
  apply mul_left_cancel₀ ha
  rw [div_mul_eq_mul_div,div_eq_iff hc] at ht
  rw [zpow_neg,zpow_ofNat,mul_pow (w^3),← pow_mul]
  rw [show (3*13:ℕ)=1+38 by decide,pow_add,pow_one]
  rw [ht]
  field_simp

end MF01.LastGate.CrossLift
