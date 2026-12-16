import NLA.MF01.CubicLow
import NLA.MF01.CubicInitial

/-! A local linear elimination replaces any case split on valuations.
The two weights of x and y improve simultaneously. -/

open IsLocalRing
namespace MF01.Cubic19
open Hermite19

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

variable {u v w s g d t0 t1 t2 t3 t4 t5 t x y z : V}

lemma initial_point (h7 : π (b7 x y z)=0) (h8 : π (b8 x y z)=0)
    (h4 : π (f4 x y z)=0) (hn : π x ≠ 0 ∨ π y ≠ 0 ∨ π z ≠ 0) :
    π x=0 ∧ π y=0 ∧ π z ≠ 0 := by
  rw [b7_map] at h7
  rw [b8_map] at h8
  have he : f4 (π x) (π y) (π z) = 0 := by simpa [f4,map_ofNat] using h4
  have hz : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField V) 19
  have hx : π x=0 := by simpa using initial_power _ _ _ he h7 h8 hz
  have h384 : (384:ResidueField V) ≠ 0 := by
    exact_mod_cast (cast19_ne (F:=ResidueField V) 384 (by decide))
  have hy : π y=0 := by simpa [f4,hx,h384] using he
  exact ⟨hx,hy,(hn.resolve_left (not_not.mpr hx)).resolve_left (not_not.mpr hy)⟩

omit [CharP (ResidueField V) 19] in
lemma remove_unit {x y z : V} (hu : IsUnit z) (h : x ∣ y*z) : x ∣ y := by
  obtain ⟨i,hi⟩ := hu.exists_right_inv
  have he := dvd_mul_of_dvd_left h i
  rwa [mul_assoc,hi,mul_one] at he

lemma improve (hx : π x=0) (hy : π y=0) (hz : π z≠0)
    (h7 : t^2 ∣ b7 x y z) (h8 : t ∣ b8 x y z) :
    t^2 ∣ x ∧ t ∣ y := by
  have h1 : (786432:ResidueField V) ≠ 0 := by
    exact_mod_cast (cast19_ne (F:=ResidueField V) 786432 (by decide))
  have h2 : (6291456:ResidueField V) ≠ 0 := by
    exact_mod_cast (cast19_ne (F:=ResidueField V) 6291456 (by decide))
  have hu : IsUnit (a7 x y z) := by
    apply unit_of_residue
    simp [a7,hx,hy,hz,map_ofNat,h1]
  have hv : IsUnit (a7 x y z*d8 y z-a8 x y z*d7 y z) := by
    apply unit_of_residue
    simp [a7,d7,d8,hx,hy,hz,map_ofNat,h1,h2]
  have hk : t ∣ b7 x y z := (dvd_pow_self t (by decide : 2 ≠ 0)).trans h7
  have hb : t ∣ y := by
    apply remove_unit hv
    rw [show y*(a7 x y z*d8 y z-a8 x y z*d7 y z) =
      a7 x y z*b8 x y z-a8 x y z*b7 x y z by rw [decomp7,decomp8];ring]
    exact dvd_sub (dvd_mul_of_dvd_right h8 _) (dvd_mul_of_dvd_right hk _)
  refine ⟨remove_unit hu ?_,hb⟩
  rw [decomp7] at h7
  have he : t^2 ∣ y*d7 y z := by
    rw [show y*d7 y z=y^2*((-786432)*z) by dsimp [d7];ring]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hb 2) _
  exact (dvd_add_left he).mp h7

lemma Layer.improve (l : Layer u v w s g d t0 t1 t2 t3 t4 t5)
    (ht : t ≠ 0) (hp : π t=0)
    (hx : u=t*x) (hy : v=t^2*y) (hz : w=t^3*z)
    (hn : π x ≠ 0 ∨ π y ≠ 0 ∨ π z ≠ 0) (hf : π (f4 x y z)=0) :
    ∃ U W : V, u=t^3*U ∧ v=t^3*W ∧ π z ≠ 0 := by
  obtain ⟨e7,e8⟩ := l.initial ht hp hx hy hz
  obtain ⟨ex,ey,ez⟩ := initial_point e7 e8 hf hn
  obtain ⟨k,hk⟩ := l.divides hx hy hz
  have h7 : t^2 ∣ b7 x y z := by
    have e0 := l.p0
    rw [hx,hy,hz,b7_wt,hk] at e0
    exact ⟨k*t0,by apply mul_left_cancel₀ (pow_ne_zero 7 ht);rw [e0];ring⟩
  have h8 : t ∣ b8 x y z := by
    have e1 := l.p1
    rw [hx,hy,hz,b8_wt,hk] at e1
    exact ⟨k*t1,by apply mul_left_cancel₀ (pow_ne_zero 8 ht);rw [e1];ring⟩
  obtain ⟨⟨U,hU⟩,⟨W,hW⟩⟩ := Cubic19.improve ex ey ez h7 h8
  exact ⟨U,W,by rw [hx,hU];ring,by rw [hy,hW];ring,ez⟩

end MF01.Cubic19
