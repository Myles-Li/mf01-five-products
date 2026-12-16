import NLA.MF01.JetZTerms19

open IsLocalRing
namespace MF01.Hermite19.Jets
open JetRadix

variable {F : Type*} [Field F] [CharP F 19]

lemma z_kernel (x y z b : F) (h : z*b^2=0)
    (e1 : x*9+(x*b*9+(x*b*1+(x*b^2*3+(y*16+z*18))))=0)
    (e2 : x*1+(x*b*2+(x*b*15+x*b^2*17))=0)
    (e3 : y*18+z*11=0) : x=0 ∧ y=0 ∧ z=0 := by
  have hm : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  have hv : (18:F)≠0 := by exact_mod_cast nonzero (F:=F) (n:=18) (by decide)
  by_cases hb : b=0
  · have hx : x=0 := by simpa [hb] using e2
    have hy : y=0 := by
      have hu : 4*y=0 := by
        rw [hx] at e1
        linear_combination 11*e1-18*e3+8*y*hm
      exact (mul_eq_zero.mp hu).resolve_left
        (by exact_mod_cast nonzero (F:=F) (n:=4) (by decide))
    have hz : z=0 := by
      rw [hy,zero_mul,zero_add] at e3
      exact (mul_eq_zero.mp e3).resolve_right
        (by exact_mod_cast nonzero (F:=F) (n:=11) (by decide))
    exact ⟨hx,hy,hz⟩
  have hz : z=0 := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hb)
  rw [hz,zero_mul,add_zero] at e3
  have hy : y=0 := (mul_eq_zero.mp e3).resolve_right hv
  refine ⟨?_,hy,hz⟩
  rw [hy,hz] at e1
  linear_combination (13*b+3)*e1+(10*b+12)*e2-x*(2+19*b+27*b^2+11*b^3)*hm

namespace ResidualChart

variable {V : ValuationSubring K} [CharP (ResidueField V) 19] (g : ResidualChart V)
local notation "π" => residue V

lemma caseZ (hb : g.z^9 ∣ g.b) : False := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨u,hu⟩ := ((unitK (V:=V)).dvd : (3985034625:V) ∣ b)
  have ha : g.a=g.z*(19*u) := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 8 g.nz) (unitK (V:=V)).ne_zero)
    have he := g.relation
    rw [hb,hu] at he
    linear_combination he
  have ru : π u=17*π b := by
    have hh : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField V) 19
    rw [hu,map_mul,map_ofNat,
      show (3985034625:ResidueField V)=9 by
        exact_mod_cast CharP.natCast_eq_natCast' (ResidueField V) 19 (a:=3985034625) (b:=9) (by decide)]
    linear_combination -8*(π u)*hh
  obtain ⟨v,X,Y,Z,nd,hp,hy,hz,hn⟩ :=
    common 19 (g.z^3*b^2) (g.z^4) (pow_ne_zero _ g.nz)
  have hc : π Z*(π b)^2=0 := by
    have hh : Z*b^2=g.z*Y := by
      apply mul_left_cancel₀ nd
      rw [← mul_assoc,← hz,mul_left_comm v,← hy]
      ring
    rw [← map_pow,← map_mul,hh,map_mul,g.rz,zero_mul]
  let pt := vectorZ (π X) (π Y) (π Z) (π b)
  have h (n j : ℕ) (hj : 15 ≤ j) (hj' : j≤16) {f : Terms} {A Z B : List Tag}
      (hs : Signature n j f A Z B)
      (hr : layer (g.z^20) (read (g.z*1) (g.z*(19*u)) (g.z^9*b) f) 0) :
      trace pt Z=0 := by
    have he := layer.trace_value (pt:=pt) (r:=ruleZ j) f hs.each
      (fun _ h => termZ g.rz ru hp hy hz hj hj' h)
    have hv : g.z^j*v ∣ g.z^20 := by
      have hu' : v∣g.z^4 := ⟨_,hz⟩
      exact (mul_dvd_mul_left (g.z^j) hu').trans (by rw [← pow_add];exact pow_dvd_pow _ (by omega))
    rw [hs.lowZ] at he
    exact he.unique (mul_ne_zero (pow_ne_zero _ g.nz) nd) (hr.extend hv)
  obtain ⟨h1,h2,h3⟩ := g.axis g.rz (mul_one g.z).symm ha hb
  have e1 := h 15 15 (by decide) (by decide) sig1 h1
  have e2 := h 16 16 (by decide) (by decide) sig2 h2
  have e3 := h 16 15 (by decide) (by decide) sig3 h3
  norm_num [pt,vectorZ,trace,amount] at e1 e2 e3
  obtain ⟨nx,ny,nz⟩ := z_kernel _ _ _ _ hc (by simpa only [mul_one] using e1)
    (by simpa only [mul_one] using e2) e3
  exact hn.elim (fun he => he nx) (fun h => h.elim (fun he => he ny) (fun he => he nz))

end ResidualChart
end MF01.Hermite19.Jets
