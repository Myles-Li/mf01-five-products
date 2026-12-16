import NLA.MF01.JetEvenZTerms19

open IsLocalRing
namespace MF01.Hermite19.Jets.Even
open JetRadix

variable {F : Type*} [Field F] [CharP F 19]

lemma z_kernel (x z b : F)
    (e1 : x*4+(x*b*5+(x*b*9+x*b^2*10))=0)
    (e2 : x*13+(x*b*15+(x*b*8+(x*b^2*6+z)))=0)
    (e3 : x*12+(x*b*8+(x*b*3+(x*b^2*7+z*12)))=0) :
    x=0 ∧ z=0 := by
  have hm : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  have hx : x=0 := by
    linear_combination (9*b+13)*e1+(3*b+4)*(12*e2-e3)-x*(33+90*b+69*b^2+15*b^3)*hm
  exact ⟨hx,by simpa [hx] using e2⟩

namespace Case

variable {V : ValuationSubring K} [CharP (ResidueField V) 19] (g : Case V)
local notation "π" => residue V

lemma caseZ (hb : g.z^9 ∣ g.b) : False := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨u,hu⟩ := ((ResidualChart.unitK (V:=V)).dvd : (3985034625:V) ∣ b)
  have ha : g.a=g.z*(19*u) := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 8 g.nz) (ResidualChart.unitK (V:=V)).ne_zero)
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
    common 19 0 (g.z^2) (pow_ne_zero _ g.nz)
  have ny : Y=0 := (mul_eq_zero.mp hy.symm).resolve_left nd
  let pt := vectorZ (π X) 0 (π Z) (π b)
  have h (j : ℕ) (hj : 15 ≤ j) (hj' : j≤17) {f : Terms} {A Z B : List Tag}
      (hs : Signature j f A Z B)
      (hr : layer (g.z^27) (read (g.z*1) (g.z*(19*u)) (g.z^9*b) f) 0) :
      trace pt Z=0 := by
    have he := trace_value (pt:=pt) (r:=ruleZ j) f hs.each
      (fun _ h => termZ g.rz ru hp hz hj hj' h)
    have hv : g.z^j*v ∣ g.z^27 := by
      have hu' : v∣g.z^2 := ⟨_,hz⟩
      exact (mul_dvd_mul_left (g.z^j) hu').trans (by rw [← pow_add];exact pow_dvd_pow _ (by omega))
    rw [hs.lowZ] at he
    exact he.unique (mul_ne_zero (pow_ne_zero _ g.nz) nd) (hr.extend hv)
  obtain ⟨h1,h2,h3⟩ := g.axis g.rz (mul_one g.z).symm ha hb
  have e1 := h 15 (by decide) (by decide) sig1 h1
  have e2 := h 17 (by decide) (by decide) sig2 h2
  have e3 := h 17 (by decide) (by decide) sig3 h3
  norm_num [pt,vectorZ,trace,amount] at e1 e2 e3
  obtain ⟨nx,nz⟩ := z_kernel _ _ _ e1 e2 e3
  have ny : π Y=0 := by rw [ny,map_zero]
  exact hn.elim (fun he => he nx) (fun h => h.elim (fun he => he ny) (fun he => he nz))

end Case
end MF01.Hermite19.Jets.Even
