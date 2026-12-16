import NLA.MF01.JetLastA19

open IsLocalRing
namespace MF01.Hermite19.Jets.Cubic.Last
open JetRadix Tri.Even Co

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

namespace Raw
variable {g : Case V} (raw : Raw g)
include raw

set_option maxHeartbeats 800000 in
lemma caseZ (hb : g.z^9 ∣ g.b) : False := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨u,hu⟩ := ((ResidualChart.unitK (V:=V)).dvd : (3985034625:V) ∣ b)
  have ha : g.a=g.z*(19*u) := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 8 g.nz) (ResidualChart.unitK (V:=V)).ne_zero)
    have he := g.parameters
    rw [hb,hu] at he
    linear_combination he
  have ru : π u=17*π b := by
    have hh : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField V) 19
    rw [hu,map_mul,map_ofNat,
      show (3985034625:ResidueField V)=9 by
        exact_mod_cast CharP.natCast_eq_natCast' (ResidueField V) 19 (a:=3985034625) (b:=9) (by decide)]
    linear_combination -8*(π u)*hh
  obtain ⟨v,X,Y,Z,nd,hp,hy,hz,hn⟩ :=
    common 19 (g.z^2*b^2) (g.z^3) (pow_ne_zero _ g.nz)
  have hc : π Z*(π b)^2=0 := by
    have hh : Z*b^2=g.z*Y := by
      apply mul_left_cancel₀ nd
      rw [← mul_assoc,← hz,mul_left_comm v,← hy]
      ring
    rw [← map_pow,← map_mul,hh,map_mul,g.rz,zero_mul]
  let pt := vectorZ (π X) (π Y) (π Z) (π b)
  have h (n : ℕ) (hn : 15 ≤ n) (hn' : n≤16) {f : Tri Terms} {A Z B : Tags}
      (hs : Signs n f A Z B)
      (hr : layer (g.z^19) (read3 (g.z*1) (g.z*(19*u)) (g.z^9*b) g.v f) 0) :
      stamp (π g.v) pt Z=0 := by
    have step {f : Terms} {A Z B : List Tag} (s : Single n f A Z B) :
        layer (g.z^n*v) (read (g.z*1) (g.z*(19*u)) (g.z^9*b) f) (trace pt Z) := by
      have he := layer.trace_value (pt:=pt) (r:=ruleLast n) f s.each
        (fun _ h => termZ g.rz ru hp hy hz hn hn' h)
      rw [s.lowZ] at he
      exact he
    have he := stamp_layer (v:=g.v) (f:=f) (x:=Z) (step hs.1) (step hs.2.1) (step hs.2.2)
    have hv : g.z^n*v ∣ g.z^19 := by
      have hu' : v∣g.z^3 := ⟨_,hz⟩
      exact (mul_dvd_mul_left (g.z^n) hu').trans (by rw [← pow_add];exact pow_dvd_pow _ (by omega))
    exact he.unique (mul_ne_zero (pow_ne_zero _ g.nz) nd) (hr.extend hv)
  obtain ⟨h1,h2,h3⟩ := raw.axis g.rz (mul_one g.z).symm ha hb
  have e1 := h 15 (by decide) (by decide) sig1 h1
  have e2 := h 16 (by decide) (by decide) sig2 h2
  have e3 := h 16 (by decide) (by decide) sig3 h3
  norm_num [pt,vectorZ,stamp,zs1,zs2,zs3,trace,amount] at e1 e2 e3
  have hu : π X=0 ∧ π Y=0 ∧ π Z=0 := by
    apply kernelZ (Tri.relation_map _ π g.root) hc
    · norm_num only [atV,z10,z11,z12]
      linear_combination e1
    · norm_num [atV,z20,z21,z22,z23,z24]
      linear_combination e2
    norm_num [atV,z30,z31,z32,z33,z34]
    linear_combination e3
  exact hn.elim (fun h => h hu.1) (fun h => h.elim (fun a => a hu.2.1) (fun a => a hu.2.2))

end Raw
end MF01.Hermite19.Jets.Cubic.Last
