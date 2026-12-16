import NLA.MF01.JetATerms19

open IsLocalRing
namespace MF01.Hermite19.Jets
open JetRadix

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

lemma nonzero {F : Type*} [Field F] [CharP F 19] {n : ℕ} (hn : ¬19∣n) :
    (n:F)≠0 := by
  rw [Ne,CharP.cast_eq_zero_iff F 19]
  exact hn

namespace ResidualChart
variable (g : ResidualChart V)

lemma caseA (hz : g.a∣g.z) (hb : g.a^9 ∣ g.b) : False := by
  obtain ⟨u,hu⟩ := hz
  obtain ⟨b,hb⟩ := hb
  have rel : u^8*3985034625=19*b := by
    apply mul_left_cancel₀ (pow_ne_zero 9 g.na)
    have he := g.relation
    rw [hu,hb] at he
    linear_combination he
  have hp : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField V) 19
  have ru : π u=0 := by
    have hr := congrArg π rel
    rw [map_mul,map_mul,map_pow,map_ofNat π 19,hp,zero_mul] at hr
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hr).resolve_right ((unitK (V:=V)).map π).ne_zero)
  obtain ⟨v,X,Y,Z,nd,hp',hy,hz',hn⟩ := common 19 b (g.a^3) (pow_ne_zero _ g.na)
  have hc : v∣u^4 := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (n:=2) (by decide)).mp
    obtain ⟨c,he⟩ := (unitK (V:=V)).exists_right_inv
    refine ⟨X*Y*c,?_⟩
    calc
      _ = u^8*3985034625*c := by rw [mul_assoc,he,mul_one,← pow_mul]
      _ = _ := by rw [rel,hp',hy];ring
  let pt := vectorA (π X) (π Y) (π Z)
  have h (n j : ℕ) (hn : 15 ≤ n) (hn' : n≤16) {f : Terms} {A Z B : List Tag}
      (hs : Signature n j f A Z B)
      (hr : layer (g.a^20) (read (g.a*u) (g.a*1) (g.a^9*b) f) 0) :
      trace pt A=0 := by
    have he := layer.trace_value (pt:=pt) (r:=ruleA n) f hs.each
      (fun _ h => termA g.ra ru hp' hy hz' hc hn hn' h)
    have hv : g.a^n*v ∣ g.a^20 := by
      have hu' : v∣g.a^3 := ⟨_,hz'⟩
      exact (mul_dvd_mul_left (g.a^n) hu').trans (by rw [← pow_add]; exact pow_dvd_pow _ (by omega))
    rw [hs.lowA] at he
    exact he.unique (mul_ne_zero (pow_ne_zero _ g.na) nd) (hr.extend hv)
  obtain ⟨h1,h2,h3⟩ := g.axis g.ra hu (mul_one g.a).symm hb
  have e1 := h 15 15 (by decide) (by decide) sig1 h1
  have e2 := h 16 16 (by decide) (by decide) sig2 h2
  have e3 := h 16 15 (by decide) (by decide) sig3 h3
  norm_num [pt,vectorA,trace,amount] at e1 e2 e3
  have nx : π X=0 := by
    apply (mul_eq_zero.mp (show 4*π X=0 by linear_combination 2*e1-e2)).resolve_left
    exact_mod_cast nonzero (F:=ResidueField V) (n:=4) (by decide)
  have ny : π Y=0 := by
    rw [nx,zero_mul,add_zero] at e1
    exact (mul_eq_zero.mp e1).resolve_right
      (by exact_mod_cast nonzero (F:=ResidueField V) (n:=9) (by decide))
  rw [nx,ny,zero_mul,zero_mul,zero_add,zero_add] at e3
  have nz : π Z=0 := (mul_eq_zero.mp e3).resolve_right
    (by exact_mod_cast nonzero (F:=ResidueField V) (n:=11) (by decide))
  exact hn.elim (fun he => he nx) (fun h => h.elim (fun he => he ny) (fun he => he nz))

end ResidualChart
end MF01.Hermite19.Jets
