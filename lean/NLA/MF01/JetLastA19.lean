import NLA.MF01.JetLastScales19

open IsLocalRing
namespace MF01.Hermite19.Jets.Cubic.Last
open JetRadix Tri.Even Co

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

namespace Raw
variable {g : Case V} (raw : Raw g)
include raw

lemma caseA (hz : g.a∣g.z) (hb : g.a^9 ∣ g.b) : False := by
  obtain ⟨u,hu⟩ := hz
  obtain ⟨b,hb⟩ := hb
  have rel : u^8*3985034625=19*b := by
    apply mul_left_cancel₀ (pow_ne_zero 9 g.na)
    have he := g.parameters
    rw [hu,hb] at he
    linear_combination he
  have hp : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField V) 19
  have ru : π u=0 := by
    have hr := congrArg π rel
    rw [map_mul,map_mul,map_pow,map_ofNat π 19,hp,zero_mul] at hr
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hr).resolve_right ((ResidualChart.unitK (V:=V)).map π).ne_zero)
  obtain ⟨v,X,Y,Z,nd,hp',hy,hz',hn⟩ := common 19 b (g.a^3) (pow_ne_zero _ g.na)
  have hc : v∣u^4 := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (n:=2) (by decide)).mp
    obtain ⟨c,he⟩ := (ResidualChart.unitK (V:=V)).exists_right_inv
    refine ⟨X*Y*c,?_⟩
    calc
      _ = u^8*3985034625*c := by rw [mul_assoc,he,mul_one,← pow_mul]
      _ = _ := by rw [rel,hp',hy];ring
  let pt := vectorA (π X) (π Y) (π Z)
  have h (n : ℕ) (hn : 15 ≤ n) (hn' : n≤16) {f : Tri Terms} {A Z B : Tags}
      (hs : Signs n f A Z B)
      (hr : layer (g.a^19) (read3 (g.a*u) (g.a*1) (g.a^9*b) g.v f) 0) :
      stamp (π g.v) pt A=0 := by
    have step {f : Terms} {A Z B : List Tag} (s : Single n f A Z B) :
        layer (g.a^n*v) (read (g.a*u) (g.a*1) (g.a^9*b) f) (trace pt A) := by
      have he := layer.trace_value (pt:=pt) (r:=ruleA n) f s.each
        (fun _ h => termA g.ra ru hp' hy hz' hc hn hn' h)
      rw [s.lowA] at he
      exact he
    have he := stamp_layer (v:=g.v) (f:=f) (x:=A) (step hs.1) (step hs.2.1) (step hs.2.2)
    have hv : g.a^n*v ∣ g.a^19 := by
      have hu' : v∣g.a^3 := ⟨_,hz'⟩
      exact (mul_dvd_mul_left (g.a^n) hu').trans (by rw [← pow_add]; exact pow_dvd_pow _ (by omega))
    exact he.unique (mul_ne_zero (pow_ne_zero _ g.na) nd) (hr.extend hv)
  obtain ⟨h1,h2,h3⟩ := raw.axis g.ra hu (mul_one g.a).symm hb
  have e1 := h 15 (by decide) (by decide) sig1 h1
  have e2 := h 16 (by decide) (by decide) sig2 h2
  have e3 := h 16 (by decide) (by decide) sig3 h3
  norm_num [pt,vectorA,stamp,as1,as2,as3,trace,amount] at e1 e2 e3
  have he := kernelA (Tri.relation_map _ π g.root) (x:=π X) (y:=π Y) (z:=π Z)
  have hu : π X=0 ∧ π Y=0 ∧ π Z=0 := by
    apply he
    · norm_num [atV,a10,a11]
      linear_combination e1
    · norm_num [atV,a20,a21,a22]
      linear_combination e2
    norm_num [atV,a30,a31,a32]
    linear_combination e3
  exact hn.elim (fun h => h hu.1) (fun h => h.elim (fun a => a hu.2.1) (fun a => a hu.2.2))

end Raw
end MF01.Hermite19.Jets.Cubic.Last
