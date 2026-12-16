import NLA.MF01.JetEvenATerms19

open IsLocalRing
namespace MF01.Hermite19.Jets.Even
open JetRadix

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

namespace Case
variable (g : Case V)

omit [CharP (ResidueField V) 19] in
lemma na : g.a≠0 := by
  intro he
  have hh := g.relation
  rw [he,zero_mul,zero_mul] at hh
  exact mul_ne_zero (show (19:V)≠0 by norm_num) g.nb hh.symm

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
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hr).resolve_right ((ResidualChart.unitK (V:=V)).map π).ne_zero)
  obtain ⟨v,X,Y,Z,nd,hp',hy,hz',hn⟩ := common 19 b (g.a^2) (pow_ne_zero _ g.na)
  have hc : v∣u^4 := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (n:=2) (by decide)).mp
    obtain ⟨c,he⟩ := (ResidualChart.unitK (V:=V)).exists_right_inv
    refine ⟨X*Y*c,?_⟩
    calc
      _ = u^8*3985034625*c := by rw [mul_assoc,he,mul_one,← pow_mul]
      _ = _ := by rw [rel,hp',hy];ring
  let pt := vectorA (π X) (π Y) (π Z)
  have h (n : ℕ) (hn : 15 ≤ n) (hn' : n≤17) {f : Terms} {A Z B : List Tag}
      (hs : Signature n f A Z B)
      (hr : layer (g.a^27) (read (g.a*u) (g.a*1) (g.a^9*b) f) 0) :
      trace pt A=0 := by
    have he := trace_value (pt:=pt) (r:=ruleA n) f hs.each
      (fun _ h => termA g.ra ru hp' hy hz' hc hn hn' h)
    have hv : g.a^n*v ∣ g.a^27 := by
      have hu' : v∣g.a^2 := ⟨_,hz'⟩
      exact (mul_dvd_mul_left (g.a^n) hu').trans (by rw [← pow_add]; exact pow_dvd_pow _ (by omega))
    rw [hs.lowA] at he
    exact he.unique (mul_ne_zero (pow_ne_zero _ g.na) nd) (hr.extend hv)
  obtain ⟨h1,h2,h3⟩ := g.axis g.ra hu (mul_one g.a).symm hb
  have e1 := h 15 (by decide) (by decide) sig1 h1
  have e2 := h 17 (by decide) (by decide) sig2 h2
  have e3 := h 17 (by decide) (by decide) sig3 h3
  norm_num [pt,vectorA,trace,amount] at e1 e2 e3
  have nx : π X=0 := by
    linear_combination 8*e1+2*e2+3*e3-(11*π X+10*π Y+3*π Z)*hp
  have ny : π Y=0 := by
    linear_combination 5*e1+18*e2+8*e3-(22*π X+22*π Y+12*π Z)*hp
  have nz : π Z=0 := by
    linear_combination 5*e2+12*e3-(12*π X+9*π Y+11*π Z)*hp
  exact hn.elim (fun he => he nx) (fun h => h.elim (fun he => he ny) (fun he => he nz))

end Case
end MF01.Hermite19.Jets.Even
