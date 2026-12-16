import NLA.MF01.JetLastZ19

open IsLocalRing
namespace MF01.Hermite19.Jets.Cubic.Last
open JetRadix Tri.Even Co

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

namespace Raw
variable {g : Case V} (raw : Raw g)
include raw

set_option maxHeartbeats 1300000 in
lemma caseB {w x y l : V} (hw : π w=0) (hl : π l=0)
    (hz : g.z=w*y) (ha : g.a=w*x) (hb : w^9=g.b*l)
    (hn : π x≠0 ∨ π y≠0) : False := by
  have nw : w≠0 := fun he => g.nz (by rw [hz,he,zero_mul])
  have nx : x≠0 := fun he => g.na (by rw [ha,he,mul_zero])
  have hp : 19=x*y^8*l*3985034625 := by
    apply mul_left_cancel₀ g.nb
    have hh := g.parameters
    rw [ha,hz] at hh
    calc
      _ = w^9*x*y^8*3985034625 := by linear_combination -hh
      _ = _ := by rw [hb];ring
  have h (n : ℕ) (hn : 15 ≤ n) (hn' : n≤16) {f : Tri Terms} {A Z B : Tags}
      (hs : Signs n f A Z B)
      (hr : layer (g.b^2) (read3 (w*y) (w*x) g.b g.v f) 0) :
      ∃ v k : V, w^(n-9)*x*v+g.b*k=0 ∧
        π v=stamp (π g.v) (leftB (π x) (π y) n) B ∧ π k=stamp (π g.v) rightB B := by
    have step {f : Terms} {A Z B : List Tag} (s : Single n f A Z B) :
        pairLayer (g.b*w^(n-9)*x) (g.b^2) (read (w*y) (w*x) g.b f)
          (trace (leftB (π x) (π y) n) B) (trace rightB B) := by
      have he := pairLayer.traced (x:=leftB (π x) (π y) n) (y:=rightB)
        (r:=ruleB n) f s.each (fun _ h => termB hw hl hp hb hn hn' h)
      rw [s.lowB] at he
      exact he
    have he := stamp_pair (v:=g.v) (f:=f) (x:=B) (step hs.1) (step hs.2.1) (step hs.2.2)
    obtain ⟨v,k,hv,rv,rk⟩ := he
    obtain ⟨c,hc,rc⟩ := hr
    refine ⟨v,k-c,?_,rv,by rw [map_sub,rc,sub_zero,rk]⟩
    apply mul_left_cancel₀ g.nb
    linear_combination hc-hv
  obtain ⟨h1,h2,h3⟩ := raw.smallB hw hz ha hb
  obtain ⟨p,r,e1,hp1,hr1⟩ := h 15 (by decide) (by decide) sig1 h1
  obtain ⟨q,s,e2,hq2,hs2⟩ := h 16 (by decide) (by decide) sig2 h2
  obtain ⟨u,t,e3,hu3,ht3⟩ := h 16 (by decide) (by decide) sig3 h3
  have hr := Tri.relation_map _ π g.root
  have hs : π s=atV (π g.v) b28 := by rw [hs2];norm_num [stamp,bs2,rightB,trace,amount,atV,b28]
  have ht : π t=atV (π g.v) b38 := by rw [ht3];norm_num [stamp,bs3,rightB,trace,amount,atV,b38]
  have he1 : p*s=w*q*r := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 6 nw) nx)
    linear_combination s*e1-r*e2
  have he2 : q*t=u*s := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 7 nw) nx)
    linear_combination t*e2-s*e3
  have hp0 : π p=0 := by
    have he := congrArg π he1
    rw [map_mul,map_mul,map_mul,hw,zero_mul,zero_mul,hs] at he
    exact (mul_eq_zero.mp he).resolve_right (units hr).2.2.2.1
  have h5 : lead (π g.v) (π x) (π y)=0 := by
    rw [← hp0,hp1]
    norm_num [lead,stamp,bs1,leftB,trace,amount,atV,b10,b11,b12,b13,b14,b15]
    ring
  have h6 : second (π g.v) (π x) (π y)=π q := by
    rw [hq2]
    norm_num [second,stamp,bs2,leftB,trace,amount,atV,b20,b21,b22,b23,b24,b25,b26]
    ring
  have h7 : third (π g.v) (π x) (π y)=π u := by
    rw [hu3]
    norm_num [third,stamp,bs3,leftB,trace,amount,atV,b30,b31,b32,b33,b34,b35,b36]
    ring
  obtain ⟨hxx,hyy⟩ := kernelB hr h5 (by rw [h6,h7,← hs,← ht,← map_mul,← map_mul,he2])
  exact hn.elim (fun h => h hxx) (fun h => h hyy)

theorem exclude : False := by
  rcases (PreValuationRing.iff_dvd_total.mp
      (inferInstance : PreValuationRing V)).total g.a g.z with ha|hz
  · by_cases hb : g.a^9 ∣ g.b
    · exact raw.caseA ha hb
    obtain ⟨l,hl,rl⟩ := reverse_divisor hb
    obtain ⟨y,hy⟩ := ha
    exact raw.caseB g.ra rl hy (mul_one g.a).symm hl (.inl (by simp))
  by_cases hb : g.z^9 ∣ g.b
  · exact raw.caseZ hb
  obtain ⟨l,hl,rl⟩ := reverse_divisor hb
  obtain ⟨x,hx⟩ := hz
  exact raw.caseB g.rz rl (mul_one g.z).symm hx hl (.inr (by simp))

end Raw
end MF01.Hermite19.Jets.Cubic.Last
