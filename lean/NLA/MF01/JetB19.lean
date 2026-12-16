import NLA.MF01.JetBTerms19

open IsLocalRing
namespace MF01.Hermite19.Jets
open JetRadix

variable {F : Type*} [Field F] [CharP F 19]

def f5 (x y : F) := y^5*8+y^4*x*7+y^3*x^2*9+y^2*x^3*13+y*x^4*12+x^5*9
def f6 (x y : F) := y^6+y^5*x*6+y^4*x^2*2+y^3*x^3*2+y^2*x^4*17+y*x^5*7+x^6*18

lemma b_kernel {x y : F} (h : f5 x y=0) (g : f6 x y=0) : x=0 ∧ y=0 := by
  have hp : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  unfold f5 at h
  unfold f6 at g
  have hy : y^9=0 := by
    linear_combination (12*y^4+3*y^3*x+14*y^2*x^2+10*y*x^3+6*x^4)*h+
      (6*y^2*x+8*y*x^2+16*x^3)*g-
      (5*y^9+6*y^8*x+15*y^7*x^2+23*y^6*x^3+29*y^5*x^4+32*y^4*x^5+
        31*y^3*x^6+40*y^2*x^7+22*y*x^8+18*x^9)*hp
  have hy' := eq_zero_of_pow_eq_zero hy
  subst y
  norm_num at h
  exact ⟨h.resolve_right
    (by exact_mod_cast nonzero (F:=F) (n:=9) (by decide)),rfl⟩

namespace ResidualChart

variable {V : ValuationSubring K} (g : ResidualChart V)
local notation "π" => residue V

lemma smallB {w x y l : V} (hw : π w=0)
    (hz : g.z=w*y) (ha : g.a=w*x) (hb : w^9=g.b*l) :
    layer (g.b^2) (read (w*y) (w*x) g.b c1) 0 ∧
    layer (g.b^2) (read (w*y) (w*x) g.b c2) 0 ∧
    layer (g.b^2) (read (w*y) (w*x) g.b c3) 0 := by
  rw [← hz,← ha]
  apply g.raw
  intro i j k hh
  rw [hz,ha,mul_pow,mul_pow]
  by_cases hk : 3 ≤ k
  · exact layer.power g.rb (n:=2) (k:=k) (by omega) _ (mul_comm _ _) (dvd_refl _)
  have hix : 9*(2-k) ≤ i+j := by omega
  let n := i+j-9*(2-k)
  refine ⟨w^n*l^(2-k)*y^i*x^j,?_,?_⟩
  · calc
      _ = w^(9*(2-k)+n)*g.b^k*y^i*x^j := by
        rw [show 9*(2-k)+n=i+j from Nat.add_sub_of_le hix,pow_add]
        ring
      _ = g.b^(2-k+k)*w^n*l^(2-k)*y^i*x^j := by
        rw [pow_add w,pow_mul,hb,mul_pow,pow_add g.b]
        ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega)];ring
  simp [hw,zero_pow (show n≠0 by dsimp [n];omega)]

variable [CharP (ResidueField V) 19]

lemma caseB {w x y l : V} (hw : π w=0) (hl : π l=0)
    (hz : g.z=w*y) (ha : g.a=w*x) (hb : w^9=g.b*l)
    (hn : π x≠0 ∨ π y≠0) : False := by
  have nw : w≠0 := fun he => g.nz (by rw [hz,he,zero_mul])
  have nx : x≠0 := fun he => g.na (by rw [ha,he,mul_zero])
  have hp : 19=x*y^8*l*3985034625 := by
    apply mul_left_cancel₀ g.nb
    have hh := g.relation
    rw [ha,hz] at hh
    calc
      _ = w^9*x*y^8*3985034625 := by linear_combination -hh
      _ = _ := by rw [hb];ring
  have h (n j : ℕ) (hn : 15 ≤ n) (hn' : n≤16) {f : Terms} {A Z B : List Tag}
      (hs : Signature n j f A Z B)
      (hr : layer (g.b^2) (read (w*y) (w*x) g.b f) 0) :
      ∃ v k : V, w^(n-9)*x*v+g.b*k=0 ∧
        π v=trace (leftB (π x) (π y) n) B ∧ π k=trace rightB B := by
    have he := pairLayer.traced (x:=leftB (π x) (π y) n) (y:=rightB)
      (r:=ruleB n) f hs.each (fun _ h => termB hw hl hp hb hn hn' h)
    rw [hs.lowB] at he
    obtain ⟨v,k,hv,rv,rk⟩ := he
    obtain ⟨c,hc,rc⟩ := hr
    refine ⟨v,k-c,?_,rv,by rw [map_sub,rc,sub_zero,rk]⟩
    apply mul_left_cancel₀ g.nb
    linear_combination hc-hv
  obtain ⟨h1,h2,h3⟩ := g.smallB hw hz ha hb
  obtain ⟨p,r,e1,hp1,hr1⟩ := h 15 15 (by decide) (by decide) sig1 h1
  obtain ⟨q,s,e2,hq2,hs2⟩ := h 16 16 (by decide) (by decide) sig2 h2
  obtain ⟨u,t,e3,_,ht3⟩ := h 16 15 (by decide) (by decide) sig3 h3
  norm_num [leftB,rightB,trace,amount] at hp1 hq2 ht3
  have hs : π s=0 := by rw [hs2];norm_num [rightB,trace,amount]
  have ht : π t≠0 := by
    rw [ht3]
    exact_mod_cast nonzero (F:=ResidueField V) (n:=18) (by decide)
  have he1 : p*t=w*u*r := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 6 nw) nx)
    linear_combination t*e1-r*e3
  have he2 : q*t=u*s := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 7 nw) nx)
    linear_combination t*e2-s*e3
  have hp0 : π p=0 := by
    have he := congrArg π he1
    rw [map_mul,map_mul,map_mul,hw,zero_mul,zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_right ht
  have hq0 : π q=0 := by
    have he := congrArg π he2
    rw [map_mul,map_mul,hs,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right ht
  have h5 : f5 (π x) (π y)=0 := by unfold f5;rw [← hp0,hp1];ring
  have h6 : f6 (π x) (π y)=0 := by unfold f6;rw [← hq0,hq2];ring
  obtain ⟨hxx,hyy⟩ := b_kernel h5 h6
  exact hn.elim (fun he => he hxx) (fun he => he hyy)

end ResidualChart
end MF01.Hermite19.Jets
