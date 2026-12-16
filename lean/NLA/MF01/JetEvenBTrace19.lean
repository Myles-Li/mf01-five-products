import NLA.MF01.JetEvenBTerms19
import NLA.MF01.JetEvenBKernel19

open IsLocalRing
namespace MF01.Hermite19.Jets.Even
open JetRadix

variable {V : ValuationSubring K}
local notation "π" => residue V

structure Scale (g : Case V) (w x y : V) : Prop where
  hw : residue V w=0
  hz : g.z=w*y
  ha : g.a=w*x
  small : ∃ l, w^9=g.b*l ∧ residue V l=0

namespace Scale

variable {g : Case V} {w x y : V} (s : Scale g w x y)

include s in
lemma smallB :
    layer (g.b^3) (read (w*y) (w*x) g.b c1) 0 ∧
    layer (g.b^3) (read (w*y) (w*x) g.b c2) 0 ∧
    layer (g.b^3) (read (w*y) (w*x) g.b c3) 0 := by
  rw [← s.hz,← s.ha]
  apply g.raw
  intro i j k hh
  rw [s.hz,s.ha,mul_pow,mul_pow]
  by_cases hk : 4 ≤ k
  · exact layer.power g.rb (n:=3) (k:=k) (by omega) _ (mul_comm _ _) (dvd_refl _)
  obtain ⟨l,hl,_⟩ := s.small
  have hix : 9*(3-k) ≤ i+j := by omega
  let n := i+j-9*(3-k)
  refine ⟨w^n*l^(3-k)*y^i*x^j,?_,?_⟩
  · calc
      _ = w^(9*(3-k)+n)*g.b^k*y^i*x^j := by
        rw [show 9*(3-k)+n=i+j from Nat.add_sub_of_le hix,pow_add]
        ring
      _ = g.b^(3-k+k)*w^n*l^(3-k)*y^i*x^j := by
        rw [pow_add w,pow_mul,hl,mul_pow,pow_add g.b]
        ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega)];ring
  simp [s.hw,zero_pow (show n≠0 by dsimp [n];omega)]

variable [CharP (ResidueField V) 19]
variable {d A B H G : V}

include s in
lemma equation {n : ℕ} (hn : 15≤n) (hn' : n≤17)
    (nd : d≠0) (ha : g.b*w^(n-9)*x=d*A) (hc : g.b^2*w^3*x=d*B)
    (hh : g.b^3=d*H) (hg : g.z^19=d*G)
    {t : Terms} {u v r : List Tag} (hs : Signature n t u v r)
    (ht : layer (g.b^3) (read (w*y) (w*x) g.b t) 0) :
    trace (vectorB (π x) (π y) (π A) (π B) (π H) (π G) n) r=0 := by
  obtain ⟨l,hb,hl⟩ := s.small
  have hp : 19=x*y^8*l*3985034625 := by
    apply mul_left_cancel₀ g.nb
    have he := g.relation
    rw [s.ha,s.hz] at he
    calc
      _ = w^9*x*y^8*3985034625 := by linear_combination -he
      _ = _ := by rw [hb];ring
  rw [s.hz] at hg
  have he := trace_value (pt:=vectorB (π x) (π y) (π A) (π B) (π H) (π G) n)
    (r:=ruleB n) t hs.each (fun _ h => termB s.hw hl hp hb hn hn' ha hc hh hg h)
  rw [hs.lowB] at he
  exact he.unique nd (ht.extend ⟨H,hh⟩)

include s in
lemma first (nd : d≠0) (ha : g.b*w^6*x=d*A) (hc : g.b^2*w^3*x=d*B)
    (hh : g.b^3=d*H) (hg : g.z^19=d*G) :
    π A*f (π x) (π y)+π B*j1 (π x) (π y)+π H*11+π G*10=0 := by
  have h := s.equation (n:=15) (by decide) (by decide) nd ha hc hh hg sig1 s.smallB.1
  norm_num [vectorB,trace,amount] at h
  unfold f j1
  linear_combination h

include s in
lemma second (nd : d≠0) (ha : g.b*w^8*x=d*A) (hc : g.b^2*w^3*x=d*B)
    (hh : g.b^3=d*H) (hg : g.z^19=d*G) :
    π A*p (π x) (π y)+π B*j2 (π x) (π y)+π H*7+π G=0 ∧
    π A*q (π x) (π y)+π B*j3 (π x) (π y)+π H*4+π G*12=0 := by
  have h := s.equation (n:=17) (by decide) (by decide) nd ha hc hh hg sig2 s.smallB.2.1
  have t := s.equation (n:=17) (by decide) (by decide) nd ha hc hh hg sig3 s.smallB.2.2
  norm_num [vectorB,trace,amount] at h t
  unfold p q j2 j3
  constructor
  · linear_combination h
  linear_combination t

end Scale
end MF01.Hermite19.Jets.Even
