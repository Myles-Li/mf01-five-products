import NLA.MF01.JetZ19

open IsLocalRing
namespace MF01.Hermite19.Jets
open JetRadix

variable {V : ValuationSubring K}
local notation "π" => residue V

def pairLayer (r s x : V) (h k : ResidueField V) : Prop :=
  ∃ u v, x=r*u+s*v ∧ π u=h ∧ π v=k

def leftB {F : Type*} [Field F] (x y : F) (n i : ℕ) :=
  if i=8 then 0 else y^(n-10-i)*x^i

def rightB {F : Type*} [Field F] (i : ℕ) : F := if i=8 then 1 else 0

namespace pairLayer

lemma left {r s x u : V} {h : ResidueField V} (he : x=r*u) (hπ : π u=h) :
    pairLayer r s x h 0 := ⟨u,0,by rw [he,mul_zero,add_zero],hπ,map_zero _⟩

lemma right {r s x v : V} {k : ResidueField V} (he : x=s*v) (hπ : π v=k) :
    pairLayer r s x 0 k := ⟨0,v,by rw [he,mul_zero,zero_add],map_zero _,hπ⟩

lemma add {r s x y : V} {h k a b : ResidueField V}
    (hx : pairLayer r s x h k) (hy : pairLayer r s y a b) : pairLayer r s (x+y) (h+a) (k+b) := by
  obtain ⟨u,v,rfl,rfl,rfl⟩ := hx
  obtain ⟨p,q,rfl,rfl,rfl⟩ := hy
  exact ⟨u+p,v+q,by ring,map_add _ _ _,map_add _ _ _⟩

lemma traced {n j : ℕ} {d e z a b : V} {x y : ℕ → ResidueField V} {r : Rule} (f : Terms)
    (hf : ∀ t ∈ f, allowed n j t)
    (h : ∀ t, allowed n j t → pairLayer d e (rawVal z a b t)
      (amount x (r t)) (amount y (r t))) :
    pairLayer d e (read z a b f) (trace x (f.filterMap r)) (trace y (f.filterMap r)) := by
  induction f with
  | nil => exact left (u:=0) (by simp [read]) (map_zero _)
  | cons t ts ih =>
    rw [read,trace_cons,trace_cons]
    exact (h t (hf _ (by simp))).add (ih (fun v hv => hf v (by simp [hv])))

end pairLayer

lemma termB_eq {w x y b : V} (t : Term) :
    rawVal (w*y) (w*x) b t =
      w^(t.1.z+t.1.a)*y^t.1.z*x^t.1.a*b^t.1.b*(t.2:V) := by
  rw [rawVal,val,mul_pow,mul_pow,pow_add]
  ring

variable [CharP (ResidueField V) 19]

lemma termB {w x y b l : V} (hw : π w=0) (hl : π l=0)
    (hp : 19=x*y^8*l*3985034625) (hb : w^9=b*l)
    {n j : ℕ} (hn : 15 ≤ n) (hn' : n≤16) {t : Term} (h : allowed n j t) :
    pairLayer (b*w^(n-9)*x) (b^2) (rawVal (w*y) (w*x) b t)
      (amount (leftB (π x) (π y) n) (ruleB n t)) (amount rightB (ruleB n t)) := by
  obtain ⟨⟨k,i,v,r⟩,m⟩ := t
  obtain ⟨hle,_,hhi,hd,hf⟩ := h
  simp only [JetRadix.weight] at hle hhi hd hf
  rw [termB_eq]
  let tmp : Option Tag :=
    if i+9*v+r=n ∧ v=1 ∧ 0 < i then some (i-1,m%19)
    else if i+9*v+r=18 ∧ v=2 then some (8,m%19)
    else none
  change pairLayer _ _ (w^(r+i)*y^r*x^i*b^v*(m:V))
    (amount (leftB (π x) (π y) n) tmp) (amount rightB tmp)
  unfold tmp
  have hv : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases hv with rfl|rfl|rfl
  · rw [if_neg (by omega),if_neg (by omega),amount,amount,pow_zero,mul_one]
    by_cases hlarge : 19 ≤ i+r
    · apply pairLayer.right (v:=w^(i+r-18)*l^2*y^r*x^i*(m:V))
      · conv_lhs =>
          rw [show r+i=i+r-18+9*2 by omega,pow_add,pow_mul,hb]
        ring
      simp [hw,zero_pow (by omega : i+r-18≠0)]
    by_cases hi : i=0
    · subst i
      have hm := hd rfl (by omega) (.inr rfl)
      apply pairLayer.left (u:=w^(r-n)*l^2*y^(r+8)*3985034625*((m/19:ℤ):V))
      · rw [pow_zero,mul_one,Nat.add_zero]
        rw [show w^r=w^(n-9)*w^9*w^(r-n) by rw [← pow_add,← pow_add];congr 1;omega,
          hb,div19 hm,hp]
        ring
      simp [hl]
    apply pairLayer.left (u:=w^(i+r-n)*l*y^r*x^(i-1)*(m:V))
    · conv_lhs =>
        rw [show r+i=n-9+9+(i+r-n) by omega,pow_add w,pow_add w,hb,
          show x^i=x^(i-1)*x by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      ring
    simp [hl]
  · by_cases hi : i=0
    · subst i
      have hm := hf rfl (.inl rfl)
      rw [if_neg (by omega),if_neg (by omega),amount,amount,pow_zero,mul_one,pow_one]
      apply pairLayer.left (u:=w^(9+r-n)*l*y^(r+8)*3985034625*((m/19:ℤ):V))
      · rw [Nat.add_zero]
        rw [show w^r=w^(n-9)*w^(9+r-n) by rw [← pow_add];congr 1;omega,div19 hm,hp]
        ring
      simp [hl]
    by_cases he : i+9*1+r=n
    · have hh : i-1≠8 := by omega
      rw [if_pos (show i+9*1+r=n ∧ (1:ℕ)=1 ∧ 0 < i by omega),amount,amount,
        rightB,if_neg hh,zero_mul,leftB,if_neg hh]
      apply pairLayer.left (u:=y^r*x^(i-1)*(m:V))
      · rw [show n-9=r+i by omega,pow_one]
        conv_lhs => rw [show x^i=x^(i-1)*x by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
        ring
      rw [map_mul,map_mul,map_pow,map_pow,map_intCast,intmod,show n-10-(i-1)=r by omega]
    rw [if_neg (by omega),if_neg (by omega),amount,amount,pow_one]
    apply pairLayer.left (u:=w^(i+9+r-n)*y^r*x^(i-1)*(m:V))
    · conv_lhs =>
        rw [show r+i=n-9+(i+9+r-n) by omega,pow_add w,
          show x^i=x^(i-1)*x by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      ring
    simp [hw,zero_pow (by omega : i+9+r-n≠0)]
  rw [if_neg (by omega)]
  by_cases he : i+9*2+r=18
  · rw [if_pos (by omega),amount,amount,leftB,rightB,if_pos rfl,if_pos rfl,
      zero_mul,one_mul,intmod]
    have hi : i=0 := by omega
    have hr : r=0 := by omega
    subst i r
    apply pairLayer.right (v:=(m:V))
    · simp
    rw [map_intCast]
  rw [if_neg (by omega),amount,amount]
  apply pairLayer.right (v:=w^(r+i)*y^r*x^i*(m:V))
  · ring
  simp [hw,zero_pow (by omega : r+i≠0)]

end MF01.Hermite19.Jets
