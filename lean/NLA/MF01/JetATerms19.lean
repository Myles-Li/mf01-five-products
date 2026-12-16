import NLA.MF01.JetLayers19

open IsLocalRing
namespace MF01.Hermite19.Jets
open JetRadix

variable {V : ValuationSubring K}
local notation "π" => residue V

lemma div19 {m : ℤ} (h : 19∣m) : (m:V)=19*((m/19:ℤ):V) := by
  have hh := congrArg (Int.cast (R:=V)) (Int.mul_ediv_cancel' h)
  rw [Int.cast_mul,Int.cast_ofNat] at hh
  exact hh.symm

lemma layer.weighted {w v r s : V} {e : ResidueField V} {n N : ℕ}
    (hn : n ≤ N) (he : w^(N-n)*r=v*s) (hs : π s=e) : layer (w^n*v) (w^N*r) e := by
  refine ⟨s,?_,hs⟩
  rw [mul_assoc,← he,← mul_assoc,← pow_add,Nat.add_sub_of_le hn]

def vectorA {F : Type*} [Field F] (x y z : F) (i : ℕ) :=
  if i=0 then x else if i=1 then y else z

variable [CharP (ResidueField V) 19]

lemma termA {a u b v X Y Z : V}
    (ha : π a=0) (hu : π u=0)
    (hp : 19=v*X) (hb : b=v*Y) (hz : a^3=v*Z) (hc : v∣u^4)
    {n j : ℕ} (hn : 15 ≤ n) (hn' : n≤16) {t : Term} (h : allowed n j t) :
    layer (a^n*v) (rawVal (a*u) (a*1) (a^9*b) t)
      (amount (vectorA (π X) (π Y) (π Z)) (ruleA n t)) := by
  obtain ⟨⟨k,i,l,r⟩,m⟩ := t
  obtain ⟨hle,_,hhi,hd,_⟩ := h
  simp only [JetRadix.weight] at hle hhi hd
  rw [axis_term]
  simp only [ruleA,JetRadix.weight,one_pow,mul_one]
  let N := i+9*l+r
  by_cases hl : l=0
  · subst l
    simp only [mul_zero,add_zero,pow_zero,mul_one] at hle hhi hd ⊢
    by_cases hr : r=0
    · subst r
      simp only [add_zero,pow_zero,one_mul,if_true,and_true] at hle hhi hd ⊢
      by_cases hi : i≤18
      · have hm := hd trivial hi (by simp)
        apply layer.weighted (s:=a^(i-n)*(X*((m/19:ℤ):V))) hle
        · rw [div19 hm,hp];ring
        by_cases he : i=n
        · subst i
          simp [amount,vectorA,intmod]
        rw [map_mul,zero_pow_map ha (by omega),zero_mul]
        by_cases hj : i=n+3
        · have ht : (m:ResidueField V)=0 := (CharP.intCast_eq_zero_iff _ 19 _).mpr
            (by simpa using hm)
          simp [hj,amount,vectorA,intmod,ht]
        simp [he,hj,amount]
      apply layer.weighted (s:=a^(i-n-3)*Z*(m:V)) hle
      · conv_lhs => rw [show i-n=i-n-3+3 by omega,pow_add,hz]
        ring
      by_cases he : i=n+3
      · simp [he,amount,vectorA,intmod]
      have hnz : i-n-3≠0 := by omega
      rw [map_mul,map_mul,zero_pow_map ha hnz,zero_mul,zero_mul]
      simp [show i≠n by omega,he,amount]
    rw [if_neg hr,amount]
    by_cases hi : i+r ≤ 18
    · by_cases hr' : r<5
      · have hm := hd trivial hi (.inl hr')
        apply layer.weighted (s:=a^(i+r-n)*u^r*X*((m/19:ℤ):V)) hle
        · rw [div19 hm,hp];ring
        simp [hu,hr]
      obtain ⟨c,he⟩ := hc
      apply layer.weighted (s:=a^(i+r-n)*u^(r-4)*c*(m:V)) hle
      · rw [show u^r=u^(r-4)*u^4 by rw [← pow_add,Nat.sub_add_cancel (by omega)],he]
        ring
      simp [hu,zero_pow (by omega : r-4≠0)]
    apply layer.weighted (s:=a^(i+r-n-3)*Z*u^r*(m:V)) hle
    · conv_lhs => rw [show i+r-n=i+r-n-3+3 by omega,pow_add,hz]
      ring
    simp [hu,hr]
  apply layer.weighted (s:=a^(N-n)*u^r*Y*b^(l-1)*(m:V)) hle
  · dsimp [N]
    rw [show b^l=b*b^(l-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
    rw [hb]
    ring
  by_cases hr : r=0
  · subst r
    by_cases he : i+9*l=n
    · have hl' : l=1 := by omega
      simp [N,hl',amount,vectorA,intmod,show i+9=n by omega]
    have hnz : N-n≠0 := by dsimp [N];omega
    simp [ha,N,he,hl,amount,show i+9*l-n≠0 by omega]
  simp [hu,hr,amount]

end MF01.Hermite19.Jets
