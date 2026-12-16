import NLA.MF01.JetA19

open IsLocalRing
namespace MF01.Hermite19.Jets
open JetRadix

def vectorZ {F : Type*} [Field F] (x y z q : F) (i : ℕ) :=
  if i=3 then y else if i=4 then z else x*q^i

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

lemma termZ {z u b v X Y Z : V} (hz : π z=0) (hu : π u=17*π b)
    (hp : 19=v*X) (hy : z^3*b^2=v*Y) (hg : z^4=v*Z)
    {n j : ℕ} (hj : 15 ≤ j) (hj' : j≤16) {t : Term} (h : allowed n j t) :
    layer (z^j*v) (rawVal (z*1) (z*(19*u)) (z^9*b) t)
      (amount (vectorZ (π X) (π Y) (π Z) (π b)) (ruleZ j t)) := by
  obtain ⟨⟨k,i,l,r⟩,m⟩ := t
  obtain ⟨_,hle,hhi,hd,hf⟩ := h
  simp only [JetRadix.weight] at hle hhi hd hf
  rw [axis_term]
  simp only [ruleZ,JetRadix.weight,one_pow,one_mul]
  let N := i+9*l+r
  have hm : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField V) 19
  by_cases hi : i=0
  · subst i
    simp only [zero_add,pow_zero,one_mul,and_true] at hle hhi hd hf ⊢
    by_cases hp' : 19∣m
    · apply layer.weighted (s:=z^(9*l+r-j)*b^l*X*((m/19:ℤ):V)) hle
      · rw [div19 hp',hp];ring
      by_cases he : 9*l+r=j
      · have h3 : l≠3 := by omega
        have h4 : l≠4 := by omega
        simp [he,amount,vectorZ,h3,h4,intmod]
        ring_nf
        simp
      have hm' : (m:ResidueField V)=0 := (CharP.intCast_eq_zero_iff _ 19 _).mpr (by simpa using hp')
      rw [if_neg he]
      simp only [map_mul,map_pow,hz,zero_pow (by omega : 9*l+r-j≠0),zero_mul]
      split_ifs <;> simp [amount,intmod,hm']
    have hh : ¬(l=1 ∨ j=16) := fun he => hp' (hf trivial he)
    have hj0 : j=15 := by omega
    by_cases hl : l=0
    · subst l
      have hr : 19 ≤ r := by
        by_contra! he
        exact hp' (hd rfl (by omega) (.inr trivial))
      simp only [mul_zero,zero_add,pow_zero,one_mul] at hle ⊢
      apply layer.weighted (s:=z^(r-j-4)*Z*(m:V)) hle
      · conv_lhs => rw [show r-j=r-j-4+4 by omega,pow_add,hg]
        ring
      by_cases he : r=19
      · simp [he,hj0,amount,intmod,vectorZ]
      simp [show r≠j by omega,he,amount,hz,show r-j-4≠0 by omega]
    have hl' : l=2 := by omega
    subst l
    apply layer.weighted (s:=z^(9*2+r-j-3)*Y*(m:V)) hle
    · conv_lhs => rw [show 9*2+r-j=9*2+r-j-3+3 by omega,pow_add,← mul_assoc,
        mul_assoc _ (z^3),hy]
      ring
    by_cases he : 9*2+r=18
    · have hr : r=0 := by omega
      simp [hr,hj0,amount,intmod,vectorZ]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp [amount,hz,show 9*2+r-j-3≠0 by omega]
  apply layer.weighted (s:=z^(N-j)*(19*u)^(i-1)*u*b^l*X*(m:V)) hle
  · dsimp only [N]
    conv_lhs => rw [show (19*u)^i=(19*u)^(i-1)*(19*u) by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)],hp]
    rw [hp]
    ring
  have hlead : (19:ResidueField V)*π u=0 := by rw [hm,zero_mul]
  by_cases he : N=j ∧ i=1
  · have h3 : l+1≠3 := by dsimp [N] at he;omega
    have h4 : l+1≠4 := by dsimp [N] at he;omega
    have hh : i+9*l+r=j ∧ i=1 := he
    have hi' := hh.2
    subst i
    have hl1 : l ≠ 2 := by omega
    have hl2 : l ≠ 3 := by omega
    simp [N,hh.1,hu,amount,vectorZ,intmod,hl1,hl2,pow_succ]
    ring
  have he' : ¬(i+9*l+r=j ∧ i=1) := he
  simp only [map_mul,map_pow,map_ofNat,hlead,hz]
  simp [hi,he',amount]
  omega

end MF01.Hermite19.Jets
