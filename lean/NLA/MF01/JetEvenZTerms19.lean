import NLA.MF01.JetEvenA19

open IsLocalRing
namespace MF01.Hermite19.Jets.Even
open JetRadix

def vectorZ {F : Type*} [Field F] (x y z q : F) (i : ℕ) :=
  if i=3 then y else if i=4 then z else x*q^i

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

lemma termZ {z u b v X Z : V} (hz : π z=0) (hu : π u=17*π b)
    (hp : 19=v*X) (hg : z^2=v*Z)
    {j : ℕ} (hj : 15 ≤ j) (hj' : j≤17) {t : Term} (h : allowed j t) :
    layer (z^j*v) (rawVal (z*1) (z*(19*u)) (z^9*b) t)
      (amount (vectorZ (π X) 0 (π Z) (π b)) (ruleZ j t)) := by
  obtain ⟨⟨k,i,l,r⟩,m⟩ := t
  obtain ⟨hle,hhi,hd,hf,_⟩ := h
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
    have hh : ¬(l=1 ∨ l=2) := fun he => hp' (hf trivial he)
    have hr : 19 ≤ 9*l+r := by
      by_contra! he
      have hl : l=0 := by omega
      exact hp' (hd hl (by omega) (.inr trivial))
    apply layer.weighted (s:=z^(9*l+r-j-2)*Z*b^l*(m:V)) hle
    · conv_lhs => rw [show 9*l+r-j=9*l+r-j-2+2 by omega,pow_add,hg]
      ring
    by_cases he : 9*l+r=j+2
    · have hl : l=0 := by omega
      simp [hl,show r=j+2 by omega,amount,intmod,vectorZ]
    rw [if_neg (by omega),if_neg (by omega)]
    simp [he,amount,hz,show 9*l+r-j-2≠0 by omega]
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

end MF01.Hermite19.Jets.Even
