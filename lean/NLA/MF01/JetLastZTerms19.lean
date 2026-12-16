import NLA.MF01.JetExcludeOrdinary19

open IsLocalRing
namespace MF01.Hermite19.Jets.Cubic.Last
open JetRadix

def ruleLast (n : ℕ) (t : Term) : Option Tag :=
  if JetRadix.weight t.1=n ∧ t.1.a=0 then some (t.1.b,t.2/19%19)
  else if JetRadix.weight t.1=n ∧ t.1.a=1 then some (t.1.b+1,17*t.2%19)
  else if JetRadix.weight t.1=n+2 ∧ t.1.a=0 ∧ t.1.b=2 then some (3,t.2%19)
  else if JetRadix.weight t.1=n+3 ∧ t.1.a=0 ∧ t.1.b=0 then some (4,t.2%19)
  else none

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

lemma termZ {z u b v X Y Z : V} (hz : π z=0) (hu : π u=17*π b)
    (hp : 19=v*X) (hy : z^2*b^2=v*Y) (hg : z^3=v*Z)
    {j : ℕ} (hj : 15 ≤ j) (hj' : j≤16) {t : Term} (h : allowed j 15 t) :
    layer (z^j*v) (rawVal (z*1) (z*(19*u)) (z^9*b) t)
      (amount (vectorZ (π X) (π Y) (π Z) (π b)) (ruleLast j t)) := by
  obtain ⟨⟨k,i,l,r⟩,m⟩ := t
  obtain ⟨hle,_,hhi,hd,hf⟩ := h
  simp only [JetRadix.weight] at hle hhi hd hf
  rw [axis_term]
  simp only [ruleLast,JetRadix.weight,one_pow,one_mul]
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
    have hh : l≠1 := fun he => hp' (hf trivial (.inl he))
    by_cases hl : l=0
    · subst l
      have hr : 19 ≤ r := by
        by_contra! he
        exact hp' (hd rfl (by omega) (.inr trivial))
      simp only [mul_zero,zero_add,pow_zero,one_mul] at hle ⊢
      apply layer.weighted (s:=z^(r-j-3)*Z*(m:V)) hle
      · conv_lhs => rw [show r-j=r-j-3+3 by omega,pow_add,hg]
        ring
      by_cases he : r=j+3
      · simp [he,amount,intmod,vectorZ]
      simp [show r≠j by omega,he,amount,hz,show r-j-3≠0 by omega]
    have hl' : l=2 := by omega
    subst l
    apply layer.weighted (s:=z^(9*2+r-j-2)*Y*(m:V)) hle
    · conv_lhs => rw [show 9*2+r-j=9*2+r-j-2+2 by omega,pow_add,← mul_assoc,
        mul_assoc _ (z^2),hy]
      ring
    by_cases he : 9*2+r=j+2
    · have hr : r=0 := by omega
      have hj0 : j=16 := by omega
      simp [hr,hj0,amount,intmod,vectorZ]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp [amount,hz,show 9*2+r-j-2≠0 by omega]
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

end MF01.Hermite19.Jets.Cubic.Last
