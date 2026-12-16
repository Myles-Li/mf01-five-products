import NLA.MF01.BalancedResidue

/-! Homogeneity of the primitive and of the complete output.
    The same extra factor rescales the sextic and both endpoints. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.Balanced

variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "ι" => V.subtype

lemma dil_deriv {p : K[X]} {n : ℕ} (d : K) (hp : p.natDegree≤n+1) :
    derivative (dil d (n+1) p)=dil d n (derivative p) := by
  ext i
  rw [coeff_derivative,dil_coeff d hp,dil_coeff d
    ((natDegree_derivative_le _).trans (by omega : p.natDegree-1≤n)),
    coeff_derivative,Nat.add_sub_add_right]
  ring

lemma dil_linear (d z : K) :
    dil d 1 (X+C z)=X+C (z*d) ∧ dil d 1 (X-C z)=X-C (z*d) := by
  have hc : (C z).natDegree≤1 := by rw [natDegree_C];decide
  rw [dil_add d natDegree_X_le hc,dil_sub d natDegree_X_le hc,dil_X,dil_C,pow_one]
  exact ⟨rfl,rfl⟩

lemma dil_block (d z : K) (n : ℕ) :
    dil d (n+n) (block z n n)=block (z*d) n n := by
  have ha : (X+C z).natDegree≤1 := (natDegree_X_add_C _).le
  have hb : (X-C z).natDegree≤1 := (natDegree_X_sub_C _).le
  have h1 := dil_pow d ha n
  have h2 := dil_pow d hb n
  rw [mul_one,(dil_linear d z).1] at h1
  rw [mul_one,(dil_linear d z).2] at h2
  rw [block,dil_mul d (by rw [natDegree_pow,natDegree_X_add_C,mul_one])
    (by rw [natDegree_pow,natDegree_X_sub_C,mul_one]),h1,h2,block]

lemma dil_monic {p : V[X]} {n : ℕ} (d : V) (hp : p.Monic) (hd : p.natDegree=n) :
    dil (ι d) n (p.map ι)=(p.scaleRoots d).map ι := by
  rw [dil,hp.natDegree_map,hd,Nat.sub_self,pow_zero,map_one,one_mul,
    map_scaleRoots p d ι (by rw [hp.leadingCoeff,map_one];exact one_ne_zero)]

variable [CharZero K] [CharP (ResidueField V) 13]

lemma dil_H (d z : V) : dil (ι d) 25 ((H z).map ι)=(H (z*d)).map ι := by
  have hd : ((H z).map ι).natDegree≤25 := natDegree_map_le.trans (H_bound z)
  apply primitive_unique
  · rw [dil_coeff _ hd,coeff_map,H_zero,map_zero,zero_mul]
  · rw [coeff_map,H_zero,map_zero]
  rw [dil_deriv (n:=24) _ hd,derivative_map,derivative_map,H_deriv,H_deriv,
    Polynomial.map_mul,Polynomial.map_mul,block_map,block_map,map_C,map_mul]
  rw [show (24:ℕ)=24+0 by rfl,dil_mul _ (by rw [block_deg]) (natDegree_C _).le,
    dil_block _ _ 12,dil_C,pow_zero,mul_one]

variable (c : LocalData V 13 13)

omit [CharZero K] [CharP (ResidueField V) 13] in
lemma monic_P : c.P.Monic := by
  rw [Monic,leadingCoeff,c.degP,c.prog.topP]

omit [CharZero K] [CharP (ResidueField V) 13] in
lemma monic_Q : c.Q.Monic := c.monicQ (by decide) (by decide)

omit [CharZero K] [CharP (ResidueField V) 13] in
lemma degree_Q : c.Q.natDegree=6 := c.degQ

lemma dil_output (d : V) :
    (c.P.scaleRoots d).map ι=block (ι (c.z*d)) 13 13*((c.Q.scaleRoots d).map ι)+
      C (g c*(ι d)^7)*(H (c.z*d)).map ι := by
  have hq : (c.Q.map ι).natDegree≤6 := natDegree_map_le.trans (degree_Q c).le
  have hn : ((H c.z).map ι).natDegree≤25 := natDegree_map_le.trans (H_bound _)
  have hd : (block (ι c.z) 13 13).natDegree≤26 := (block_deg _ _ _).le
  rw [← dil_monic d (monic_P c) c.degP,exact_P,
    dil_add (ι d) (natDegree_mul_le_of_le hd hq)
      ((natDegree_C_mul_le _ _).trans (hn.trans (by decide))),
    dil_mul _ hd hq,dil_block _ _ 13,dil_monic d (monic_Q c) (degree_Q c),
    dil_mul_C_left _ 7 _ hn,dil_H,map_mul ι]

lemma integral_output {d k : V} (hk : g c*(ι d)^7=ι k) :
    c.P.scaleRoots d=block (c.z*d) 13 13*(c.Q.scaleRoots d)+C k*H (c.z*d) := by
  apply Polynomial.map_injective ι Subtype.val_injective
  rw [dil_output,hk,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    block_map,map_C]

end MF01.LastGate.Balanced
