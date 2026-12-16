import NLA.MF01.LiftShapesStatic

/-! Three families in the original variable. Monicity and exact degrees
    are part of the output, including when the reverse has lower degree. -/
open Polynomial
namespace MF01.LastGate.LiftShapes
variable {F : Type*} [Field F] {n : ℕ} {M S B L E N : F[X]} {z t : F}

def Cubic (M : F[X]) : Prop :=
  ∃ D : F[X], D.Monic ∧ D.natDegree=3 ∧ M=D^2

def Quadratic (M : F[X]) : Prop :=
  ∃ (t : F) (D : F[X]), D.Monic ∧ D.natDegree=2 ∧ M=(X^2+C t)*D^2

def Even (M : F[X]) : Prop :=
  ∃ b d f : F, M=X^6+C b*X^4+C d*X^2+C f ∧ b^3+2*b*d+7*f=0

def Families (M : F[X]) := Cubic M ∨ Quadratic M ∨ Even M

lemma orient (hd : N.natDegree≤n) (h0 : N.coeff 0*N.coeff 0=1) :
    ∃ D : F[X], D.Monic ∧ D.natDegree=n ∧ (reflect n N)^2=D^2 := by
  have hr : (reflect n N).natDegree≤n := natDegree_reflect_le.trans (max_le le_rfl hd)
  have he : (reflect n N).coeff n=N.coeff 0 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self]
  rw [← sq] at h0
  rcases sq_eq_one_iff.mp h0 with h|h
  · have ht := he.trans h
    exact ⟨_,monic_of_natDegree_le_of_coeff_eq_one n hr ht,
      natDegree_eq_of_le_of_coeff_ne_zero hr (by rw [ht];exact one_ne_zero),rfl⟩
  have hd' : (-reflect n N).natDegree≤n := by rw [natDegree_neg];exact hr
  have ht : (-reflect n N).coeff n=1 := by rw [coeff_neg,he,h,neg_neg]
  exact ⟨_,monic_of_natDegree_le_of_coeff_eq_one n hd' ht,
    natDegree_eq_of_le_of_coeff_ne_zero hd' (by rw [ht];exact one_ne_zero),(neg_sq _).symm⟩

lemma cubic_of_rev (hm : M.Monic) (hd : M.natDegree=6) (he : reflect 6 M=N^2) :
    Cubic M := by
  have h0 : (reflect 6 M).coeff 0=1 := by
    rw [coeff_reflect,revAt_le (by decide : 0≤6),Nat.sub_zero,← hd,hm.coeff_natDegree]
  rw [he,sq,const_product] at h0
  have hn : (reflect 6 M).natDegree≤6 := natDegree_reflect_le.trans (max_le le_rfl hd.le)
  rw [he,natDegree_pow] at hn
  have h3 : N.natDegree≤3 := by omega
  obtain ⟨D,hmD,hdD,hD⟩ := orient h3 h0
  refine ⟨D,hmD,hdD,?_⟩
  rw [← hD,sq,← reflect_mul _ _ h3 h3,← sq,← he,reflect_reflect]

lemma quad_of_rev (hm : M.Monic) (hd : M.natDegree=6) (ht : t≠0)
    (he : reflect 6 M=short 0 t*N^2) : Quadratic M := by
  have h0 : (reflect 6 M).coeff 0=1 := by
    rw [coeff_reflect,revAt_le (by decide : 0≤6),Nat.sub_zero,← hd,hm.coeff_natDegree]
  have hq : (short 0 t).coeff 0=1 := by simp [short,coeff_zero_eq_eval_zero]
  rw [he,const_product,hq,one_mul,sq,const_product] at h0
  have hn0 : N≠0 := by intro e;rw [e,coeff_zero,zero_mul] at h0;exact zero_ne_one h0
  have hn : (reflect 6 M).natDegree≤6 := natDegree_reflect_le.trans (max_le le_rfl hd.le)
  have hdl : 2≤(short 0 t).natDegree := le_natDegree_of_ne_zero (by
    rw [short,map_zero,zero_mul,sub_zero,coeff_add,coeff_one,if_neg (by decide),
      coeff_C_mul_X_pow,if_pos rfl,zero_add]
    exact ht)
  have hdu : (short 0 t).natDegree≤2 := by
    rw [short,map_zero,zero_mul,sub_zero]
    exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans
      (natDegree_X_pow 2).le)
  rw [he,natDegree_mul (short_ne _ _) (pow_ne_zero 2 hn0),natDegree_pow] at hn
  have h2 : N.natDegree≤2 := by omega
  obtain ⟨D,hmD,hdD,hD⟩ := orient h2 h0
  have hr : reflect 2 (short 0 t)=X^2+C t := by
    rw [short,map_zero,zero_mul,sub_zero,reflect_add,reflect_one,reflect_C_mul_X_pow,
      revAt_le (by decide : 2≤2),Nat.sub_self,pow_zero,mul_one]
  refine ⟨t,D,hmD,hdD,?_⟩
  rw [← hD,← hr,sq,← reflect_mul _ _ h2 h2,
    ← reflect_mul _ _ hdu (natDegree_mul_le_of_le h2 h2),← sq,← he,reflect_reflect]

variable [CharP F 13]

lemma static (hpow : ∀ a : F, ∃ t : F, t^13=a) (hm : M.Monic) (hd : M.natDegree=6)
    (r : FullRows (Balanced.frob z 0 M) S B L E) (hg : (gap z 0 M S).coeff 0=0) :
    Cubic M ∨ Quadratic M := by
  obtain ⟨k,hk⟩ := reverse_square hm hd r hg
  obtain ⟨t,ht⟩ := hpow k
  have he : (reflect 16 S)^2=(1-C ((0:F)^13)*X^13+C (t^13)*X^26)*reflect 6 M := by
    rw [ht,zero_pow (by decide),map_zero,zero_mul,sub_zero,hk]
  rcases static_squares he with ⟨-,N,hN⟩|⟨hne,N,hN⟩
  · exact .inl (cubic_of_rev hm hd hN)
  have hn : t≠0 := by
    intro eq
    apply hne
    rw [eq,mul_zero,zero_pow (by decide)]
  exact .inr (quad_of_rev hm hd hn hN)

end MF01.LastGate.LiftShapes
