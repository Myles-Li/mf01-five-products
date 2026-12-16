import NLA.MF01.EndsRootPart

/-! Rescale monic polynomials at one center without division in the
valuation ring. Simultaneous weights need no discreteness. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Zoom

variable {R : Type*} [CommRing R]
variable {P Q : R[X]} {n : ℕ} {t : R}

noncomputable def pack (n : ℕ) (f : ℕ → R) := ∑ i ∈ Finset.range n, C (f i)*X^i

lemma coeff_pack (n : ℕ) (f : ℕ → R) (i : ℕ) :
    (pack n f).coeff i=if i<n then f i else 0 := by
  rw [pack,finsetSum_coeff]
  by_cases hi : i<n
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi),coeff_C_mul_X_pow,if_pos rfl,if_pos hi]
    exact fun j _ hj => by rw [coeff_C_mul_X_pow,if_neg (Ne.symm hj)]
  rw [if_neg hi]
  apply Finset.sum_eq_zero
  intro j hj
  rw [coeff_C_mul_X_pow,if_neg (by intro h;exact hi (h.symm ▸ Finset.mem_range.mp hj))]

structure Fits (t : R) (n : ℕ) (P Q : R[X]) : Prop where
  degree : Q.natDegree≤n
  top : Q.coeff n=1
  coeff : ∀ i, P.coeff i=Q.coeff i*t^(n-i)

lemma fit {f : Fin n → R} (hm : P.Monic) (hd : P.natDegree=n)
    (hf : ∀ i : Fin n, P.coeff i=f i*t^(n-i.val)) :
    ∃ Q, Fits t n P Q := by
  let u (i : ℕ) : R := if hi : i<n then f ⟨i,hi⟩ else 0
  refine ⟨X^n+pack n u,?_,?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_add,coeff_X_pow,coeff_pack,if_neg (by omega),if_neg (by omega),zero_add]
  · rw [coeff_add,coeff_X_pow,coeff_pack,if_neg (lt_irrefl _),if_pos rfl,add_zero]
  intro i
  rw [coeff_add,coeff_X_pow,coeff_pack]
  by_cases hi : i<n
  · rw [if_neg hi.ne,if_pos hi,zero_add,show u i=f ⟨i,hi⟩ from dif_pos hi]
    exact hf ⟨i,hi⟩
  rw [if_neg hi,add_zero]
  by_cases he : i=n
  · rw [he,if_pos rfl,Nat.sub_self,pow_zero,mul_one,← hd];exact hm.coeff_natDegree
  rw [if_neg he,zero_mul,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]

lemma pure (hm : P.Monic) (hd : P.natDegree=n)
    (hf : ∀ i : Fin n, P.coeff i=0) : P=X^n := by
  ext i
  rw [coeff_X_pow]
  by_cases hi : i=n
  · rw [if_pos hi,hi,← hd];exact hm.coeff_natDegree
  rw [if_neg hi]
  by_cases he : i<n
  · exact hf ⟨i,he⟩
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma Fits.sq_coeff (h : Fits t n P Q) (i : ℕ) :
    (P^2).coeff i=(Q^2).coeff i*t^(n+n-i) := by
  rw [sq,sq,coeff_mul,coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have he : a+b=i := Finset.mem_antidiagonal.mp hab
  rw [h.coeff a,h.coeff b]
  by_cases ha : n<a
  · rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt ha),zero_mul,zero_mul,zero_mul,zero_mul]
  by_cases hb : n<b
  · rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hb),zero_mul,mul_zero,mul_zero,zero_mul]
  rw [show n+n-i=n-a+(n-b) by omega,pow_add]
  ring

variable {K : Type*} [Field K] [IsAlgClosed K] (V : ValuationSubring K)
local notation "π" => residue V

lemma normalize {ι : Type*} [Fintype ι] (w : ι → ℕ) (hw : ∀ i, 0<w i)
    (x : ι → V) (hx : ∃ i, x i≠0) (hz : ∀ i, π (x i)=0) :
    ∃ t : V, t≠0 ∧ π t=0 ∧ ∃ y : ι → V, (∀ i, x i=y i*t^(w i)) ∧ ∃ i, y i=1 := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨t,ht,hy,j,hj⟩ := normalize_weighted V w hw (fun k => (x k:K))
    ⟨i,by simpa using hi⟩
  have he : t^(w j)=(x j:K) := ((div_eq_one_iff_eq (pow_ne_zero _ ht)).mp hj).symm
  have hmem : t∈V := by
    by_contra h
    have hh := one_lt_pow₀ (lt_of_not_ge (mt (V.valuation_le_one_iff t).mp h)) (hw j).ne'
    rw [← map_pow,he] at hh
    exact hh.not_ge ((V.valuation_le_one_iff _).mpr (x j).property)
  let t' : V := ⟨t,hmem⟩
  let y : ι → V := fun k => ⟨_,hy k⟩
  have hj' : y j=1 := Subtype.ext hj
  have hs (k : ι) : x k=y k*t'^(w k) :=
    Subtype.ext (div_mul_cancel₀ _ (pow_ne_zero _ ht)).symm
  have hz' := hz j
  rw [hs j,hj',one_mul,map_pow] at hz'
  exact ⟨t',fun h => ht (congrArg Subtype.val h),
    by by_contra h;exact pow_ne_zero _ h hz',y,hs,j,hj'⟩

end MF01.LastGate.ContactLift.Ends.Zoom
