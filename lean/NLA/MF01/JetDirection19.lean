import NLA.MF01.JetSimple19

open Polynomial IsLocalRing
namespace MF01.JetDifference

variable {R : Type*} [CommRing R] [IsLocalRing R] [PreValuationRing R] [NoZeroDivisors R]
local notation "π" => residue R

def agrees (I : Ideal R) (f g : R[X]) : Prop := ∀ i, f.coeff i-g.coeff i ∈ I

lemma polynomial_compare {ι : Type*} [Fintype ι] (I : Ideal R) {x y : ι → R[X]} {n : ℕ}
    (hx : ∀ i, (x i).natDegree ≤ n) (hy : ∀ i, (y i).natDegree ≤ n)
    (he : ∀ i, (x i).map π=(y i).map π)
    (h : ∀ (d : R) (v : ι → (ResidueField R)[X]), d∉I → d≠0 → π d=0 →
      (∀ i, FirstP d (x i) (y i) (v i)) → ∀ i, v i=0) :
    ∀ i, agrees I (x i) (y i) := by
  let x' (i : ι × Fin (n+1)) := (x i.1).coeff i.2.val
  let y' (i : ι × Fin (n+1)) := (y i.1).coeff i.2.val
  have same (i : ι × Fin (n+1)) : π (x' i)=π (y' i) := by
    dsimp [x',y']
    rw [← coeff_map,← coeff_map,he]
  have high (i : ι) (j : ℕ) (hj : n<j) : (x i).coeff j-(y i).coeff j=0 := by
    rw [coeff_eq_zero_of_natDegree_lt ((hx i).trans_lt hj),
      coeff_eq_zero_of_natDegree_lt ((hy i).trans_lt hj),sub_self]
  by_contra hn
  have hfail : ∃ i, x' i-y' i ∉ I := by
    by_contra! hh
    apply hn
    intro i j
    by_cases hj : n<j
    · rw [high i j hj];exact I.zero_mem
    exact hh (i,⟨j,by omega⟩)
  obtain ⟨d,u,hI,hd,rd,⟨⟨i,k⟩,h1⟩,hu⟩ := direction I same hfail
  have hv (r : ι) (j : ℕ) : d ∣ (x r).coeff j-(y r).coeff j := by
    by_cases hj : n<j
    · rw [high r j hj];exact dvd_zero _
    obtain ⟨w,hw,_⟩ := hu (r,⟨j,by omega⟩)
    exact ⟨w,hw⟩
  choose v hdir using fun r => mapped_direction (hv r)
  obtain ⟨w,hw,hπ⟩ := hdir i k.val
  obtain ⟨w',hw',hπ'⟩ := hu (i,k)
  have hww : w=w' := mul_left_cancel₀ hd (hw.symm.trans hw')
  rw [h d v hI hd rd hdir i,coeff_zero,hww,hπ',h1] at hπ
  exact one_ne_zero hπ

theorem three (I : Ideal R) {m s b m' s' b' : R[X]}
    (hm : m.natDegree ≤ 4) (hs : s.natDegree ≤ 16) (hb : b.natDegree ≤ 8)
    (hm' : m'.natDegree ≤ 4) (hs' : s'.natDegree ≤ 16) (hb' : b'.natDegree ≤ 8)
    (em : m.map π=m'.map π) (es : s.map π=s'.map π) (eb : b.map π=b'.map π)
    (h : ∀ (d : R) (u v w : (ResidueField R)[X]), d∉I → d≠0 → π d=0 →
      FirstP d m m' u → FirstP d s s' v → FirstP d b b' w → u=0 ∧ v=0 ∧ w=0) :
    agrees I m m' ∧ agrees I s s' ∧ agrees I b b' := by
  let x : Fin 3 → R[X] := ![m,s,b]
  let y : Fin 3 → R[X] := ![m',s',b']
  have hx : ∀ i, (x i).natDegree ≤ 16 := by
    intro i
    fin_cases i
    · exact hm.trans (by decide)
    · exact hs
    · exact hb.trans (by decide)
  have hy : ∀ i, (y i).natDegree ≤ 16 := by
    intro i
    fin_cases i
    · exact hm'.trans (by decide)
    · exact hs'
    · exact hb'.trans (by decide)
  have he : ∀ i, (x i).map π=(y i).map π := by
    intro i
    fin_cases i
    · exact em
    · exact es
    · exact eb
  have hh : ∀ i, agrees I (x i) (y i) := by
    apply polynomial_compare I hx hy he
    intro d v hI hd rd hv i
    obtain ⟨e0,e1,e2⟩ := h d (v 0) (v 1) (v 2) hI hd rd (hv 0) (hv 1) (hv 2)
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  exact ⟨hh 0,hh 1,hh 2⟩

end MF01.JetDifference
