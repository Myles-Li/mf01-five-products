import NLA.MF01.CrossLiftOdd

/-! Read only entries 7 through 12. These formulas apply over the
    nonreduced quotient as well as over fields. -/
open Polynomial
namespace MF01.LastGate.CrossLift.Band
variable {F : Type*} [CommRing F] {P B T J D : F[X]}

noncomputable def terms (T : F[X]) : Packet F :=
  ⟨T.coeff 4,T.coeff 3,T.coeff 2,T.coeff 1,0,0⟩

lemma agree {Z : F[X]} (h : ∀ i, 7≤ i → i≤12 → Z.coeff i=P.coeff i) :
    read B.coeff Z.coeff=read B.coeff P.coeff := by
  simp only [read,h 7 (by decide) (by decide),h 8 (by decide) (by decide),
    h 9 (by decide) (by decide),h 10 (by decide) (by decide),h 11 (by decide) (by decide),
    h 12 (by decide) (by decide)]

lemma conv (P Q : F[X]) (k : ℕ) :
    (P*Q).coeff k=∑ i ∈ Finset.range (k+1),P.coeff i*Q.coeff (k-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i*Q.coeff j)]

lemma quad_terms (b : F[X]) (h0 : T.coeff 0=0) (ht : T.natDegree≤4)
    (hm : D.natDegree≤6)
    (hh : ∀ i : Row, project b (T^2) i=project b D i*project b (T^2) .sixth) :
    quad b.coeff D.coeff (terms T)=(0,0) := by
  have h5 := hh .fifth
  have h3 := hh .skew
  have hn (i : ℕ) (hi : 4 < i) := coeff_eq_zero_of_natDegree_lt (ht.trans_lt hi)
  have hlow : rem8 b D=D := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hm.trans_lt (by decide : 6<8)),map_zero,zero_mul,sub_zero]
  simp only [project,hlow] at h3 h5
  simp only [rem8,coeff_sub,coeff_C_mul] at h3 h5
  simp only [sq T,conv] at h3 h5
  norm_num [Finset.sum_range_succ,h0,hn 5 (by decide),hn 6 (by decide),
    hn 7 (by decide),hn 8 (by decide)] at h3 h5
  simp only [quad,terms,Prod.mk.injEq]
  exact ⟨by linear_combination h5,by linear_combination h3⟩

variable (h : Tests B P T J)
include h

lemma window (i : ℕ) (hi : 7 ≤ i) (hi' : i ≤ 12) :
    P.coeff i=T.coeff 1*B.coeff (i-1)+T.coeff 2*B.coeff (i-2)+
       T.coeff 3*B.coeff (i-3)+T.coeff 4*B.coeff (i-4)+J.coeff i := by
  have he := X_pow_dvd_iff.mp h.low i (by omega)
  rw [coeff_sub,sub_eq_zero] at he
  rw [he,coeff_add,mul_comm B,conv]
  have hs := Finset.sum_subset (s₁:=Finset.range 5) (s₂:=Finset.range (i+1))
    (f:=fun j => T.coeff j*B.coeff (i-j)) (Finset.range_mono (by omega : 5 ≤ i+1))
    (by
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [coeff_eq_zero_of_natDegree_lt (h.degT.trans_lt (by omega : 4 < j)),zero_mul])
  rw [← hs]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h.zero,zero_mul,zero_add]

lemma packet (hb : B.natDegree≤8) (ht : B.coeff 8=1) : read B.coeff P.coeff=terms T := by
  have hB (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (hb.trans_lt hi)
  have hJ (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt hi)
  ext <;> simp only [read,terms,window h 7 (by decide) (by decide),
    window h 8 (by decide) (by decide),window h 9 (by decide) (by decide),
    window h 10 (by decide) (by decide),window h 11 (by decide) (by decide),
    window h 12 (by decide) (by decide),h.skewJ] <;>
    norm_num [hB 9 (by decide),hB 10 (by decide),hB 11 (by decide),ht,hJ 9 (by decide),
      hJ 10 (by decide),hJ 11 (by decide),hJ 12 (by decide)] <;>
    first | ring1 | linear_combination h.skewT

end MF01.LastGate.CrossLift.Band
