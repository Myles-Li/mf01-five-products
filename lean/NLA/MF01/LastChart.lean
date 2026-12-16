import NLA.MF01.LastProjection
import NLA.MF01.Bridge

/-! One valuation chart for all pairs of contact orders. We normalize
the polynomial itself and the two values, then the last-gate root.
No integrality of the other real circuit parameters is assumed. -/
open Polynomial IsLocalRing
namespace MF01.LastGate

variable {K : Type*} [Field K]

private def wt (i : Fin 34) := if i.val<32 then 32-i.val else if i.val=32 then 32 else 1

private def coord (P : K[X]) (t : K) (i : Fin 34) :=
  if i.val<32 then P.coeff i.val else if i.val=32 then t else 1

def normalized (V : ValuationSubring K) (A : V[X]) (z r : V) : Prop :=
  residue V z = 1 ∨ residue V r = 1 ∨ ∃ i, i < 32 ∧ residue V (A.coeff i) = 1

lemma normalize [IsAlgClosed K] [CharZero K] {P : K[X]} (h : P.natDegree≤32)
    (ht : P.coeff 32=1) {t : K} (hn : t≠0) {p : ℕ} (hp : Nat.Prime p) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) p ∧ ∃ (A : V[X]) (z r : V),
    z≠0 ∧ r≠0 ∧ A.map V.subtype=dil (z:K) 32 P ∧ (r:K)=t*(z:K)^32 ∧ normalized V A z r := by
  obtain ⟨V,hV,c,hc,y,hy,i,hi⟩ :=
    valuation_chart hp wt (by intro j;unfold wt;split_ifs <;> omega)
      (coord P t) ⟨33,show (1:K)≠0 from one_ne_zero⟩
  let z := y 33
  let r := y 32
  have hz : (z:K)*c=1 := by
    simpa only [show wt 33=1 from rfl,show coord P t 33=1 from rfl,pow_one] using hy 33
  have hz' : (z:K)=c⁻¹ := eq_inv_of_mul_eq_one_left hz
  have hz0 : (z:K)≠0 := left_ne_zero_of_mul_eq_one hz
  have hr : (r:K)=t*(z:K)^32 := by
    rw [hz',inv_pow,← div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero 32 hc)).mpr (hy 32)
  have coeff (j : ℕ) (hj : j<32) :
      (dil (z:K) 32 P).coeff j = (y ⟨j,by omega⟩:K) := by
    have he := hy ⟨j,by omega⟩
    simp only [coord,wt,if_pos hj] at he
    rw [dil_coeff _ h,hz',inv_pow,← div_eq_mul_inv]
    exact ((eq_div_iff (pow_ne_zero _ hc)).mpr he).symm
  have hi' : CoeffIn V.toSubring (dil (z:K) 32 P) := by
    intro j
    rcases lt_trichotomy j 32 with hj|rfl|hj
    · rw [coeff j hj]
      exact (y ⟨j,by omega⟩).property
    · rw [dil_coeff _ h,ht,Nat.sub_self,pow_zero,one_mul]
      exact V.one_mem
    · rw [coeff_eq_zero_of_natDegree_lt ((dil_deg _ _ _).trans_lt (h.trans_lt hj))]
      exact V.zero_mem
  obtain ⟨A,hA⟩ := hi'.lift
  have hr0 : (r:K)≠0 := hr.symm ▸ mul_ne_zero hn (pow_ne_zero _ hz0)
  refine ⟨V,hV,A,z,r,fun he => hz0 (by rw [he];rfl),
    fun he => hr0 (by rw [he];rfl),hA,hr,?_⟩
  by_cases hj : i.val<32
  · refine .inr (.inr ⟨i.val,hj,?_⟩)
    have hh : A.coeff i.val = y i := by
      apply Subtype.ext
      change V.toSubring.subtype (A.coeff i.val) = _
      rw [← coeff_map,hA,coeff _ hj]
    rw [hh]
    exact hi
  · have he : i=32 ∨ i=33 := by omega
    rcases he with rfl|rfl
    · exact .inr (.inl hi)
    · exact .inl hi

end MF01.LastGate
