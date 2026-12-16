import NLA.MF01.CrossLiftSystem

/-! The weight of β is 1, since the two correction columns have weights
    33 and 32 respectively.  The positive quotient must have weight 25. -/
open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] {z w α β : F} {D B S L E T J : F[X]}

lemma pascal_degree (z : F) : (pascal z).natDegree≤26 := by
  unfold pascal
  compute_degree
  decide

lemma pascal_dil (z w : F) : dil w 26 (pascal z)=pascal (z*w) := by
  ext i
  rw [dil_coeff w (pascal_degree _)]
  simp only [pascal,coeff_add,coeff_sub,coeff_C_mul_X_pow]
  by_cases hi : i≤12
  · interval_cases i <;> norm_num <;> ring
  simp only [if_neg (show ¬ i=2 by omega),if_neg (show ¬ i=4 by omega),
    if_neg (show ¬ i=6 by omega),if_neg (show ¬ i=8 by omega),
    if_neg (show ¬ i=10 by omega),if_neg (show ¬ i=12 by omega)]
  ring

lemma columns_dil (w z α β : F) (hD : D.natDegree≤3) :
    dil w 33 (columns z D α β)=columns (z*w) (dil w 3 D) α (β*w) := by
  have h1 : (D^11).natDegree≤33 := by rw [natDegree_pow];omega
  have h2 : (D^2).natDegree≤6 := by rw [natDegree_pow];omega
  have h3 := natDegree_mul_le_of_le (pascal_degree z) h2
  unfold columns
  rw [dil_sub w ((natDegree_C_mul_le _ _).trans h1)
    ((natDegree_C_mul_le _ _).trans (h3.trans (by decide))),
    dil_mul_C_left w 0 α h1,dil_mul_C_left w 1 β h3,
    dil_mul w (pascal_degree z) h2,pascal_dil,dil_pow w hD 11,dil_pow w hD 2,
    pow_zero,mul_one,pow_one]

lemma Tests.dil {P : F[X]} (h : Tests B P T J) (hb : B.natDegree≤8) (hp : P.natDegree≤33)
    (w : F) : Tests (MF01.dil w 8 B) (MF01.dil w 33 P)
       (MF01.dil w 25 T) (MF01.dil w 33 J) := by
  have ht : T.natDegree≤25 := h.degT.trans (by decide)
  have hj : J.natDegree≤33 := h.degJ.trans (by decide)
  refine ⟨?_,(dil_deg _ _ _).trans h.degT,?_,?_,(dil_deg _ _ _).trans h.degJ,?_⟩
  · rw [← dil_mul w hb ht,← dil_add w (natDegree_mul_le_of_le hb ht) hj,X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub,dil_coeff w hp,dil_coeff w (natDegree_add_le_of_degree_le
      (natDegree_mul_le_of_le hb ht) hj),coeff_dvd_sub h.low hi,sub_self]
  · rw [dil_coeff w ht,h.zero,zero_mul]
  · rw [dil_coeff w ht,dil_coeff w hb,dil_coeff w ht,← mul_assoc,h.skewT]
    norm_num
    ring
  rw [dil_coeff w hj,dil_coeff w hb,dil_coeff w hj,h.skewJ]
  norm_num
  ring

set_option maxRecDepth 4000 in
lemma Face.dil (h : Face z D S B L E) (hw : w≠0) :
    Face (z*w) (MF01.dil w 3 D) (MF01.dil w 16 S) (MF01.dil w 8 B)
      (MF01.dil w 24 L) (MF01.dil w 32 E) := by
  have hd := (dil_deg w 3 D).trans h.degree.le
  have hc : (MF01.dil w 3 D).coeff 3=1 := by
    have he := h.monic.coeff_natDegree
    rw [h.degree] at he
    rw [dil_coeff w h.degree.le,he]
    simp
  refine ⟨mul_ne_zero h.unit hw,monic_of_natDegree_le_of_coeff_eq_one 3 hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (hc.trans_ne one_ne_zero),?_⟩
  have hh := h.rows.dilate hw
  have h1 : ((X:F[X])^26).natDegree≤26 := (natDegree_X_pow _).le
  have h2 : (C (z^26)).natDegree≤26 := by rw [natDegree_C];decide
  have h3 : (D^2).natDegree≤6 := by rw [natDegree_pow,h.degree]
  rw [dil_mul w ((natDegree_sub_le _ _).trans (max_le h1 h2)) h3,
    dil_sub w h1 h2,dil_C,dil_pow w (natDegree_X_le (R:=F)) 26,dil_X,
    dil_pow w h.degree.le 2,← mul_pow z w 26] at hh
  exact hh

end MF01.LastGate.CrossLift
