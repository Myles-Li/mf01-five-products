import NLA.MF01.ContactCubicRead

/-! Rigidity of the octic and the positive-degree quotient attaches
the exact two-variable identity to the original integral program. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
open CrossLift Digits13.Form
variable {F K : Type*} [Field F] [CharP F 13] [Field K] {V : ValuationSubring K}
variable {P S B L E D : F[X]} {a b : F}

lemma read_cubic (h : Six P S B L E) (hp : P.coeff 31= -8) (hs : S=T F*D) :
    D=cubic (D.coeff 1) (D.coeff 0) := by
  have hd := natDegree_eq_of_le_of_coeff_ne_zero h.degS (h.topS.trans_ne one_ne_zero)
  have hd' : S.Monic := monic_of_natDegree_le_of_coeff_eq_one 16 h.degS h.topS
  rw [hs] at hd hd'
  have dm := monicT.of_mul_monic_left hd'
  rw [monicT.natDegree_mul dm,degreeT] at hd
  have h3 : D.natDegree=3 := by omega
  have he := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12<31))
  have ht : (T F).coeff 12= -7 := by
    have hv := headJ (F:=F) |>.1
    rw [J,coeff_sub,coeff_X_pow,if_neg (by decide),zero_sub] at hv
    linear_combination -hv
  have hx : (T F).coeff 13=1 := by simpa only [degreeT] using (monicT (R:=F)).coeff_natDegree
  have hy : D.coeff 3=1 := by simpa only [h3] using dm.coeff_natDegree
  rw [coeff_sub,sq,(leading_pair h.degS h.degS).2,h.topS,hp,hs,
    (leading_pair (m:=12) (n:=2) degreeT.le h3.le).2,hx,hy,ht] at he
  have ha : D.coeff 2=3 := by
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination he
  have hm := cubic_eq dm h3
  rw [ha,map_ofNat] at hm
  exact hm

lemma read_B (h : Six P S B L E) (hs : S=T F*cubic a b) : B=poly a b Data.oct := by
  let N := poly a b Data.oct
  have ht : N.coeff 8=1 := by
    rw [show N=_ from rfl,poly_coeff]
    change ev a b 0 (table [[1]])=1
    simp [table,row,ev]
  have hm : (B+N).natDegree=8 := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_add_le_of_degree_le h.degB (Data.length_bound a b Data.oct (by decide)))
    (by rw [coeff_add,h.topB,ht,one_add_one_eq_two];exact two_unit13)
  have he : N^2=S+poly a b Data.errorJ := by rw [hs];exact Data.octic a b
  have hh : (B^2-N^2).natDegree≤7 := by
    rw [he,← sub_sub]
    exact (natDegree_sub_le _ _).trans (max_le (h.degJ.trans (by decide))
      (Data.length_bound a b Data.errorJ (by decide)))
  change B=N
  by_contra hn
  rw [sq_sub_sq,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<(B+N).natDegree))
    (sub_ne_zero.mpr hn),hm] at hh
  omega

lemma impossible {L' E' : F[X]} (h : Six P S B L E) (hs : S=T F*cubic a b)
    (hr : Tail S B (J F) L' E') : False := by
  have hb := natDegree_eq_of_le_of_coeff_ne_zero h.degB (h.topB.trans_ne one_ne_zero)
  have he := Data.divideJ a b
  have hB := read_B h hs
  rw [← hB] at he
  have hl : L'=poly a b Data.quot := by
    apply sub_eq_zero.mp
    apply positive_unique hb
    · rw [coeff_sub,hr.zeroL,poly_coeff]
      change 0-ev a b 0 (table [])=0
      simp [table]
    rw [mul_sub,show B*L'-B*poly a b Data.quot=poly a b Data.err-E' by
      linear_combination he-hr.equation]
    exact (natDegree_sub_le _ _).trans (max_le (Data.length_bound a b Data.err
      (by decide)) hr.degE)
  have hh : E'=poly a b Data.err := by
    rw [← hl] at he
    exact add_left_cancel (hr.equation.symm.trans he)
  rw [hB,hl,hh] at hr
  have hj := h.degJ
  rw [hB] at hj
  exact Data.exclude a b (by rw [hs,Data.octic,add_sub_cancel_left]) hj hr

theorem no_coprime [CharP (ResidueField V) 13] (c : IntegralUnit V 12 14)
    {D : (ResidueField V)[X]} (hs : c.S.map (residue V)=T (ResidueField V)*D) :
    ¬ IsCoprime (T (ResidueField V)) D := by
  intro hc
  have h := c.prog.toSix.map (residue V)
  have he := read_cubic h (trace c hs hc) hs
  obtain ⟨_,_,hr⟩ := coprime_tail c hs hc
  rw [he] at hs
  exact impossible h hs hr

end MF01.LastGate.ContactLift
