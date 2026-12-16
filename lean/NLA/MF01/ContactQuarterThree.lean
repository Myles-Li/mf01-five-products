import NLA.MF01.ContactQuarterLine
import NLA.MF01.ContactQuarterRead

/-! A single univariate certificate removes the parameter -3. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Quarter
open Single Single.Model CrossLift Digits13 Digits13.Form
variable {F : Type*} [Field F] {A B H N S L E : F[X]} {l e : Vec F[X]} {u t : F}

lemma scale_line (h : Columns B H N l e) (hb : B.natDegree=8)
    (ha : Three H N A) (ht : Tail S B A L E) (hr : OneSide B E (L^2)) :
    OneSide B ((weight B l e).mix e) (((weight B l e).mix l)^2) := by
  obtain ⟨x,y,z,hn,rfl⟩ := ha
  let v : Vec F := ⟨x,y,z⟩
  obtain ⟨hl,he⟩ := (h.combine v).unique hb ht
  have hp : v.dot (l.fmap (high B))=0 := by
    rw [read_high,hl,high,ht.skewL,sub_self]
  have hq : v.dot (e.fmap (Single.low B))=0 := by
    rw [read_low,he,Single.low,ht.skewE,sub_self]
  obtain ⟨t,hv⟩ := v.proportional _ _ hn hp hq
  rw [weight,hv,Vec.mix_mul,Vec.mix_mul,hl,he]
  exact hr.scale t

lemma rank_low (h : Columns B (HR F) N l e) (hb : B.natDegree=8)
    (ha : A.natDegree≤12) (hz : A≠0)
    (hd : HR F∣A+C u*J F) (ht : Tail S B A L E) : (weight B l e).z=0 := by
  obtain ⟨Q,hq⟩ := hd
  have hh : (HR F).natDegree=12 := by
    rw [HR,(monic_X.pow 6).natDegree_mul ((show (X-1:F[X]).Monic by
      simpa using monic_X_sub_C (1:F)).pow 6),natDegree_X_pow,deg_right]
  have h0 : Q.natDegree=0 := by
    by_cases h : Q=0
    · simp [h]
    have h1 := natDegree_add_le_of_degree_le ha ((natDegree_C_mul_le u _).trans degreeJ)
    rw [hq,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<(HR F).natDegree)) h,hh] at h1
    omega
  let v : Vec F := ⟨-u,Q.coeff 0,0⟩
  have he : A=v.mix ⟨J F,HR F,N⟩ := by
    simp only [v,Vec.mix,map_neg,map_zero,zero_mul,add_zero]
    rw [show C (Q.coeff 0)=Q from (eq_C_of_natDegree_eq_zero h0).symm]
    linear_combination hq
  have hn : v.x≠0 ∨ v.y≠0 ∨ v.z≠0 := by
    by_contra! he'
    apply hz
    rw [he,Vec.mix,he'.1,he'.2.1,he'.2.2]
    simp
  rw [he] at ht
  obtain ⟨hl,he⟩ := (h.combine v).unique hb ht
  have hp : v.dot (l.fmap (high B))=0 := by
    rw [read_high,hl,high,ht.skewL,sub_self]
  have hq : v.dot (e.fmap (Single.low B))=0 := by
    rw [read_low,he,Single.low,ht.skewE,sub_self]
  obtain ⟨t,hv⟩ := v.proportional _ _ hn hp hq
  rw [weight,hv]
  exact mul_zero _

variable [CharP F 13]
namespace Test
def slope := m.col m.sumE 5+3*m.col m.sumE 6
def mult : Form := table [[11,5,7,2,9,9,6,12,10,11,5,12,11,10,12,9,4,11,7,1,10,7,12,2,12,10,5,0,4,5,2,6,5,1,9,0,8,3,8,5]]

theorem at_neg_three : Check (m.v.z*(slope*dual5)) (6+mult*(X₁+3)) :=
  ⟨⟨120,76,1⟩,76,by decide +kernel⟩

lemma key (ht : t+3=0) : ev t 0 0 m.v.z≠0 ∧ ev t 0 0 slope*ev t 0 0 dual5≠0 := by
  have he := at_neg_three.eq t 0 0
  rw [ev_mul,ev_mul,ev_add,ev_mul,ev_add,ev_X₁,ev_num _ _ _ 3,ht,mul_zero,add_zero,
    ev_num _ _ _ 6] at he
  have h6 : (6:F)≠0 := by
    exact_mod_cast (show ((6:ℕ):F)≠0 from fun h =>
      (by decide : ¬13∣6) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  exact mul_ne_zero_iff.mp (he.trans_ne h6)

lemma fail (ht : t+3=0)
    (h : OneSide (poly t 0 m.b) (poly t 0 m.sumE) (poly t 0 m.q)) : False := by
  apply (key ht).2
  rw [mul_eq_zero]
  rcases h with h|h
  · left
    simp only [slope,ev_add,ev_mul,ev_num _ _ _ 3,Model.col_read]
    exact h
  right
  simp only [dual5,ev_sub,ev_mul,Model.last_read,Model.col_read]
  exact h

lemma no_three {D : F[X]} (ht : t≠0) (ht' : 1+t≠0) (h3 : t+3=0)
    (hs : S=T F*D) (hD : D=(X-1)*(X+C t)^2)
    (hb : B=oct t) (h8 : B.natDegree=8)
    (ha : Active S B D A u) (hT : Tail S B A L E)
    (hr : (X-1)^6∣A+C u ∨ OneSide B E (L^2)) : False := by
  have hn : ((X+C t)^2).eval 1≠0 := by simp [ht']
  have hx : ¬X∣D := by rw [hD,X_dvd_iff,coeff_zero_eq_eval_zero];simp [ht]
  have hN := Data.length_bound t 0 m.n correct.lengths.2.2
  have hh := ha.right_three hs hD hn hx hN (eval_rem t)
  rw [hb,← eval_oct] at h8 hT hr
  rcases hr with h|h
  · have hd : HR F∣A+C u*J F := by
      apply coprime01.pow.mul_dvd
      · exact dvd_add (ha.left_full hx) (dvd_mul_of_dvd_right hermite_parts.1 _)
      have hy := (pow_dvd_pow _ (by decide : 6≤7)).trans (hermite_parts (F:=F)).2
      convert dvd_add h (dvd_mul_of_dvd_right hy (C u)) using 1
      ring
    have hk := (key h3).1
    rw [Pair.weight_z] at hk
    exact hk (rank_low (correct.columns t 0 (eval_h t)) h8 ha.degree
      (by simpa using ha.variable_gap 0) hd hT)
  have he := scale_line (correct.columns t 0 (eval_h t)) h8 hh hT h
  rw [mixed t 0 m m.l m.sumL correct.comL,mixed t 0 m m.e m.sumE correct.comE] at he
  obtain ⟨_,_,hq⟩ := correct.square
  rw [stk_pow t 0 hq] at he
  exact fail h3 he

end Test
end MF01.LastGate.ContactLift.Quarter
