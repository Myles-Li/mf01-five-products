import NLA.MF01.CrossLiftMix

open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F]

abbrev Five (F : Type*) := Fin 5 → F
noncomputable def rows5 (n : F) (x : Four F) : Five F :=
  ![n,x.fst,x.snd,x.left,x.right]
noncomputable def Move.inputs (v : Move F) : Five F :=
  ![v.H.coeff 0,v.H.coeff 1,v.y,v.f,v.g]

lemma Move.inputs_mix (v w : Move F) (a : F) :
    (v.mix w a).inputs=v.inputs+a • w.inputs := by
  funext i
  fin_cases i <;> simp [inputs,mix,coeff_add,coeff_C_mul]

lemma rows5_mix (n k : F) (x y : Four F) (a : F) :
    rows5 (n+a*k) (x.mix y a)=rows5 n x+a • rows5 k y := by
  funext i
  fin_cases i <;> simp [rows5,Four.mix]

structure Good (p : Base F) : Prop where
  hc : p.H.coeff 0≠0
  degB : p.B.natDegree=8

lemma Move.output_zero (p : Base F) (v : Move F)
    (hy : v.y=0) (hf : v.f=0) (hg : v.g=0)
    (ha : v.A=0) (hm : v.M=0) (hb : v.B=0) : v.output p=⟨0,0,0,0⟩ := by
  have he := Move.mixOut p v v 1
  have hs : (v.mix v 1).output p=v.output p := by
    simp only [output,Base.variation,mix,hy,hf,hg,ha,hm,hb,zero_add,mul_zero]
  rw [hs] at he
  cases h : v.output p with
  | mk r s t u =>
    rw [h] at he
    simp [Four.mix] at he ⊢
    exact he

variable [CharP F 13] {p : Base F} {v : Move F} {n : F} {x : Four F}

lemma Slope.zero_input (h : Slope p v n x) (hp : Good p) (hv : v.inputs=0) :
    v.H=0 ∧ v.y=0 ∧ v.f=0 ∧ v.g=0 ∧ v.A=0 ∧ v.M=0 ∧ v.B=0 ∧ rows5 n x=0 := by
  have hh : v.H=0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i≤1
    · interval_cases i
      · exact congrFun hv 0
      exact congrFun hv 1
    exact coeff_eq_zero_of_natDegree_lt (h.degH.trans_lt (by omega))
  have hy : v.y=0 := congrFun hv 2
  have hf : v.f=0 := congrFun hv 3
  have hg : v.g=0 := congrFun hv 4
  have hm : v.M=0 := by
    ext i
    rw [h.high,hg,hh,mul_zero,coeff_zero]
    ring_nf
  have ha : v.A=0 := by
    apply inverse_unique hp.hc h.degA (by simp)
    intro i hi
    have he := h.mid i hi
    rw [hg,zero_mul,hh,zero_mul,zero_add] at he
    rw [mul_zero,coeff_zero]
    exact (mul_eq_zero.mp he).resolve_left two_unit13
  have hb : v.B=0 := by
    have hw : (p.B*v.B).natDegree≤7 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      have he := h.root i hi
      simp only [hg,hh,map_zero,mul_zero,zero_mul,add_zero,coeff_zero] at he
      exact (mul_eq_zero.mp he).resolve_left two_unit13
    by_contra hn
    rw [natDegree_mul (ne_zero_of_natDegree_gt (by rw [hp.degB];decide : 0<p.B.natDegree))
      hn,hp.degB] at hw
    omega
  refine ⟨hh,hy,hf,hg,ha,hm,hb,?_⟩
  have hn := h.ninth
  rw [hb,hg,mul_zero,coeff_zero,mul_zero,zero_mul,sub_zero] at hn
  rw [← h.out,Move.output_zero p v hy hf hg ha hm hb,← hn]
  funext i
  fin_cases i <;> rfl

end MF01.LastGate.CrossLift
