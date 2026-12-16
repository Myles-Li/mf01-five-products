import NLA.MF01.PureConv19

/-! Necessary equations of a two-level initial form. -/

open Polynomial
namespace MF01.Hermite19.Pure
variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]

def extra (H : F[X]) (D : F) (n : ℕ) :=
  if 6 ≤ n ∧ n ≤ 10 then D * H.coeff (n-6) else 0
noncomputable def row (H : F[X]) (D : F) (n : ℕ) := cross H n + extra H D n

structure Front (s : Scale R F) (P : R[X]) (H : F[X]) (D : F) : Prop where
  unit : H.coeff 0 = 1
  degree : H.natDegree < 19
  low : ∀ n, n < 13 → s.L n (P.coeff (32-n)) (H.coeff n)
  high : ∀ n, n ≤ 12 → s.L (13+n) (P.coeff (19-n))
    ((if n=0 then 1 else 0) - extra H D n)

structure Equations (H : F[X]) (D : F) : Prop where
  fourth : (H^5).coeff 9 = 0
  left : row H D 4 = 0
  next : row H D 5 = 0
  third : row H D 6 = 0
  tail : tailRows (fun i => (H^5).coeff (8-i)) (fun i => row H D (19-i))

variable {P S B L E : R[X]} {H : F[X]} {D : F} {s : Scale R F} [CharP F 19]

omit [CharP F 19] [IsDomain R] in
lemma reflect_sq {f : R[X]} {n i : ℕ} (hf : f.natDegree ≤ n) (hi : i≤n+n) :
    ((reflect n f)^2).coeff i=(f^2).coeff (n+n-i) := by
  rw [sq,← reflect_mul f f hf hf,coeff_reflect,revAt_le hi,sq]

lemma Front.square (e : Front s P H D) (h : Six P S B L E) :
    ∀ i, i ≤ 25 → s.L i ((reflect 16 S).coeff i) (half H i) := by
  have hr : ∀ i, i≤16 → s.L i ((reflect 16 S).coeff i) (half H i) := by
    apply Scale.root (by decide : 16 ≤ 25)
    · rw [coeff_reflect,revAt_le (by decide),h.topS]
    · simp only [half,if_pos (by decide : 0 < 13),coeff_zero_eq_eval_zero,eval_pow,
        ← coeff_zero_eq_eval_zero H,e.unit,one_pow]
    intro i hi
    have he := coeff_eq_zero_of_natDegree_lt
      (h.degG.trans_lt (show 12 < 32-i by omega))
    rw [coeff_sub,sub_eq_zero] at he
    rw [reflect_sq h.degS (by omega),show 16+16=(32:ℕ) from rfl,he]
    by_cases hl : i<13
    · rw [half_low e.unit e.degree hl]
      exact e.low _ hl
    obtain ⟨j,rfl⟩ : ∃ j, i=13+j := ⟨i-13,by omega⟩
    rw [high_conv H j (by omega),inverse_conv e.unit j (by omega),show 32-(13+j)=19-j by omega]
    simpa only [extra,if_neg (show ¬(6 ≤ j ∧ j ≤ 10) by omega),sub_zero]
      using e.high j (by omega)
  intro i hi
  by_cases hl : i≤16
  · exact hr i hl
  rw [coeff_reflect,revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt
    (h.degS.trans_lt (by omega)),half,if_neg (by omega),inverse,if_neg (by omega),mul_zero]
  exact s.zero _

lemma Front.quarter (e : Front s P H D) (h : Six P S B L E) :
    ∀ i, i ≤ 9 → s.L i ((reflect 8 B).coeff i) ((H^5).coeff i) := by
  apply Scale.root (by decide : 9 ≤ 25)
  · rw [coeff_reflect,revAt_le (by decide),h.topB]
  · rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero H,e.unit,one_pow]
  intro i hi
  have he := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (show 6 < 16-i by omega))
  rw [coeff_sub,sub_eq_zero] at he
  rw [reflect_sq h.degB (by omega),show 8+8=(16:ℕ) from rfl,he,quarter_low H (by omega)]
  have hu := e.square h i (by omega)
  rwa [coeff_reflect,revAt_le (by omega)] at hu

lemma Front.fourth (e : Front s P H D) (h : Six P S B L E) : (H^5).coeff 9=0 := by
  have hu := e.quarter h 9 (by decide)
  rw [coeff_reflect,revAt_eq_self_of_lt (by decide),coeff_eq_zero_of_natDegree_lt
    (h.degB.trans_lt (by decide))] at hu
  exact hu.unique (s.zero _)

lemma Front.initial (e : Front s P H D) (h : Six P S B L E) {n : ℕ}
    (hn : 4 ≤ n) (hn' : n≤12) :
    s.L (13+n) ((S^2-P).coeff (19-n)) (row H D n) := by
  have hu := Scale.square (show 13+n ≤ 25 by omega)
    (fun i (hi : i≤13+n) => e.square h i (by omega))
  rw [reflect_sq h.degS (by omega),show 16+16-(13+n)=19-n by omega,high_conv H n hn'] at hu
  rw [coeff_sub,row]
  simpa only [if_neg (show ¬n=0 by omega),zero_sub,sub_neg_eq_add] using hu.sub (e.high n hn')

lemma Front.leading (e : Front s P H D) (h : Six P S B L E) {n : ℕ}
    (hn : 4 ≤ n) (hn' : n≤6) : row H D n=0 := by
  have hu := e.initial h hn (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by omega))] at hu
  exact hu.unique (s.zero _)

lemma Front.last {k : Type*} [Field k] (f : R →+* k) (hf : Function.Injective f)
    (e : Front s P H D) (h : Six P S B L E) :
    tailRows (fun i => (H^5).coeff (8-i)) (fun i => row H D (19-i)) := by
  let g := (S^2-P).coeff
  let b := B.coeff
  have hb (i : ℕ) (hi : i≤8) : s.L i (b (8-i)) ((H^5).coeff i) := by
    have hu := e.quarter h i (by omega)
    rwa [coeff_reflect,revAt_le (by omega)] at hu
  have hg (i : ℕ) (hi : 7 ≤ i) (hi' : i≤12) : s.L (13+i) (g (19-i)) (row H D i) :=
    e.initial h (by omega) hi'
  have h4 := hg 7 (by decide) (by decide)
  have h3 := (hg 8 (by decide) (by decide)).sub
    ((hb 1 (by decide)).mul h4 21 rfl (by decide) (by decide))
  have h2 := ((hg 9 (by decide) (by decide)).sub
    ((hb 1 (by decide)).mul h3 22 rfl (by decide) (by decide))).sub
    ((hb 2 (by decide)).mul h4 22 rfl (by decide) (by decide))
  have h1 := (((hg 10 (by decide) (by decide)).sub
    ((hb 1 (by decide)).mul h2 23 rfl (by decide) (by decide))).sub
    ((hb 2 (by decide)).mul h3 23 rfl (by decide) (by decide))).sub
    ((hb 3 (by decide)).mul h4 23 rfl (by decide) (by decide))
  have h8 := ((((hg 11 (by decide) (by decide)).sub
    ((hb 1 (by decide)).mul h1 24 rfl (by decide) (by decide))).sub
    ((hb 2 (by decide)).mul h2 24 rfl (by decide) (by decide))).sub
    ((hb 3 (by decide)).mul h3 24 rfl (by decide) (by decide))).sub
    ((hb 4 (by decide)).mul h4 24 rfl (by decide) (by decide))
  have h7 := ((((hg 12 (by decide) (by decide)).sub
    ((hb 2 (by decide)).mul h1 25 rfl (by decide) (by decide))).sub
    ((hb 3 (by decide)).mul h2 25 rfl (by decide) (by decide))).sub
    ((hb 4 (by decide)).mul h3 25 rfl (by decide) (by decide))).sub
    ((hb 5 (by decide)).mul h4 25 rfl (by decide) (by decide))
  have ht := get_tail_rows (h.map f)
  rw [← Polynomial.map_pow,← Polynomial.map_sub] at ht
  simp only [tailRows,coeff_map,← map_ofNat f 2,← map_mul,← map_sub,hf.eq_iff] at ht
  constructor
  · have hu := h3.smul 2
    rw [map_ofNat] at hu
    apply hu.unique
    convert (hb 1 (by decide)).mul h4 21 rfl (by decide) (by decide) using 1
    exact ht.1
  · apply h7.unique
    convert (hb 1 (by decide)).mul h8 25 rfl (by decide) (by decide) using 1
    exact ht.2

theorem Front.equations {k : Type*} [Field k] (f : R →+* k) (hf : Function.Injective f)
    (e : Front s P H D) (h : Six P S B L E) : Equations H D :=
  ⟨e.fourth h,e.leading h (by decide) (by decide),e.leading h (by decide) (by decide),
    e.leading h (by decide) (by decide),e.last f hf h⟩

end MF01.Hermite19.Pure
