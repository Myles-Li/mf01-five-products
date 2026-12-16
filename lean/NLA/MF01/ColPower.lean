import NLA.MF01.ColRowsData

open Polynomial MF01.Hermite19
namespace MF01.Terms19.ColPack.AtZero
open Duo
open Expr (applyAt)

variable {F : Type*} [Field F] (x : Point F) (b : F)

noncomputable def poly : F[X] :=
  X^32+C x.y*X^31+C x.z*X^30+C x.w*X^29+C x.a*X^28+C x.b*X^27+C b*X^19

lemma deg : (poly x b).natDegree ≤ 32 := by
  dsimp [poly]
  compute_degree!

lemma low {i : ℕ} (hi : i < 19) : (poly x b).coeff i = 0 := by
  simp only [poly,coeff_add,coeff_X_pow,coeff_C_mul_X_pow]
  split_ifs <;> first | omega | ring

set_option maxHeartbeats 1000000 in
lemma base : models x b f1 (reflect 32 (poly x b)) := by
  intro i hi
  rw [coeff_reflect,revAt_le (by omega)]
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [poly,coeff_X_pow,coeff_C_mul_X_pow,Duo.value,Duo.get,Duo.load,f1,List.getD,layers,slab,
      up,word,expand,decode,read,mon,applyAt]

variable [CharP F 19]

lemma powers : models x b f5 ((reflect 32 (poly x b))^5) ∧
    models x b f10 ((reflect 32 (poly x b))^10) := by
  have h0 := base x b
  have m2 := cov_sound x b chk2 h0 h0
  have m4 := cov_sound x b chk4 m2 m2
  have m5 := cov_sound x b chk5 m4 h0
  have m10 := cov_sound x b chk10 m5 m5
  let z := reflect 32 (poly x b)
  change models x b f5 (z^5) ∧ models x b f10 (z^10)
  rw [show z^5=z*z*(z*z)*z by ring,show z^10=z*z*(z*z)*z*(z*z*(z*z)*z) by ring]
  exact ⟨m5,m10⟩

lemma coeff5 (i : ℕ) (hi : i < 20) :
    value x b (get f5 i) = ((poly x b)^5).coeff (160-i) :=
  ((powers x b).1 i hi).trans (front_coeff (deg x b) 5 i (by omega))

lemma coeff10 (i : ℕ) (hi : i < 20) :
    value x b (get f10 i) = ((poly x b)^10).coeff (320-i) :=
  ((powers x b).2 i hi).trans (front_coeff (deg x b) 10 i (by omega))

theorem first_four (h : rootFree (poly x b)) :
    value x b r9=0 ∧ value x b r17=0 ∧ value x b r18=0 ∧ value x b r19=0 := by
  obtain ⟨h9,h17,h18,h19,_⟩ := h
  rw [r9,r17,r18,coeff5 _ _ _ (by decide),coeff10 _ _ _ (by decide),
    coeff10 _ _ _ (by decide),cert_ok x b testr19,value_minus,
    coeff10 _ _ _ (by decide),top19,value_single]
  refine ⟨h9,h17,h18,?_⟩
  have ht : (get f10 1).fst = small 1 [[⟨1,0x2800⟩]] := by rfl
  have h1 : rootCoeff (poly x b) 15 = x.y*10 := by
    have he := coeff10 x b 1 (by decide)
    rw [Duo.value,ht] at he
    exact he.symm.trans (by
      norm_num [small,layers,slab,up,word,expand,decode,read,mon,applyAt])
  have hp : (10:F)^19 = 10 := by
    have hn : (19:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 19
    calc
      _ = 10 + 19*(526315789473684210:F) := by norm_num
      _ = _ := by rw [hn,zero_mul,add_zero]
  rw [show 320-19=(301:ℕ) by decide,h19,h1,mul_pow,hp]
  norm_num [applyAt,read,mon]

end MF01.Terms19.ColPack.AtZero
