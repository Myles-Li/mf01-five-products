import NLA.MF01.CubicProgram

/-! Replace rational-valued comparisons by divisibility in the valuation ring. -/

open Polynomial IsLocalRing
namespace MF01.Cubic19
open Hermite19 Truncated19

variable {V : ValuationSubring K}
local notation "π" => residue V

lemma value_root (a : V) {n : ℕ} (hn : n ≠ 0) : ∃ y : V, y^n = a := by
  let P := X^n-C a
  have hm : P.Monic := monic_X_pow_sub_C _ hn
  have hd : P.natDegree ≠ 0 := by rw [show P = _ from rfl,natDegree_sub_C,natDegree_X_pow];exact hn
  obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero ((split_local hm).roots_ne_zero hd)
  have he := isRoot_of_mem_roots hy
  rw [IsRoot,show P = _ from rfl,eval_sub,eval_X_pow,eval_C,sub_eq_zero] at he
  exact ⟨y,he⟩

variable {u v w s g d t0 t1 t2 t3 t4 t5 t : V}

lemma common_scale (hu : π u=0) (hv : π v=0) (hw : π w=0)
    (hn : b9 u v w ≠ 0) :
    ∃ t x y z : V, t ≠ 0 ∧ π t=0 ∧ u=t*x ∧ v=t^2*y ∧ w=t^3*z ∧
      (π x ≠ 0 ∨ π y ≠ 0 ∨ π z ≠ 0) := by
  obtain ⟨v',hv'⟩ := value_root v (n:=2) (by decide)
  obtain ⟨w',hw'⟩ := value_root w (n:=3) (by decide)
  obtain ⟨t,ht,hd⟩ := choose_common [u,v',w'] (by simp)
  obtain ⟨x,hx⟩ := hd u (by simp)
  obtain ⟨a,ha⟩ := hd v' (by simp)
  obtain ⟨b,hb⟩ := hd w' (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  have ht0 : t ≠ 0 := by
    intro he
    apply hn
    rw [hx,← hv',← hw',ha,hb,he]
    simp [b9]
  have ht' : π t=0 := by
    rcases ht with e|e|e
    · exact (congrArg π e).trans hu
    · rw [← hv',map_pow,← e] at hv
      simpa using hv
    · rw [← hw',map_pow,← e] at hw
      simpa using hw
  refine ⟨t,x,a^2,b^3,ht0,ht',hx,by rw [← hv',ha,mul_pow],by rw [← hw',hb,mul_pow],?_⟩
  rcases ht with e|e|e
  · left
    have hz := mul_left_cancel₀ ht0 ((mul_one t).trans (e.trans hx))
    rw [← hz,map_one]
    exact one_ne_zero
  · right;left
    have hz := mul_left_cancel₀ ht0 ((mul_one t).trans (e.trans ha))
    simp [← hz]
  · right;right
    have hz := mul_left_cancel₀ ht0 ((mul_one t).trans (e.trans hb))
    simp [← hz]

namespace Layer

lemma nz9 (h : Layer u v w s g d t0 t1 t2 t3 t4 t5) : b9 u v w ≠ 0 := by
  rw [h.p2]
  exact mul_ne_zero h.nd h.unit2.ne_zero

lemma divides (h : Layer u v w s g d t0 t1 t2 t3 t4 t5) {x y z : V}
    (hu : u=t*x) (hv : v=t^2*y) (hw : w=t^3*z) : t^9 ∣ d := by
  obtain ⟨k,hk⟩ := h.unit2.exists_right_inv
  refine ⟨b9 x y z*k,?_⟩
  rw [← mul_assoc,← b9_wt,← hu,← hv,← hw,h.p2,mul_assoc,hk,mul_one]

lemma power19 (h : Layer u v w s g d t0 t1 t2 t3 t4 t5) : s^8 ∣ (19:V) := by
  have hs : s ≠ 0 := by
    intro he
    have hf := h.p5
    rw [he,zero_pow (by decide)] at hf
    exact mul_ne_zero h.nd h.unit5.ne_zero hf.symm
  obtain ⟨k,hk⟩ := h.unit5.exists_right_inv
  refine ⟨k*t4,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 11 hs)
  rw [h.p4]
  symm
  calc
    _ = s^19*k*t4 := by ring
    _ = _ := by rw [h.p5,mul_assoc d,hk,mul_one]

lemma right_small (h : Layer u v w s g d t0 t1 t2 t3 t4 t5)
    (ht : t^9 ∣ d) : s*t^6 ∣ 19*s^6 := by
  have hh : t^6 ∣ s^13 := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (n:=3) (by decide)).mp
    rw [← pow_mul,← pow_mul]
    have hv : t^9 ∣ s^19 := by rw [h.p5];exact ht.trans (dvd_mul_right d t5)
    have ha := pow_dvd_pow_of_dvd hv 2
    rw [← pow_mul,← pow_mul] at ha
    exact ha.trans (pow_dvd_pow _ (by decide))
  obtain ⟨k,hk⟩ := h.power19
  obtain ⟨r,hr⟩ := hh
  refine ⟨r*k,?_⟩
  rw [hk]
  calc
    _ = s*s^13*k := by ring
    _ = _ := by rw [hr];ring

lemma initial (h : Layer u v w s g d t0 t1 t2 t3 t4 t5)
    {x y z : V} (ht : t ≠ 0) (hπ : π t=0)
    (hu : u=t*x) (hv : v=t^2*y) (hw : w=t^3*z) :
    π (b7 x y z) = 0 ∧ π (b8 x y z) = 0 := by
  obtain ⟨k,hk⟩ := h.divides hu hv hw
  have h0 := h.p0
  have ha := h.p1
  rw [hu,hv,hw,b7_wt,hk] at h0
  rw [hu,hv,hw,b8_wt,hk] at ha
  have hx : b7 x y z=t^2*k*t0 := by
    apply mul_left_cancel₀ (pow_ne_zero 7 ht)
    rw [h0];ring
  have hy : b8 x y z=t*k*t1 := by
    apply mul_left_cancel₀ (pow_ne_zero 8 ht)
    rw [ha];ring
  simp [hx,hy,hπ]

end Layer
end MF01.Cubic19
