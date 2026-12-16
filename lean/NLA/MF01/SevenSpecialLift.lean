import NLA.MF01.SevenSpecialRows
import NLA.MF01.CollisionScale13

/-! Scale the input itself. Both the separation and the value are
carried through the equations, including at a collision. -/
open Polynomial
namespace MF01.Seven
open LastGate Digits13 Digits13.Form Special Special.Code
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}
variable {U : F[X]} {x y z w : F}

omit [CharP F 13] in
lemma seventh_ne (hu : U.natDegree=7) : U.coeff 7≠0 := by
  have hn : U≠0 := by intro h;rw [h,natDegree_zero] at hu;contradiction
  rw [←hu]
  exact leadingCoeff_ne_zero.mpr hn

omit [CharP F 13] in
lemma series_low (x y z : F) :
    series x y z zeroList=1+C x*X^5+C y*X^6+C z*X^7 := by
  simp [zeroList,series]
  ring

omit [CharP F 13] in
lemma series_high (x y z : F) :
    series x y z oneList=1+X+9*X^2+X^3+C x*X^5+C y*X^6+C z*X^7 := by
  simp [oneList,series,map_ofNat]
  ring

lemma series_scaled (x y z w : F) :
    (series x y z oneList).comp (C w*X)=
      (1+C (9*w)*X)^3+C (x*w^5)*X^5+C (y*w^6)*X^6+C (z*w^7)*X^7 := by
  have he : (13:F[X])=0 := by simpa only [map_ofNat,map_zero] using congrArg (C : F →+* F[X]) (zero13 (F:=F))
  simp only [series_high,add_comp,mul_comp,pow_comp,one_comp,X_comp,C_comp,
    ofNat_comp,map_mul,map_pow,map_ofNat]
  linear_combination -(2*C w*X+18*(C w*X)^2+56*(C w*X)^3)*he

lemma base_system (r : Core F a b) (hu : r.top.natDegree≤7) :
    Chart.System r.top (r.d^13) r.θ := by
  have h : Chart.Scaled r r.top 1 (r.d^13) r.θ := by
    exact ⟨one_ne_zero,hu,fun _ => by simp,by simp,by simp⟩
  exact h.system

lemma Critical.linear {r : Core F a b} (h : Critical r.top) (hu : r.top.natDegree=7) :
    r.top.coeff 1≠0 := by
  intro ha
  rcases r.cases with ⟨hd,-⟩|⟨hd,-⟩
  · have hs := base_system r hu.le
    rw [hd,one_pow] at hs
    apply Special.Zero.exclude _ hs (seventh_ne hu) (x:=r.top.coeff 5) (y:=r.top.coeff 6)
    have he := h.shape r.top_const hu.le
    simp only [ha,mul_zero,map_zero,zero_mul,add_zero,one_pow] at he
    rw [series_low]
    exact he.symm
  exact r.collision_first hd hu ha

omit [CharP F 13] in
lemma special_scaled {r : Core F a b} (hw : w≠0)
    (he : (series x y z oneList).comp (C w*X)=r.top) :
    Chart.Scaled r (series x y z oneList) w ((r.d/w)^13) (r.θ/w^19) := by
  refine ⟨hw,?_,?_,?_,(div_mul_cancel₀ _ (pow_ne_zero _ hw)).symm⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [entry_series,List.getD_eq_getElem?_getD,List.getElem?_eq_none
      (by change 8≤n; omega : oneList.length≤n)]
    exact ev_zero x y z
  · intro n
    rw [←he,comp_C_mul_X_coeff,zero_add]
  rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hw)]

lemma Critical.normal {r : Core F a b} (h : Critical r.top) (hu : r.top.natDegree=7) :
    ∃ x y z w : F, w≠0 ∧ (series x y z oneList).comp (C w*X)=r.top ∧
      Solution x y z ((r.d/w)^13) (r.θ/w^19) := by
  let w := r.top.coeff 1
  have hw : w≠0 := h.linear hu
  let R := fun i => r.top.coeff i/w^i
  have he : (series (R 5) (R 6) (R 7) oneList).comp (C w*X)=r.top := by
    simp only [series_scaled,R,div_mul_cancel₀ _ (pow_ne_zero _ hw)]
    exact (h.shape r.top_const hu.le).symm
  exact ⟨R 5,R 6,R 7,w,hw,he,High.solution rfl (special_scaled hw he).system
    (div_ne_zero (seventh_ne hu) (pow_ne_zero _ hw))⟩

lemma Critical.separate {r : Core F a b} (h : Critical r.top) (hu : r.top.natDegree=7) :
    r.d=1 := by
  obtain ⟨x,y,z,w,-,-,hs⟩ := h.normal hu
  rcases r.cases with ⟨hd,-⟩|⟨hd,-⟩
  · exact hd
  exact (hs.sep_ne (by simp [hd])).elim

end MF01.Seven
