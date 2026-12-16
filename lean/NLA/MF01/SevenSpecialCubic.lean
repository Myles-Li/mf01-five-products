import NLA.MF01.SevenSpecialTail

/-! The exceptional system implies a cubic. One root contradicts the
endpoint equation. The quadratic factor forces equal endpoint values. -/
namespace MF01.Seven.Special
open Digits13 Digits13.Form LastGate
variable {F : Type*} [Field F] {x y z u t : F}

@[simp] lemma eval_2 : ev x y z 2=2 := ev_num x y z 2
@[simp] lemma eval_4 : ev x y z 4=4 := ev_num x y z 4
@[simp] lemma eval_5 : ev x y z 5=5 := ev_num x y z 5
@[simp] lemma eval_7 : ev x y z 7=7 := ev_num x y z 7
@[simp] lemma eval_8 : ev x y z 8=8 := ev_num x y z 8
@[simp] lemma eval_9 : ev x y z 9=9 := ev_num x y z 9
@[simp] lemma eval_10 : ev x y z 10=10 := ev_num x y z 10

structure Solution (x y z u t : F) : Prop where
  highA : ev x y z aRow=0
  highB : ev x y z bRow=0
  highC : ev x y z cRow=0
  det : ev x y z detRow=0
  sep : ev x y z separation=u
  theta : ev x y z value=t
  nz : z≠0

variable [CharP F 13]
namespace Solution
variable (h : Solution x y z u t)
include h

theorem planes : ev x y z l1=0 ∧ ev x y z l2=0 := by
  have a := same x y z verified1
  have b := same x y z verified2
  simp only [identity1,identity2,ev_add,ev_mul,h.highA,h.highB,h.highC,h.det,
    mul_zero,zero_add,ev_pow,ev_X₃] at a b
  exact ⟨(mul_eq_zero.mp a.symm).resolve_left (pow_ne_zero _ h.nz),
    (mul_eq_zero.mp b.symm).resolve_left (pow_ne_zero _ h.nz)⟩

theorem cub : ev x y z cubic=0 := by
  have a := same x y z vBez
  rw [← a]
  simp only [bez,ev_mul,ev_add,h.highA,h.highB,h.planes.1,h.planes.2,mul_zero,zero_add]

theorem parameters : u=2*z+9*(z^2+8*z+10) ∧ t=z^2+8*z+10 := by
  have a := same x y z vDist
  have b := same x y z vVal
  simp only [dist,val,ev_add,ev_mul,h.planes.1,h.planes.2,h.cub,mul_zero,zero_add,
    ev_sub,h.sep,h.theta,eval_2,eval_9,ev_X₃] at a b
  have he : ev x y z quad=z^2+8*z+10 := by simp [quad]
  rw [he] at a b
  constructor
  · linear_combination -a
  · exact sub_eq_zero.mp b.symm

theorem alternatives :
    (z=5 ∧ y=8 ∧ x=4 ∧ u=9 ∧ t=10) ∨
    (z^2+8*z+10=0 ∧ u=2*z ∧ t=0 ∧ x=2*z+8 ∧ y=12-z) := by
  have hc := h.cub
  obtain ⟨hd,ht⟩ := h.parameters
  obtain ⟨h1,h2⟩ := h.planes
  simp only [cubic,quad,l1,l2,ev_sub,ev_add,ev_mul,ev_pow,ev_X₁,ev_X₂,ev_X₃,
    eval_4,eval_5,eval_7,eval_8,eval_10] at hc h1 h2
  rcases mul_eq_zero.mp hc with hz|hz
  · have he := sub_eq_zero.mp hz
    rw [he] at h1 h2 hd ht
    have hy : y=8 := by linear_combination h2+9*(zero13 (F:=F))
    refine .inl ⟨he,hy,?_,?_,?_⟩
    · linear_combination h1-hy
    · linear_combination hd+52*(zero13 (F:=F))
    · linear_combination ht+5*(zero13 (F:=F))
  rw [hz,mul_zero,add_zero] at hd
  have hy : y=12-z := by
    linear_combination h2+4*hz-(2*z+4)*(zero13 (F:=F))
  refine .inr ⟨hz,hd,ht.trans hz,?_,hy⟩
  linear_combination h1-hy-(zero13 (F:=F))

theorem sep_ne : u≠0 := by
  rcases h.alternatives with ⟨-,-,-,hu,-⟩|⟨-,hu,-⟩
  · rw [hu]
    exact_mod_cast (show ((9:ℕ):F)≠0 from fun he =>
      (by decide : ¬13∣9) ((CharP.cast_eq_zero_iff _ 13 _).mp he))
  rw [hu]
  exact mul_ne_zero two_unit13 h.nz

end Solution
end MF01.Seven.Special
