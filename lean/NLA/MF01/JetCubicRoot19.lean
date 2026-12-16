import NLA.MF01.JetExcludeEvenSquare19

/-! A monic depressed cubic shared by the two remaining non-axial
    tables. Its integral generator v is 4/(4s-1)-7. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets.Cubic

def equation {R : Type*} [CommRing R] (s : R) :=
  2240*s^3-6160*s^2+4004*s-715

def relation {R : Type*} [CommRing R] (v : R) : Prop := v^3=77*v+231

variable {F : Type*} [Field F] [CharP F 19]

lemma from_even {y k u : F} (hy : y*u^2=1)
    (h : y*(y^2+11*k)*(y^4+10*y^2*k+17*k^2)=0) : equation (k*u^4)=0 := by
  have hp : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  have he : (y*u^2)*((y*u^2)^2+11*(k*u^4))*((y*u^2)^4+10*(y*u^2)^2*(k*u^4)+17*(k*u^4)^2)=0 := by
    linear_combination u^14*h
  rw [hy] at he
  unfold equation
  linear_combination 7*he+(49*(k*u^4)^3-371*(k*u^4)^2+203*(k*u^4)-38)*hp

lemma from_square {x k u : F} (hx : 10*x*u=1)
    (h : (k-3*x^2)*(k^2+13*x^2*k+16*x^4)=0) : equation (k*u^2)=0 := by
  have hp : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  have h4 : x^2*u^2=4 := by
    have h2 : x*u=2 := by linear_combination 2*hx-x*u*hp
    rw [← mul_pow,h2]
    ring
  have he : (k*u^2-3*(x^2*u^2))*((k*u^2)^2+13*(x^2*u^2)*(k*u^2)+16*(x^2*u^2)^2)=0 := by
    linear_combination u^6*h
  rw [h4] at he
  unfold equation
  linear_combination 17*he+(117*(k*u^2)^3-360*(k*u^2)^2+540*(k*u^2)+2711)*hp

lemma nonzero {s : F} (hs : equation s=0) : s≠0 := by
  intro h
  have hn : (715:F)≠0 := by exact_mod_cast cast19_ne (F:=F) 715 (by decide)
  apply hn
  unfold equation at hs
  rw [h] at hs
  linear_combination -hs

lemma inverse {s : F} (hs : equation s=0) : 4*s-1≠0 := by
  intro h
  have hn : (64:F)≠0 := by exact_mod_cast cast19_ne (F:=F) 64 (by decide)
  apply hn
  unfold equation at hs
  linear_combination (560*s^2-1400*s+651)*h-hs

lemma change_root {s : F} (hs : equation s=0) :
    ∃ v, relation v ∧ 140*s=4*v^2-28*v-77 := by
  have hn := inverse hs
  let w := 4*s-1
  let v := (11-28*s)/w
  have hv : v*(4*s-1)=11-28*s := div_mul_cancel₀ _ hn
  refine ⟨v,?_,?_⟩
  · unfold relation
    apply mul_right_cancel₀ (pow_ne_zero 3 hn)
    unfold equation at hs
    linear_combination -hs+((v*(4*s-1))^2+(v*(4*s-1))*(11-28*s)+(11-28*s)^2-
      77*(4*s-1)^2)*hv
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  unfold equation at hs
  linear_combination hs+(-4*(v*(4*s-1)+(11-28*s))+28*(4*s-1))*hv

variable {V : ValuationSubring K}
local notation "π" => residue V

theorem lift {s : ResidueField V} [CharP (ResidueField V) 19] (hs : equation s=0) :
    ∃ v : V, relation v ∧ 140*s=4*(π v)^2-28*π v-77 := by
  obtain ⟨v,hv,he⟩ := change_root hs
  let P : V[X] := X^3-(C 77*X+C 231)
  have hM : P.Monic := by
    apply monic_X_pow_sub
    apply degree_le_natDegree.trans_lt
    exact WithBot.coe_lt_coe.mpr ((show (C 77*X+C 231:V[X]).natDegree≤1 by compute_degree!).trans_lt
      (by decide : 1<3))
  have hn : P.map π≠0 := (hM.map π).ne_zero
  have hr : v ∈ (P.map π).roots := by
    rw [mem_roots hn,IsRoot]
    simp only [P,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,map_X,
      Polynomial.map_mul,map_C,map_ofNat π,eval_sub,eval_X_pow,eval_add,eval_mul,eval_X,
      eval_C,sub_eq_zero]
    exact hv
  rw [(split_local hM).roots_map_of_ne_zero hn] at hr
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hr
  have hh := isRoot_of_mem_roots hu
  simp only [P,IsRoot,eval_sub,eval_X_pow,eval_add,eval_mul,eval_X,eval_C,sub_eq_zero] at hh
  exact ⟨u,hh,he⟩

end MF01.Hermite19.Jets.Cubic
