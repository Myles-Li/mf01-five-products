import NLA.MF01.TwinsPivot

/-! Read the constant, slope and quadratic coefficient from three
successive rows. Only the quartic and octic remain after reduction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {S B I Z A D : V[X]} {k : ℕ} {t x y : V}

lemma Window.read_row (h : Window k t S B I Z A D) (ht : π t=0)
    (hx : I.coeff 0=t^2*x) (hy : I.coeff 1=t*y)
    (i : ℕ) (hi : 2 ≤ i) (hk : i+2<k) :
    ((A.map π)^2).coeff (i+2)=(D.map π).coeff (i+2)*π x+
      (D.map π).coeff (i+1)*π y+(D.map π).coeff i*π (I.coeff 2) := by
  obtain ⟨F,hF,hF0⟩ := Window.tail t I
  let W := C x+C y*X+X^2*F.comp (C t*X)
  have hw : I.comp (C t*X)=C (t^2)*W := by
    rw [hF,hx,hy];unfold W;simp only [map_mul,map_pow];ring
  have he := h.row (i+2) (by omega) hk
  rw [hw,mul_left_comm,coeff_C_mul,show i+2-1=2+(i-1) by omega,pow_add,
    mul_assoc,← mul_add] at he
  have hr := congrArg π (mul_left_cancel₀ (pow_ne_zero 2 h.live) he).symm
  rw [map_add,map_mul,map_pow,ht,zero_pow (by omega : i-1≠0),zero_mul,add_zero,
    ← coeff_map,← coeff_map,Polynomial.map_pow,Polynomial.map_mul] at hr
  have hu : W.map π=C (π x)+C (π y)*X+X^2*C (π (I.coeff 2)) := by
    unfold W
    rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
      Polynomial.map_X,map_shrunk ht,← coeff_zero_eq_eval_zero,coeff_map,hF0]
  rw [hr,hu,mul_add,mul_add,← mul_assoc (D.map π) (C (π y)),← mul_assoc _ (X^2),
    coeff_add,coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_C,coeff_mul_C,coeff_mul_X_pow]

structure Values (t : V) (I : V[X]) (P U : (ResidueField V)[X]) (H : ResidueField V)
    (x y : V) : Prop where
  constant : I.coeff 0=t^2*x
  linear : I.coeff 1=t*y
  second : π (I.coeff 2)=H
  fifth : (P^2).coeff 5=π y+U.coeff 3*H
  fourth : (P^2).coeff 4=π x+U.coeff 3*π y+U.coeff 2*H

lemma Window.values (h : Window k t S B I Z A D) (ht : π t=0) (hk : 6<k)
    {P U : (ResidueField V)[X]} {H j : ResidueField V}
    (ha : A.map π=P) (hd : D.map π=U) (hs : Side k P U H j) :
    ∃ x y, Values t I P U H x y := by
  have h5 := coeff_eq_zero_of_natDegree_lt (hs.degU.trans_lt (by decide : 4<5))
  have h6 := coeff_eq_zero_of_natDegree_lt (hs.degU.trans_lt (by decide : 4<6))
  obtain ⟨x,y,hx,hy⟩ := h.first_two (by omega) (by rw [← coeff_map,hd,hs.topU])
    (by rw [← coeff_map,hd,h5])
  have hv := h.read_row ht hx hy
  rw [ha,hd] at hv
  have hp := hv 4 (by decide) hk
  have hm := hv 3 (by decide) (by omega)
  have hl := hv 2 (by decide) (by omega)
  norm_num only [Nat.reduceAdd,h5,h6,hs.sixth,hs.topU,zero_mul,one_mul,zero_add] at hp hm hl
  rw [← hp] at hm hl
  exact ⟨x,y,hx,hy,hp.symm,hm,hl⟩

end MF01.LastGate.ContactLift.Ends.Twins
