import NLA.MF01.EndsRootPart
import NLA.MF01.TripleFrame
import NLA.MF01.ContactModPair

/-! Extract the local degree-twenty block at the right endpoint.
Everything so far takes place in the original valuation ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V

structure Block (f : Frame c) where
  Q : V[X]
  H : V[X]
  monic : Q.Monic
  degree : Q.natDegree=20
  image : Q.map π=(X-1)^20
  high : (X-1)^14∣Q
  left : X^12∣H
  right : (X-1)^14∣H-1
  eqn : c.P=Q*X^12+C c.θ*H

lemma y_monic (R : Type*) [CommRing R] : (X-1:R[X]).Monic := by
  simpa using monic_X_sub_C (1:R)

theorem block (f : Frame c) : Nonempty (Block f) := by
  have hm := (monic_X (R:=V)).pow 12
  have hn := (y_monic V).pow 14
  have hi : (X:V[X])^12*(X-1)^14≠1 := by
    intro he;simpa using congrArg (eval 0) he
  have hc : IsCoprime (((X:V[X])^12).map π) (((X-1:V[X])^14).map π) := by
    simp only [Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sub,Polynomial.map_one]
    exact coprime01.pow
  obtain ⟨H,M,he,hx,hy,hd⟩ := Pair.join_mod c.ne hm hn hi hc c.left c.right
  let Q := (X-1)^14*M
  have he' : c.P=X^12*Q+C c.θ*H := by rw [he,mul_assoc]
  have ht : π c.θ=0 := by rw [f.value,map_mul,f.tiny,zero_mul]
  have h0 := congrArg (Polynomial.map π) he'
  rw [f.output,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    show (C c.θ*H).map π=(C c.θ).map π*H.map π from Polynomial.map_mul π,Polynomial.map_C,ht,map_zero,zero_mul,add_zero] at h0
  have hQ := (mul_left_cancel₀ (pow_ne_zero 12 X_ne_zero) h0).symm
  have hp := monic_of_natDegree_le_of_coeff_eq_one 32 c.prog.degP c.prog.topP
  have hp' := natDegree_eq_of_le_of_coeff_ne_zero c.prog.degP (c.prog.topP.trans_ne one_ne_zero)
  have hH : (C c.θ*H).natDegree<c.P.natDegree := by
    rw [hm.natDegree_mul hn,natDegree_X_pow,
      show ((X-1:V[X])^14).natDegree=14 by
        rw [← (hn.natDegree_map π),Polynomial.map_pow,Polynomial.map_sub,
          Polynomial.map_X,Polynomial.map_one,deg_right]] at hd
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)
  have hM := hp.sub_of_left (degree_lt_degree hH)
  rw [he',add_sub_cancel_right] at hM
  have hmQ := hm.of_mul_monic_left hM
  refine ⟨⟨Q,H,hmQ,?_,hQ,⟨M,rfl⟩,hx,hy,by rw [he',mul_comm Q]⟩⟩
  rw [← hmQ.natDegree_map π,hQ,deg_right]

variable [CharP (ResidueField V) 13]

lemma part_at_one {P : V[X]} {n : ℕ} (hn : 0<n) (hp : P.Monic)
    (hi : P.map π=(X-1)^(n+n)) :
    ∃ R : V[X], R.Monic ∧ R.natDegree=n ∧ R.map π=(X-1)^n ∧ (R^2-P).natDegree<n := by
  have hd : P.natDegree=n+n := by rw [← hp.natDegree_map π,hi,deg_right]
  obtain ⟨R,hr,hR,hl⟩ := root_part (unit_two V (by decide : 2<13)) hn hp hd
  refine ⟨R,hr,hR,?_,hl⟩
  have hh := natDegree_map_le (f:=π) |>.trans_lt hl
  rw [Polynomial.map_sub,Polynomial.map_pow,hi,pow_add,← sq] at hh
  exact unique_part two_unit13 (hr.map π) ((hr.natDegree_map π).trans hR)
    ((y_monic _).pow n) (deg_right n) hh

end MF01.LastGate.ContactLift.Ends.Triple
