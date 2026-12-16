import NLA.MF01.EndsZoom
import NLA.MF01.TripleOrders

/-! Simultaneous local scaling of the two actual square roots.
The input is nontrivial because the lower normalized error is visible. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
open Zoom

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g}
local notation "π" => residue V

structure Chart (r : Roots g) where
  t : V
  P : V[X]
  Q : V[X]
  live : t≠0
  small : π t=0
  first : Fits t 10 (taylor 1 r.R) P
  second : Fits t 5 (taylor 1 r.U) Q
  marked : P.map π≠X^10 ∨ Q.map π≠X^5

lemma small_coeff {P : V[X]} {n : ℕ} (h : P.map π=(X-1)^n) (i : Fin n) :
    π ((taylor 1 P).coeff i)=0 := by
  rw [← coeff_map,map_taylor,map_one,h,taylor_pow,map_sub,taylor_X,taylor_one,
    map_one,add_sub_cancel_right,coeff_X_pow,if_neg i.isLt.ne]

lemma marked_coeff {P Q : V[X]} {t : V} {n : ℕ}
    (ht : t≠0) (hf : Fits t n P Q) (i : Fin n)
    (hi : P.coeff i=1*t^(n-i.val)) : Q.map π≠X^n := by
  rw [hf.coeff] at hi
  have hx := mul_right_cancel₀ (pow_ne_zero _ ht) hi
  intro h
  have he := congrArg (fun W : (ResidueField V)[X] => W.coeff i) h
  rw [coeff_map,hx,map_one,coeff_X_pow,if_neg i.isLt.ne] at he
  exact one_ne_zero he

lemma mark_exists (r : Roots g) :
    (∃ i : Fin 10, (taylor 1 r.R).coeff i≠0) ∨
    (∃ i : Fin 5, (taylor 1 r.U).coeff i≠0) := by
  by_contra hh
  push Not at hh
  have hR := pure (P:=taylor 1 r.R) (by rw [Monic,leadingCoeff_taylor];exact r.monicR)
    (by rw [natDegree_taylor,r.degR]) hh.1
  have hU := pure (P:=taylor 1 r.U) (by rw [Monic,leadingCoeff_taylor];exact r.monicU)
    (by rw [natDegree_taylor,r.degU]) hh.2
  have hd := congrArg (taylor (1:V)) r.sqU
  rw [map_sub,taylor_pow,taylor_mul,taylor_C,hR,hU,← pow_mul,sub_self] at hd
  have hz := (mul_eq_zero.mp hd.symm).resolve_left (C_ne_zero.mpr f.hb)
  have he := congrArg (taylor (-1:V)) hz
  rw [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
  exact r.not_four (by rw [he,Polynomial.map_zero];exact dvd_zero _)

theorem chart (r : Roots g) : Nonempty (Chart r) := by
  let w : Fin 10 ⊕ Fin 5 → ℕ := Sum.elim (fun i => 10-i.val) (fun i => 5-i.val)
  let x : Fin 10 ⊕ Fin 5 → V := Sum.elim
    (fun i => (taylor 1 r.R).coeff i) (fun i => (taylor 1 r.U).coeff i)
  have hw (i) : 0<w i := by cases i <;> simp only [w,Sum.elim_inl,Sum.elim_inr] <;> omega
  have hx : ∃ i, x i≠0 := by
    rcases mark_exists r with ⟨i,hi⟩|⟨i,hi⟩
    · exact ⟨.inl i,hi⟩
    exact ⟨.inr i,hi⟩
  have hz (i) : π (x i)=0 := by
    cases i with
    | inl i => exact small_coeff r.redR i
    | inr i => exact small_coeff r.redU i
  obtain ⟨t,ht,ht0,y,hy,j,hj⟩ := Zoom.normalize V w hw x hx hz
  obtain ⟨P,hP⟩ := fit (P:=taylor 1 r.R) (n:=10) (t:=t) (f:=fun i => y (.inl i))
    (by rw [Monic,leadingCoeff_taylor];exact r.monicR)
    (by rw [natDegree_taylor,r.degR]) (fun i => hy (.inl i))
  obtain ⟨Q,hQ⟩ := fit (P:=taylor 1 r.U) (n:=5) (t:=t) (f:=fun i => y (.inr i))
    (by rw [Monic,leadingCoeff_taylor];exact r.monicU)
    (by rw [natDegree_taylor,r.degU]) (fun i => hy (.inr i))
  refine ⟨⟨t,P,Q,ht,ht0,hP,hQ,?_⟩⟩
  specialize hy j
  rw [hj] at hy
  cases j with
  | inl i => exact .inl (marked_coeff ht hP i hy)
  | inr i => exact .inr (marked_coeff ht hQ i hy)

end MF01.LastGate.ContactLift.Ends.Triple
