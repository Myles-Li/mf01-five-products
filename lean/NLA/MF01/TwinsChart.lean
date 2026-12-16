import NLA.MF01.TwinsRoots
import NLA.MF01.TripleChart

/-! One scale for all four actual polynomial parts and the two
global errors. The exponents 10 and 5 are provisional; the
marked-coordinate argument below will rule out spurious scales. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f}

structure Chart (r : Roots g) where
  t : V
  a : V
  b : V
  P : V[X]
  Q : V[X]
  U : V[X]
  W : V[X]
  live : t≠0
  small : π t=0
  upper : f.d=a*t^10
  lower : f.b=b*t^5
  fitP : Fits t 8 r.upper.P P
  fitQ : Fits t 8 (taylor 1 r.upper.Q) Q
  fitU : Fits t 4 r.lower.P U
  fitW : Fits t 4 (taylor 1 r.lower.Q) W
  seen : a=1 ∨ b=1 ∨ P.map π≠X^8 ∨ Q.map π≠X^8 ∨ U.map π≠X^4 ∨ W.map π≠X^4

lemma small_left {P : V[X]} {n : ℕ} (h : P.map π=X^n) (i : Fin n) :
    π (P.coeff i)=0 := by
  rw [← coeff_map,h,coeff_X_pow,if_neg i.isLt.ne]

theorem chart (r : Roots g) : Nonempty (Chart r) := by
  let w : (Unit ⊕ Unit) ⊕ (Fin 8 ⊕ Fin 8) ⊕ (Fin 4 ⊕ Fin 4) → ℕ :=
    Sum.elim (Sum.elim (fun _ => 10) (fun _ => 5))
      (Sum.elim (Sum.elim (fun i => 8-i.val) (fun i => 8-i.val))
        (Sum.elim (fun i => 4-i.val) (fun i => 4-i.val)))
  let x : (Unit ⊕ Unit) ⊕ (Fin 8 ⊕ Fin 8) ⊕ (Fin 4 ⊕ Fin 4) → V :=
    Sum.elim (Sum.elim (fun _ => f.d) (fun _ => f.b))
      (Sum.elim (Sum.elim (fun i => r.upper.P.coeff i) (fun i => (taylor 1 r.upper.Q).coeff i))
        (Sum.elim (fun i => r.lower.P.coeff i) (fun i => (taylor 1 r.lower.Q).coeff i)))
  have hw (i) : 0<w i := by
    rcases i with (i|i)|((i|i)|(i|i)) <;> simp only [w,Sum.elim_inl,Sum.elim_inr] <;> omega
  have hz (i) : π (x i)=0 := by
    rcases i with (i|i)|((i|i)|(i|i))
    · exact f.tiny
    · exact f.small
    · exact small_left r.upper.redP i
    · exact Triple.small_coeff r.upper.redQ i
    · exact small_left r.lower.redP i
    · exact Triple.small_coeff r.lower.redQ i
  obtain ⟨t,ht,ht0,y,hy,j,hj⟩ := Zoom.normalize V w hw x ⟨.inl (.inl ()),f.hd⟩ hz
  obtain ⟨P,hP⟩ := fit (t:=t) (f:=fun i => y (.inr (.inl (.inl i))))
    r.upper.monicP r.upper.degP (fun i => hy (.inr (.inl (.inl i))))
  obtain ⟨Q,hQ⟩ := fit (P:=taylor 1 r.upper.Q) (n:=8) (t:=t)
    (f:=fun i => y (.inr (.inl (.inr i))))
    (by rw [Monic,leadingCoeff_taylor];exact r.upper.monicQ)
    (by rw [natDegree_taylor,r.upper.degQ]) (fun i => hy (.inr (.inl (.inr i))))
  obtain ⟨U,hU⟩ := fit (t:=t) (f:=fun i => y (.inr (.inr (.inl i))))
    r.lower.monicP r.lower.degP (fun i => hy (.inr (.inr (.inl i))))
  obtain ⟨W,hW⟩ := fit (P:=taylor 1 r.lower.Q) (n:=4) (t:=t)
    (f:=fun i => y (.inr (.inr (.inr i))))
    (by rw [Monic,leadingCoeff_taylor];exact r.lower.monicQ)
    (by rw [natDegree_taylor,r.lower.degQ]) (fun i => hy (.inr (.inr (.inr i))))
  refine ⟨⟨t,y (.inl (.inl ())),y (.inl (.inr ())),P,Q,U,W,ht,ht0,
    hy (.inl (.inl ())),hy (.inl (.inr ())),hP,hQ,hU,hW,?_⟩⟩
  specialize hy j
  rw [hj] at hy
  rcases j with (j|j)|((j|j)|(j|j))
  · exact .inl hj
  · exact .inr (.inl hj)
  · right;right;left;exact Triple.marked_coeff ht hP j hy
  · right;right;right;left;exact Triple.marked_coeff ht hQ j hy
  · right;right;right;right;left;exact Triple.marked_coeff ht hU j hy
  right;right;right;right;right;exact Triple.marked_coeff ht hW j hy

end MF01.LastGate.ContactLift.Ends.Twins
