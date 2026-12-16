import NLA.MF01.CrossLiftNormalize

/-! A finite Frobenius orbit follows just from the univariate gate
    polynomial. No factorization or size of its splitting field is needed. -/
open Polynomial
namespace MF01.LastGate.CrossLift
open Digits13 Digits13.Form

variable {F : Type*} [Field F]

lemma ev_map (σ : F →+* F) (x y z : F) (p : Form) :
    σ (ev x y z p)=ev (σ x) (σ y) (σ z) p := by
  induction p <;> simp_all [ev]

lemma ev_row_zero (x y : F) (l : List ℕ) :
    ev x y 0 (row l)=ev x 0 0 (row l) := by
  induction l with
  | nil => simp [row]
  | cons a l ih =>
    cases l with
    | nil => simp [row,ev]
    | cons b l =>
      rw [row,ev_add,ev_add,ev_mul,ev_mul,ev_X₁,ev_X₁,ih]
      simp [ev]

noncomputable def univariate (F : Type*) [Field F] : Form → F[X]
  | .mono a i j k => C (a:F)*(X^i*C (0:F)^j*C (0:F)^k)
  | .plus p q => univariate F p+univariate F q
  | .times p q => univariate F p*univariate F q

lemma eval_uni (x : F) (p : Form) : eval x (univariate F p)=ev x 0 0 p := by
  induction p <;> simp_all [univariate,ev]

variable [CharP F 13]
local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

lemma gate_ne : univariate F Simple.gate≠0 := by
  intro h
  have he := eval_uni (0:F) Simple.gate
  rw [h,eval_zero,Simple.gate,table,row,ev_add,ev_mul,ev_X₁,zero_mul,add_zero] at he
  have h5 : ((5:ℕ):F)≠0 :=
    fun hz => (by decide : ¬13∣5) ((CharP.cast_eq_zero_iff F 13 _).mp hz)
  apply h5
  simpa [ev] using he.symm

lemma periodic {x y : F} (h : Simple.Points x y) :
    ∃ n : ℕ, 0<n ∧ iterateFrobenius F 13 n x=x := by
  let S := {t : F | (univariate F Simple.gate).IsRoot t}
  have hs : S.Finite := finite_setOfPred_isRoot gate_ne
  let : Finite S := hs
  have hx : ev x 0 0 Simple.gate=0 := by
    have he := h.equation
    rw [Simple.gate,table,ev_row_zero] at he
    exact he
  have hu (i : ℕ) : iterateFrobenius F 13 i x ∈ S := by
    have he := congrArg (iterateFrobenius F 13 i) hx
    rw [ev_map,map_zero] at he
    exact IsRoot.def.mpr ((eval_uni _ _).trans he)
  obtain ⟨m,n,hmn,hk⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨_,hu i⟩ : S))
  have he : iterateFrobenius F 13 m x=iterateFrobenius F 13 n x := congrArg Subtype.val hk
  have step {i j : ℕ} (hij : i<j)
      (he : iterateFrobenius F 13 i x=iterateFrobenius F 13 j x) :
      ∃ n : ℕ, 0<n ∧ iterateFrobenius F 13 n x=x := by
    refine ⟨j-i,by omega,(iterateFrobenius F 13 i).injective ?_⟩
    rw [← iterateFrobenius_add_apply,Nat.add_sub_of_le hij.le,he]
  rcases lt_or_gt_of_ne hmn with hm|hn
  · exact step hm he
  exact step hn he.symm

lemma periodic_square {x z : F} (h : Simple.Points x (z^2)) :
    ∃ n : ℕ, 0<n ∧ iterateFrobenius F 13 n x=x ∧ iterateFrobenius F 13 n z=z := by
  obtain ⟨n,hn,hx⟩ := periodic h
  have he := h.shape
  rw [Simple.curve,table,ev_row_zero] at he
  have hh := congrArg (iterateFrobenius F 13 n) he
  rw [map_pow,ev_map,hx,map_zero,← he] at hh
  refine ⟨n+n,by omega,by rw [iterateFrobenius_add_apply,hx,hx],?_⟩
  rw [iterateFrobenius_add_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with ha|ha
  · rw [ha,ha]
  rw [ha,map_neg,ha,neg_neg]

end MF01.LastGate.CrossLift
