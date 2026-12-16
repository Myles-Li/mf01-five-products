import NLA.MF01.TwinsLateBoth

/-! Equality of the thirteenth powers is equality of the displacements.
One pair of zero tests handles the two orientations, including zero roots. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

variable {u v l k r i e : F} [CharP F 13]

lemma three_live : (3:F)≠0 := by
    exact_mod_cast (show ((3:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣3) ((CharP.cast_eq_zero_iff _ 13 3).mp hz))

lemma displacement_zero (he : l^13+r^13+20*e=0) : e=0 ↔ l+r=0 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have ht : (20:F)≠0 := by
    exact_mod_cast (show ((20:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣20) ((CharP.cast_eq_zero_iff _ 13 20).mp hz))
  rw [← add_pow_char] at he
  constructor
  · intro hz
    rw [hz,mul_zero,add_zero] at he
    by_contra hn
    exact pow_ne_zero 13 hn he
  intro hz
  rw [hz,zero_pow (by decide : (13:ℕ)≠0),zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left ht

lemma LateRoot.right_zero (h : LateRoot P U i k 0 r) (hk : k*r=0) :
    i=0 ↔ k=0 ∧ r=0 := by
  rw [h.fifth,mul_zero,zero_mul,sub_zero]
  constructor
  · intro he
    have hd : r=k := by
      by_contra hn
      exact mul_ne_zero three_live (pow_ne_zero _ (sub_ne_zero.mpr hn)) he
    rw [hd] at hk ⊢
    have hz : k=0 := (mul_eq_zero.mp hk).elim id id
    exact ⟨hz,hz⟩
  rintro ⟨rfl,rfl⟩;ring

lemma LateRoot.square_fifth (h : LateRoot P U i u v 0) :
    i= -2*u*(v-6*u^2)*(v+3*u^2) := by
  rw [h.fifth];linear_combination -3*u^5*(Outer.thirteen (R:=F))

def QuietShape (u v l : F) : Prop :=
  (l≠0 ∧ v=0 ∧ u=l) ∨
  (l=0 ∧ v≠0 ∧ (u=0 ∨ v=6*u^2 ∨ v= -3*u^2))

lemma LateRoot.quiet_shape (h : LateRoot P U 0 u v l) (hs : Side 12 P U 0 0)
    (hn : P≠X^8) : QuietShape u v l := by
  by_cases hv : v=0
  · have he := h.fifth
    rw [hv,mul_zero,zero_mul,sub_zero] at he
    have hu : u=l := by
      by_contra hne
      exact mul_ne_zero three_live (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hne))) he.symm
    refine .inl ⟨?_,hv,hu⟩
    intro hl
    apply hn
    apply Read.one hs
    simpa [lateInput,two,hu,hl,hv] using h.read
  have hl := (mul_eq_zero.mp h.thin).resolve_left hv
  subst l
  refine .inr ⟨rfl,hv,?_⟩
  rcases mul_eq_zero.mp h.square_fifth.symm with ha|hb
  · rcases mul_eq_zero.mp ha with ht|ht
    · exact .inl ((mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr two_unit13))
    exact .inr (.inl (sub_eq_zero.mp ht))
  exact .inr (.inr (by linear_combination hb))

lemma equal_shift {Q W : F[X]} (a : LateRoot P U (-i) u v l) (b : LateRoot Q W i k 0 r)
    (hk : k*r=0) (he : l+r=0) (hl : l≠0) :
    v=0 ∧ k=0 ∧ r= -l ∧ (l-u)^5=l^5 := by
  have hr : r= -l := by linear_combination he
  have hv := (mul_eq_zero.mp a.thin).resolve_right hl
  have hk' := (mul_eq_zero.mp hk).resolve_right (hr.trans_ne (neg_ne_zero.mpr hl))
  refine ⟨hv,hk',hr,?_⟩
  apply mul_left_cancel₀ three_live
  have ha := a.fifth
  have hb := b.fifth
  rw [hv] at ha
  rw [hr,hk'] at hb
  linear_combination -ha-hb

end MF01.LastGate.ContactLift.Ends.Twins
