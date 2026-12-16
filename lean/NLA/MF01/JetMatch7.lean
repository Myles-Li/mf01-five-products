import NLA.MF01.SquareUnique7
import NLA.MF01.JetRow7_19

/-! Compare the true solution to the approximate square in a quotient.
The two equations determining the approximation vanish modulo Z^23. -/
open IsLocalRing
namespace MF01.Whole7.Jet
variable {R S : Type*} [CommRing R] [CommRing S]

lemma map_pt (φ : R →+* S) (z u : R) (f : Terms) :
    φ (eval (pt z u) f) = eval (pt (φ z) (φ u)) f := by
  rw [← eval_send]
  simp only [send,pt,map_one]

lemma map_sq (φ : R →+* S) (z u x y : R) :
    send φ (squarePt z u x y) = squarePt (φ z) (φ u) (φ x) (φ y) := by
  simp only [send,squarePt,map_add,map_mul,map_pow,map_one,map_ofNat]

lemma eval_zero (u : R) (f : Terms) :
    eval (pt 0 u) f = eval (pt 0 u) (f.filter (fun t => t.1.w == 0)) := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.1.w=0
    · simp only [List.filter_cons,beq_iff_eq,h,if_true,eval,ih]
    · simp only [List.filter_cons,beq_iff_eq,if_neg h,eval,val,pt,zero_pow h,mul_zero,
        zero_mul,zero_add]
      exact ih

set_option maxRecDepth 14000
lemma third_zero (u : R) : third 0 u=2*u := by
  rw [third,eval_zero,show (powers 1 0).filter (fun t => t.1.w == 0)=
    [(⟨1,1,0,0,0⟩,2)] by decide +kernel]
  simp [eval,val,pt,mul_comm]

lemma fourth_zero (u : R) : fourth 0 u=1 := by
  rw [fourth,eval_zero,show (powers 0 1).filter (fun t => t.1.w == 0)=
    [(⟨0,2,0,0,0⟩,1)] by decide +kernel]
  simp [eval,val,pt]

lemma mk_pt (I : Ideal R) (z u : R) :
    send (Ideal.Quotient.mk I)
      (squarePt (scale*z) u (third z u-2*u) (fourth z u-1)) =
    let w := Ideal.Quotient.mk I z
    let v := Ideal.Quotient.mk I u
    ⟨scale*w,2*v,v^2+2,third w v,fourth w v⟩ := by
  simp only [squarePt,send,add_sub_cancel,map_add,map_mul,map_pow,
    map_intCast,map_ofNat,third,fourth,map_pt]

variable [IsDomain R] [PreValuationRing R] [CharP (ResidueField R) 7]
local notation "π" => residue R

theorem matching (I : Ideal R) {z u x y : R}
    (hz : π z=0) (hu : π u=0 ∨ π u=2) (hx : π x=0) (hy : π y=0)
    (hp : Zeros (squarePt (scale*z) u x y))
    (hw : (Ideal.Quotient.mk I z)^23=0) :
    let φ := Ideal.Quotient.mk I
    2*φ u+φ x=third (φ z) (φ u) ∧ 1+φ y=fourth (φ z) (φ u) := by
  let s := third z u-2*u
  let t := fourth z u-1
  have hs : π s=0 := by
    rw [show s=third z u-2*u from rfl,map_sub,third,map_pt,hz,map_mul,map_ofNat]
    exact sub_eq_zero.mpr (third_zero _)
  have ht : π t=0 := by
    rw [show t=fourth z u-1 from rfl,map_sub,fourth,map_pt,hz,map_one]
    exact sub_eq_zero.mpr (fourth_zero _)
  have h17 : value (squarePt (scale*z) u s t) raw.g 17 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,← value_send]
    unfold s t
    rw [mk_pt,at_17 _ hw]
    rfl
  have h18 : value (squarePt (scale*z) u s t) raw.g 18 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,← value_send]
    unfold s t
    rw [mk_pt,at_18 _ hw]
    rfl
  obtain ⟨he,hf⟩ := unique_square I (by rw [map_mul,hz,mul_zero]) hu hx hy hs ht hp h17 h18
  dsimp only
  rw [Ideal.Quotient.eq.mpr he,Ideal.Quotient.eq.mpr hf]
  unfold s t
  simp only [map_sub,map_mul,map_ofNat,map_one,third,fourth,map_pt,add_sub_cancel,and_self]

end MF01.Whole7.Jet
