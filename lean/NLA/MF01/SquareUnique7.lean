import NLA.MF01.SquareDiff7

/-! At both possible residues, the two adjustable coordinates have
a diagonal, invertible linearization in rows 17 and 18. -/
open IsLocalRing
namespace MF01.Whole7
open JetDifference (First)

set_option maxRecDepth 16000
lemma diag_zero :
    coeffD dx 0 17 % 7=3 ∧ coeffD dy 0 17 % 7=0 ∧
    coeffD dx 0 18 % 7=0 ∧ coeffD dy 0 18 % 7=1 := by decide +kernel

lemma diag_two :
    coeffD dx 2 17 % 7=4 ∧ coeffD dy 2 17 % 7=0 ∧
    coeffD dx 2 18 % 7=0 ∧ coeffD dy 2 18 % 7=6 := by decide +kernel

lemma diagonal {F : Type*} [Field F] [CharP F 7] (j : ℤ) (hj : j=0 ∨ j=2)
    {a b : F} (h1 : coeffD dx j 17*a+coeffD dy j 17*b=0)
    (h2 : coeffD dx j 18*a+coeffD dy j 18*b=0) : a=0 ∧ b=0 := by
  have he : ¬(7:ℤ)∣coeffD dx j 17 ∧ (7:ℤ)∣coeffD dy j 17 ∧
      (7:ℤ)∣coeffD dx j 18 ∧ ¬(7:ℤ)∣coeffD dy j 18 := by
    simp only [Int.dvd_iff_emod_eq_zero]
    rcases hj with rfl|rfl
    · obtain ⟨ha,hb,hc,hd⟩ := diag_zero
      rw [ha,hb,hc,hd];decide
    · obtain ⟨ha,hb,hc,hd⟩ := diag_two
      rw [ha,hb,hc,hd];decide
  have hn (n : ℤ) : (n:F)=0 ↔ (7:ℤ)∣n := by
    exact CharP.intCast_eq_zero_iff F 7 n
  obtain ⟨ha,hb,hc,hd⟩ := he
  rw [(hn _).mpr hb,zero_mul,add_zero] at h1
  rw [(hn _).mpr hc,zero_mul,zero_add] at h2
  exact ⟨(mul_eq_zero.mp h1).resolve_left (mt (hn _).mp ha),
    (mul_eq_zero.mp h2).resolve_left (mt (hn _).mp hd)⟩

variable {R : Type*} [CommRing R] [IsDomain R] [PreValuationRing R]
variable [CharP (ResidueField R) 7]
local notation "π" => residue R

theorem unique_square (I : Ideal R) {z u x y s t : R}
    (hz : π z=0) (hu : π u=0 ∨ π u=2) (hx : π x=0) (hy : π y=0)
    (hs : π s=0) (ht : π t=0) (hp : Zeros (squarePt z u x y))
    (h17 : value (squarePt z u s t) raw.g 17 ∈ I)
    (h18 : value (squarePt z u s t) raw.g 18 ∈ I) :
    x-s ∈ I ∧ y-t ∈ I := by
  obtain ⟨j,hj,huj⟩ : ∃ j : ℤ, (j=0 ∨ j=2) ∧ π u=j := by
    rcases hu with he|he
    · exact ⟨0,.inl rfl,by rw [Int.cast_zero,he]⟩
    · exact ⟨2,.inr rfl,by rw [Int.cast_ofNat,he]⟩
  let p : Bool → R := fun i => if i then x else y
  let q : Bool → R := fun i => if i then s else t
  have he (i : Bool) : π (p i)=π (q i) := by cases i <;> simp [p,q,hx,hy,hs,ht]
  suffices hl : ∀ i, p i-q i ∈ I from ⟨hl true,hl false⟩
  by_contra! hn
  obtain ⟨d,v,hI,_,hd,⟨i,hi⟩,hv⟩ := JetDifference.direction I he hn
  have ha : First d x s (v true) := hv true
  have hb : First d y t (v false) := hv false
  have h1 := (diff_row hz huj hs ht hd ha hb 17).zero_mod hI
    (by rw [hp.2.1,zero_sub];exact I.neg_mem h17)
  have h2 := (diff_row hz huj hs ht hd ha hb 18).zero_mod hI
    (by rw [hp.2.2.1,zero_sub];exact I.neg_mem h18)
  obtain ⟨hv1,hv2⟩ := diagonal j hj h1 h2
  cases i <;> simp [hv1,hv2] at hi

end MF01.Whole7
