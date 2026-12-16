import NLA.MF01.Fourth19

open Polynomial IsLocalRing
namespace MF01.Cubic19
open Hermite19 Truncated19

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

variable {u v w s g d t0 t1 t2 t3 t4 t5 t x y z : V} {A S B L E : V[X]}

lemma Layer.square_dvd (l : Layer u v w s g d t0 t1 t2 t3 t4 t5)
    (hu : π u=0) (hv : π v=0) (hw : π w=0)
    (h : Six (specialP A u v w s g) S B L E) :
    C d ∣ S-approxS u v w s := by
  have n5 : IsUnit (5:V) := by
    apply unit_of_residue
    rw [map_ofNat]
    exact_mod_cast (cast19_ne (F:=ResidueField V) 5 (by decide))
  have n55 : IsUnit (55:V) := by
    apply unit_of_residue
    rw [map_ofNat]
    exact_mod_cast (cast19_ne (F:=ResidueField V) 55 (by decide))
  obtain ⟨t6,k6,_⟩ := extra n5 l.p0 l.p1 l.p2 (combo10 u v w)
    (by simp [hu,hv,hw]) (by simp [hu,hv]) (by simp [hu])
  obtain ⟨t7,k7,_⟩ := extra n55 l.p0 l.p1 l.p2 (combo11 u v w)
    (by simp [hu,hv,hw]) (by simp [hu,hv,hw]) (by simp [hu,hv])
  obtain ⟨t8,k8,_⟩ := extra n55 l.p0 l.p1 l.p2 (combo12 u v w)
    (by simp [hu,hv,hw]) (by simp [hu,hv,hw]) (by simp [hu,hv,hw])
  obtain ⟨hd,ht⟩ := approxS_top u v w s
  exact h.square_divisible (two_unit V) hd ht (err_eq l.p0 l.p1 l.p2 l.p3 l.p4 l.p5 k6 k7 k8)

lemma Layer.low_small (l : Layer u v w s g d t0 t1 t2 t3 t4 t5)
    (hu : π u=0) (hv : π v=0) (hw : π w=0) (hs : π s=0)
    (h : Six (specialP A u v w s g) S B L E) (hp : π t=0)
    (hx : u=t*x) (hy : v=t^2*y) (hz : w=t^3*z) :
    ∃ q, low u v w s = t^6*q ∧ π q=0 := by
  have ht := l.divides hx hy hz
  have test (a : V) (ha : a ∣ t^7) (hb : a ∣ s*t^6) : a ∣ low u v w s := by
    have had : a ∣ d := ha.trans ((pow_dvd_pow _ (by decide : 7 ≤ 9)).trans ht)
    have hd := (map_dvd C had).trans (l.square_dvd hu hv hw h)
    apply fourth_divisible (two_unit V) h.degB h.topB h.degJ hd _ (hb.trans (l.right_small ht))
    rw [hx,hy,hz]
    exact (map_dvd C ha).trans (scaled_front t x y z)
  rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total
    (t^7) (s*t^6) with he|he
  · obtain ⟨k,hk⟩ := test _ (dvd_refl _) he
    exact ⟨t*k,by rw [hk];ring,by simp [hp]⟩
  · obtain ⟨k,hk⟩ := test _ he (dvd_refl _)
    exact ⟨s*k,by rw [hk];ring,by simp [hs]⟩

omit [CharP (ResidueField V) 19] in
lemma low_initial (hs : π s=0) (ht : t ≠ 0) (hp : π t=0)
    (hx : u=t*x) (hy : v=t^2*y) (hz : w=t^3*z)
    (h : ∃ q, low u v w s=t^6*q ∧ π q=0) : π (f4 x y z)=0 := by
  obtain ⟨q,hq,_⟩ := h
  rw [low,hx,hy,hz,f4_wt,f5_wt,f6_wt] at hq
  have he : f4 x y z*(back s).coeff 0 + t*f5 x y z*(back s).coeff 1 +
      t^2*f6 x y z*(back s).coeff 2 = t^2*q := by
    apply mul_left_cancel₀ (pow_ne_zero 4 ht)
    linear_combination hq
  have hh := congrArg π he
  obtain ⟨e0,_,_⟩ := back_residues π hs
  simpa [hp,e0] using hh

end MF01.Cubic19
