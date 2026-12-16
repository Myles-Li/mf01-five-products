import NLA.MF01.SepTail
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.Reduced

open Polynomial MF01.Hermite19
namespace MF01.Terms19.Packed.Sep

variable {F : Type*} [Field F] [CharP F 19]

lemma repeated_root (a y r : F)
    (hd : a^2*y^2 - 4*y^3 - 4*a^3*r - 27*r^2 + 18*a*y*r = 0) :
    ∃ u c : F, a = -u-2*c ∧ y = 2*c*u+c^2 ∧ r = -u*c^2 := by
  have h2 : (2:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 2 (by decide))
  have h3 : (3:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 3 (by decide))
  by_cases h : a^2-3*y = 0
  · have hsq : (27*r-a^3)^2 = 0 := by
      linear_combination -27*hd + (a^4+3*a^2*y+36*y^2-162*a*r)*h
    have hr : 27*r-a^3 = 0 := by simpa using hsq
    refine ⟨-a/3,-a/3,?_,?_,?_⟩
    · field_simp
      ring
    · field_simp
      linear_combination -3*h
    · field_simp
      linear_combination hr
  let m := 2*(a^2-3*y)
  let n := 9*r-a*y
  have hm : m ≠ 0 := mul_ne_zero h2 h
  have hy : 3*n^2 + 2*a*n*m + y*m^2 = 0 := by
    dsimp [m,n]
    linear_combination -9*hd
  have hr : 2*n^3 + a*n^2*m - r*m^3 = 0 := by
    dsimp [m,n]
    linear_combination (2*a^3-54*r)*hd
  refine ⟨-a-2*(n/m),n/m,by ring,?_,?_⟩
  · field_simp
    linear_combination hy
  · field_simp
    linear_combination -hr

def quintic (u c : F) := 9*c^5 + 3*u*c^4 + 16*u^2*c^3 + 9*u^3*c^2 + 13*u^4*c + 18*u^5

variable (x : Point F) (u c : F)

set_option maxHeartbeats 3000000 in
lemma delta_explicit (hy : x.y = -u-2*c) (hz : x.z = 2*c*u+c^2) (hw : x.w = -u*c^2)
    (ha : x.a = 0) (hb : x.b = 0) : read x delta = u^19 := by
  have hn : (19:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 19
  calc
    _ = u^19 - 19*(1*u^19*c^0 +
        36*u^18*c^1 +
        648*u^17*c^2 +
        7344*u^16*c^3 +
        58752*u^15*c^4 +
        352512*u^14*c^5 +
        1645056*u^13*c^6 +
        6110208*u^12*c^7 +
        18330624*u^11*c^8 +
        44808344*u^10*c^9 +
        89617656*u^9*c^10 +
        146649102*u^8*c^11 +
        195533737*u^7*c^12 +
        210574494*u^6*c^13 +
        180490914*u^5*c^14 +
        120326074*u^4*c^15 +
        60162565*u^3*c^16 +
        21233744*u^2*c^17 +
        4718598*u^1*c^18 +
        496694*u^0*c^19) := by
      norm_num [delta,read,mon,hy,hz,hw,ha,hb]
      ring
    _ = _ := by rw [hn,zero_mul,sub_zero]

lemma quintic_explicit (hy : x.y = -u-2*c) (hz : x.z = 2*c*u+c^2) (hw : x.w = -u*c^2)
    (ha : x.a = 0) : read x CertB.f9 = c^4 * quintic u c := by
  have hn : (19:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 19
  calc
    _ = c^4 * quintic u c - 19*(8*u^5*c^4 +
        33*u^4*c^5 +
        51*u^3*c^6 +
        32*u^2*c^7 +
        7*u^1*c^8 +
        1*u^0*c^9) := by
      norm_num [CertB.f9,read,mon,hy,hz,hw,ha,quintic]
      ring
    _ = _ := by rw [hn,zero_mul,sub_zero]

theorem factor {τ : F} {S B L E : F[X]} (hτ : τ ≠ 0)
    (h : Six (sep x (τ^19)) S B L E) :
    x.b = 0 ∧ ∃ c : F, quartic x = X*(X-C τ)*(X-C c)^2 ∧
      (c = 0 ∨ quintic τ c = 0) := by
  obtain ⟨_,hb,ha,hdisc⟩ := classified x h (pow_ne_zero 19 hτ)
  obtain ⟨u,c,hy,hz,hw⟩ := repeated_root x.y x.z x.w hdisc
  have hu : u^19 = τ^19 :=
    (delta_explicit x u c hy hz hw ha hb).symm.trans (delta_eq x _ (root_free h))
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have heu : u = τ := frobenius_inj F 19 hu
  subst u
  refine ⟨hb,c,?_,?_⟩
  · simp only [quartic,hy,hz,hw,ha,map_zero,map_sub,map_mul,map_neg,map_add,map_pow,map_ofNat]
    ring
  · have he := (front_rows x _ (root_free h)).1
    rw [quintic_explicit x τ c hy hz hw ha] at he
    simpa using he

end MF01.Terms19.Packed.Sep
