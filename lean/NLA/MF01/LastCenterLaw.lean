import NLA.MF01.LastThree
import NLA.MF01.DepressedEntry

open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]

structure Relations (b c d e f θ g : F) : Prop where
  line₁ : balance b c d e f θ g=0
  line₂ : moment b c d e f θ g=0
  nine : ninthC b c d e f=0

namespace Centered
variable {U W A G : F[X]} {θ : F} (h : Centered U)
include h

lemma driving_quad (hf : ContactFlow U W A (C θ+G*X)) :
    relative U W=X^18*quadFlow (U.coeff 2) θ (G.coeff 0) ∧
    W*quadFlow (U.coeff 2) θ (G.coeff 0)=driving U (C θ+G*X) := by
  obtain ⟨Q,he,hq⟩ := hf.exists_driver
  have hd := driver_lim (n:=2) he (relative_six h.degree hf.deg)
  obtain ⟨h0,h1,h2⟩ := hf.first_three hq
  simp only [h.second,coeff_add,coeff_mul_X_zero,coeff_C,if_neg (by decide : 1≠0),
    coeff_mul_X,zero_add,add_zero,mul_zero,zero_mul,zero_pow (by decide : 2≠0),sub_zero] at h0 h1 h2
  have hx : Q=quadFlow (U.coeff 2) θ (G.coeff 0) := by
    ext i
    rw [quadFlow,coeff_add,coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C]
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ 2< i := by omega
    rcases hi with rfl|rfl|rfl|hi
    · simpa using h0
    · simpa using h1
    · simpa using h2
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),add_zero,add_zero]
  rw [← hx]
  exact ⟨he,hq⟩

lemma line_read (hf : ContactFlow U W A (C θ+G*X)) (hw : X^13∣W-U^7)
    (hg : (G*U^3).coeff 5=0) :
    lowRead U (quadFlow (U.coeff 2) θ (G.coeff 0)) 6=θ*(U^3).coeff 6 := by
  let Q := quadFlow (U.coeff 2) θ (G.coeff 0)
  let Z := C θ+G*X
  obtain ⟨V,hv⟩ := unit_thirteen h.start
  obtain ⟨R,hr⟩ := hw
  have he : W*Q=driving U Z := (h.driving_quad hf).2
  have hp : X^13 ∣ W*Q*U^11-Q*U^5 := by
    refine ⟨R*Q*U^11+V*Q*U^5,?_⟩
    linear_combination Q*U^11*hr+Q*U^5*hv
  have hd : X^13∣Z*U^12*U^4-Z*U^3 := by
    refine ⟨Z*U^3*V,?_⟩
    linear_combination Z*U^3*hv
  have hI (i : ℕ) (hi : i<7) : (Q*U^5).coeff i=(6+i:F)*(Z*U^12).coeff i := by
    rw [← coeff_dvd_sub hp (by omega : i<13),integral_read he]
  change lowRead U Q 6=_
  rw [read_coeff_low hI (by decide : 6<7),coeff_dvd_sub hd (by decide : 6<13)]
  unfold Z
  rw [add_mul,mul_right_comm G X,coeff_add,coeff_C_mul,coeff_mul_X,hg,add_zero]

theorem relations (hf : ContactFlow U W A (C θ+G*X)) (hw : X^13∣W-U^7)
    (hg : (G*U^3).coeff 5=0) (hn : (U^10).coeff 9=0) :
    Relations (U.coeff 2) (U.coeff 3) (U.coeff 4) (U.coeff 5) (U.coeff 6) θ (G.coeff 0) := by
  refine ⟨?_,?_,h.at9.symm.trans hn⟩
  · rw [← h.at6,h.line_read hf hw hg,sub_self]
  rw [← h.at7]
  exact gaps (h.driving_quad hf).1 0

end Centered

theorem Depressed.Data.relations {U W A G : F[X]} {θ lam : F} (h : Depressed.Data U W A G θ lam) :
    Relations (U.coeff 2) (U.coeff 3) (U.coeff 4) (U.coeff 5) (U.coeff 6) θ (G.coeff 0) :=
  Centered.relations ⟨h.u,h.next,h.deg⟩ h.flow h.small h.quotient h.ninth

end MF01.LastGate
