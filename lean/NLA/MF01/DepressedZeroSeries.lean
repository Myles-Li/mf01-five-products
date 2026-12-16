import NLA.MF01.DepressedZeroTail
import NLA.MF01.DepressedSeries

/-! All coefficients are homogeneous when b,c have weights 2 and 3.
    Normalize by s=d/b²+3; do not adjoin a square root of b. -/
open Polynomial
namespace MF01.LastGate.Depressed.Zero
variable {F : Type*} [Field F] {T Y A G : F[X]} {b c s θ lam : F}

structure Initial (Y : F[X]) (b c s : F) : Prop where
  balance : c^2=b^3*(-2-4*s+4*s^2)
  start : Y.coeff 0=1
  next : Y.coeff 1=0
  s2 : (Y^2).coeff 2=b
  s3 : (Y^2).coeff 3=c
  s4 : (Y^2).coeff 4=b^2*(s-3)
  s5 : (Y^2).coeff 5=b*c*(-6-2*s)
  s6 : (Y^2).coeff 6=b^3*(6+s+s^2)
  rest : ∀ i : ℕ, 6 < i → i ≤ 20 → (Y^2).coeff i=0

variable [CharP F 13]

lemma initial (h : Data T Y A G θ lam) (ht : θ≠0) (hg : G.coeff 0=0) :
    ∃ s : F, T.coeff 2≠0 ∧ Initial (T^7) (T.coeff 2) (T.coeff 3) s := by
  have r := h.zero_relations ht hg
  have hb := b_nonzero h ht r
  have hc := c_nonzero h ht r hb
  obtain ⟨s,hq,hd,he,hf⟩ := scale r hb hc
  have hh : Centered T := ⟨h.u,h.next,h.deg⟩
  obtain ⟨h0,h1,-⟩ := hh.pow_low (by decide : 4≤7)
  obtain ⟨R,hr⟩ := frob_start h.u
  rw [h.next,zero_pow (by decide),map_zero,zero_mul,add_zero] at hr
  have hp : X^26∣(T^7)^2-T := by
    refine ⟨R*T,?_⟩
    rw [← pow_mul,show 7*2=13+1 by decide,pow_succ,hr]
    ring
  have hs (i : ℕ) (hi : i<26) := coeff_dvd_sub hp hi
  exact ⟨s,hb,hq,h0,h1,hs 2 (by decide),hs 3 (by decide),
    (hs 4 (by decide)).trans hd,(hs 5 (by decide)).trans he,(hs 6 (by decide)).trans hf,
    fun i hi hu => (hs i (by omega)).trans (coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt hi))⟩

end MF01.LastGate.Depressed.Zero
