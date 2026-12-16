import NLA.MF01.TwinsLate

/-! The high case is homogeneous. Only its nonzero trace and
nonzero quartic term need a separate chart. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
open CrossLift
variable {F : Type*} [Field F] {a b c d H : F} {P U : F[X]}

structure Early (a b c d : F) : Prop where
  fifth : (four a b c d^10).coeff 5=0
  ninth : (four a b c d^7).coeff 9=0
  tenth : (four a b c d^7).coeff 10≠0
  eleven : (four a b c d^7).coeff 11-8*a*(four a b c d^7).coeff 10=0

lemma stretch (a b c d k : F) (m i : ℕ) :
    (four (a*k) (b*k^2) (c*k^3) (d*k^4)^m).coeff i=
      (four a b c d^m).coeff i*k^i := by
  have he : four (a*k) (b*k^2) (c*k^3) (d*k^4)=(four a b c d).comp (C k*X) := by
    simp only [four,two,map_mul,map_pow,add_comp,mul_comp,pow_comp,C_comp,X_comp,one_comp]
    ring
  rw [he,← pow_comp,comp_C_mul_X_coeff]

lemma Early.scale (h : Early a b c d) (ha : a≠0) :
    Early 1 (b*(a⁻¹)^2) (c*(a⁻¹)^3) (d*(a⁻¹)^4) := by
  rw [← mul_inv_cancel₀ ha]
  constructor
  · rw [stretch,h.fifth,zero_mul]
  · rw [stretch,h.ninth,zero_mul]
  · rw [stretch];exact mul_ne_zero h.tenth (pow_ne_zero _ (inv_ne_zero ha))
  rw [stretch,stretch]
  linear_combination (a⁻¹)^11*h.eleven

variable [CharP F 13]

lemma Read.early (hr : Read P U (four a b c d) H 0) (hh : H≠0)
    (he : (four a b c d^7).coeff 11+4*a*H=0) : Early a b c d := by
  refine ⟨(mul_eq_zero.mp hr.low.symm).resolve_left (neg_ne_zero.mpr two_unit13),
    hr.ninth,?_,?_⟩
  · intro hz;apply hh;rw [hr.high,hz,mul_zero]
  rw [hr.high] at he;linear_combination he

lemma Early.even (h : Early 0 b c d) : c=0 := by
  have hf := h.fifth
  have hn := h.ninth
  rw [central5] at hf
  rw [central9] at hn
  by_contra hc
  have hb := neg_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hc)
  have he : 4*c^2=0 := by
    have hh := (mul_eq_zero.mp hn).resolve_left hc
    rw [hb] at hh
    linear_combination -hh
  have h4 : (4:F)≠0 := by rw [show (4:F)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  exact mul_ne_zero h4 (pow_ne_zero 2 hc) he

lemma tenth_line (a b c : F) :
    (rev3 a b c^7).coeff 10=(2*a*line a b c-2*delta a b^2)*disc a b c := by
  rw [tenth_cubic,line,delta]
  linear_combination (-a^2*b-a*c+b^2)*disc a b c*(Outer.thirteen (R:=F))

lemma Early.cubic (h : Early a b c 0) :
    line a b c=0 ∧ delta a b≠0 ∧ -2*(four a b c 0^7).coeff 10= -4*delta a b^5 := by
  have he : four a b c 0=rev3 a b c := by simp [four,two,rev3]
  have hh := h.tenth
  have h9 := h.ninth
  rw [he,tenth_line] at hh
  rw [he] at h9
  have hd : disc a b c≠0 := fun hz => hh (by rw [hz,mul_zero])
  have hl := (CrossLift.factors h9).resolve_right hd
  refine ⟨hl,?_,?_⟩
  · intro h0;apply hd;rw [← disc_eq,hl,h0];ring
  rw [he,tenth_line,hl,← disc_eq,hl];ring

end MF01.LastGate.ContactLift.Ends.Twins
