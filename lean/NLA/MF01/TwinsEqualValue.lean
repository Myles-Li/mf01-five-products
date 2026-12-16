import NLA.MF01.TwinsEqualCubics

/-! The right value of the divided quotient lies in the ideal generated
by the original scale. A residue-field zero alone would not suffice here. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}
variable {m p q : V}
variable {b : ResidueField V} {L : V[X]}


lemma EqualFifth.value (a : EqualFifth z I s P U b L) (l : Chart.Layer z I Z w) :
    z.t∣(taylor 1 L).coeff 0 := by
  let M := Ideal.span ({z.t} : Set V)
  let φ := Ideal.Quotient.mk M
  have ht : φ z.t=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have hs := congrArg (taylor (1:V)) z.product
  rw [map_sub,taylor_mul,mul_comm (taylor 1 r.upper.P),taylor_mul,taylor_C] at hs
  obtain ⟨A,hA,ha⟩ := zoom_mod (m:=2) ht (by decide) z.fitQ
    (by rw [map_taylor,map_one,fit_mod φ ht z.fitP,taylor_pow,taylor_X,map_one];simp) hs
  have he : c.B-r.lower.P*r.lower.Q=C (z.t^5)*(C z.b*r.lower.K) := by
    simp only [r.lower.product,z.lower,map_mul];ring
  have hb := congrArg (taylor (1:V)) he
  rw [map_sub,taylor_mul,mul_comm (taylor 1 r.lower.P),taylor_mul,taylor_C] at hb
  obtain ⟨D,hD,hd⟩ := zoom_mod (m:=1) ht (by decide) z.fitW
    (by rw [map_taylor,map_one,fit_mod φ ht z.fitU,taylor_pow,taylor_X,map_one];simp) hb
  have he : Window 14 z.t (taylor 1 c.S) (taylor 1 c.B)
      (taylor 1 I) (taylor 1 Z+C w) A D := by
    refine ⟨z.live,hA,hD,?_⟩
    have ht : c.P-C c.θ=c.S^2-C (z.t^10)*(c.B*I+C (z.t^3)*(Z+C w)) := by
      rw [mul_add (C (z.t^3)),← add_assoc,← l.quotient,mul_add (C (z.t^10)),
        ← sub_sub,← z.gap_eq,sub_sub_cancel,l.endpoint]
      simp only [map_mul,map_pow];ring
    have hh := Local.shift.mp c.right
    rw [ht,map_sub,taylor_pow,taylor_mul,taylor_C,map_add,taylor_mul,taylor_mul,
      taylor_C,map_add,taylor_C] at hh
    exact hh
  have hx : (taylor 1 I).coeff 0=z.t^2*(taylor 1 L).coeff 0 := by
    rw [a.divide,taylor_mul,taylor_C,coeff_C_mul]
  have hy : (taylor 1 I).coeff 1=z.t*(z.t*(taylor 1 L).coeff 1) := by
    rw [a.divide,taylor_mul,taylor_C,coeff_C_mul,pow_two,mul_assoc]
  have h4 := he.row_mod ht hx hy 2 (by decide) (by decide)
  have hf : z.t∣(z.Q^2).coeff 4 := by
    rw [a.octic.sq_coeff]
    exact dvd_mul_of_dvd_right (a.bound.trans (pow_dvd_pow _ (by decide))) _
  have hz : φ ((z.Q^2).coeff 4)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hf)
  have hi : φ ((taylor 1 I).coeff 2)=0 := by
    rw [a.divide,taylor_mul,taylor_C,coeff_C_mul,map_mul,map_pow,ht];ring
  rw [ha,hd,← Polynomial.map_pow,coeff_map,hz,coeff_map _ 4,z.fitW.top,map_one,
    one_mul,map_mul φ z.t,ht,zero_mul,mul_zero,add_zero,hi,mul_zero,add_zero] at h4
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h4.symm)

end MF01.LastGate.ContactLift.Ends.Twins
