import NLA.MF01.TwinsCubicScale

/-! Transfer the middle residual cubic to the true shifted octic.
Keep the thirteenth power of the translation as a separate term. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a s t k : V} {P U : V[X]} {x y v u : ResidueField V}
variable {m n : V}

lemma Chart.Layer.left_four (l : Chart.Layer z I Z w) (hx : I.coeff 0=z.t^2*m)
    (hy : I.coeff 1=z.t*n) : z.t∣(uncorrected z.P z.U m n (I.coeff 2)).coeff 4 := by
  let M := Ideal.span ({z.t} : Set V)
  let φ := Ideal.Quotient.mk M
  have ht : φ z.t=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
  obtain ⟨A,hA,ha⟩ := zoom_mod (m:=2) ht (by decide) z.fitP
    (by rw [unshift_mod φ ht z.fitQ,eval_pow,eval_sub,eval_X,eval_one];ring) z.product
  have he' : c.B-r.lower.P*r.lower.Q=C (z.t^5)*(C z.b*r.lower.K) := by
    simp only [r.lower.product,z.lower,map_mul];ring
  obtain ⟨D,hD,hd⟩ := zoom_mod (m:=1) ht (by decide) z.fitU
    (by rw [unshift_mod φ ht z.fitW,eval_pow,eval_sub,eval_X,eval_one];ring) he'
  have he : Window 12 z.t c.S c.B I Z A D := by
    refine ⟨z.live,hA,hD,?_⟩
    rw [← l.quotient,← z.gap_eq,sub_sub_cancel]
    exact c.left
  have h4 := he.row_mod ht hx hy 2 (by decide) (by decide)
  rw [ha,hd] at h4
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=M)).mp
  have hh : (z.U*mainThree m n (I.coeff 2)).coeff 4=
      z.U.coeff 4*m+z.U.coeff 3*n+z.U.coeff 2*I.coeff 2 := by
    simp only [mainThree,mul_add,← mul_assoc z.U (C n),← mul_assoc z.U (C (I.coeff 2)),
      coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_X_pow _ 2 2]
  simp only [uncorrected,coeff_sub,hh,map_sub,map_add,map_mul,← coeff_map,Polynomial.map_pow]
  apply sub_eq_zero.mpr
  simpa only [coeff_map] using h4

lemma ShiftPair.first (h : ShiftPair z a P U) :
    P.coeff 5=2*(z.U.coeff 1-2*a*z.U.coeff 2+8*a^3) := by
  have he : z.U=pack 5 z.U.coeff := by
    ext i
    rw [coeff_pack]
    split
    · rfl
    rw [coeff_eq_zero_of_natDegree_lt (z.fitU.degree.trans_lt (by omega : 4 < i))]
  rw [← h.lower_rows.1,h.quartic,congrArg (taylor (-a)) he]
  simp only [pack,Finset.sum_range_succ,Finset.sum_range_zero,map_add,map_zero,taylor_mul,
    taylor_C,taylor_pow,taylor_X,coeff_add,coeff_C_mul,coeff_X_add_C_pow,h.shiftU,z.fitU.top]
  norm_num [Nat.choose]
  ring

lemma ShiftPair.middle (h : ShiftPair z a P U) (m n i : V) :
    let R := uncorrected z.P z.U m n i
    let L := z.U.coeff 2
    let N := (P^2).coeff 9-429*a^4*(P^2).coeff 13+
        (13*a^5)*(-336*(z.P^2).coeff 14+32197*a^2)
    4*(R.coeff 3-a^13)=8*(P.coeff 0*P.coeff 3+P.coeff 2*P.coeff 1)-
      2*i*P.coeff 5+(12*a^2-2*L)*oddResponse z.P z.U+
      16*a*R.coeff 4+(4*L-64*a^2)*R.coeff 5+(224*a^3-24*a*L)*R.coeff 6-
      140*a^4*(z.P^2).coeff 7-4*a^6*N := by
  have hh : (P^2).coeff 3=2*P.coeff 0*P.coeff 3+2*P.coeff 1*P.coeff 2 := by
    simp only [sq P,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub];ring
  have h3 : (z.U*mainThree m n i).coeff 3=z.U.coeff 3*m+z.U.coeff 2*n+z.U.coeff 1*i := by
    simp only [mainThree,mul_add,← mul_assoc z.U (C n),← mul_assoc z.U (C i),
      coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_X_pow _ 2 1]
  have h4 : (z.U*mainThree m n i).coeff 4=m+z.U.coeff 3*n+z.U.coeff 2*i := by
    simp only [mainThree,mul_add,← mul_assoc z.U (C n),← mul_assoc z.U (C i),
      coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_X_pow _ 2 2,z.fitU.top,one_mul]
  obtain ⟨h5,h6⟩ := main_rows m n i z.fitU.degree z.fitU.top
  have ht := h.band.frobenius.1
  rw [hh] at ht
  simp only [uncorrected,coeff_sub,h3,h4,h5,h6,h.first,oddResponse,h.shiftU]
  linear_combination -4*ht

end MF01.LastGate.ContactLift.Ends.Twins
