import NLA.MF01.TwinsBandPivot

/-! Use the true shift which kills the next-to-leading coefficient of
the octic. It kills the corresponding coefficient of the quartic too. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]
section
variable {f : R[X]} {n : ℕ}
lemma shift_top_row (a : R) (h : f.natDegree ≤ n) :
    (taylor a f).coeff n = f.coeff n := by
  rcases h.eq_or_lt with h|h
  · rw [← h,coeff_taylor_natDegree,coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt h,coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_taylor]
      exact h)]

lemma shift_subtop_row (a : R) (h : f.natDegree ≤ n+1) :
    (taylor a f).coeff n = f.coeff n + (n+1:R) * a * f.coeff (n+1) := by
  have hd : (hasseDeriv n f).natDegree ≤ 1 := (natDegree_hasseDeriv_le f n).trans (by omega)
  have hp : hasseDeriv n f = C ((hasseDeriv n f).coeff 0) +
      C ((hasseDeriv n f).coeff 1) * X := by
    ext i
    rw [coeff_add,coeff_C,coeff_C_mul_X]
    by_cases hi : i ≤ 1
    · have : i=0 ∨ i=1 := by omega
      rcases this with rfl|rfl <;> simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),if_neg (by omega),if_neg (by omega),add_zero]
  rw [taylor_coeff,hp,eval_add,eval_mul,eval_C,eval_C,eval_X,hasseDeriv_coeff,hasseDeriv_coeff,
    zero_add,Nat.choose_self,Nat.cast_one,one_mul,show 1+n = n+1 by omega,Nat.choose_succ_self_right,
    Nat.cast_add,Nat.cast_one]
  ring

end

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a : V} {P U : V[X]}

structure ShiftPair (z : Chart r) (a : V) (P U : V[X]) : Prop where
  small : π a=0
  octic : P=taylor (-a) z.P
  quartic : U=taylor (-a) z.U
  shift : z.P.coeff 7=8*a
  shiftU : z.U.coeff 3=4*a
  deg : P.natDegree≤8
  top : P.coeff 8=1
  zero : P.coeff 7=0
  du : U.natDegree≤4
  tu : U.coeff 4=1
  zu : U.coeff 3=0
  step : (U^2-P).natDegree≤3
  cubic : (U^2-P).coeff 3=(z.U^2-z.P).coeff 3
  band : CenterBand (z.P^2) (P^2) a

lemma ShiftPair.maps (h : ShiftPair z a P U) :
    P.map π=z.P.map π ∧ U.map π=z.U.map π := by
  rw [h.octic,h.quartic,map_taylor,map_taylor,map_neg,h.small,neg_zero,taylor_zero,taylor_zero]
  exact ⟨rfl,rfl⟩

lemma Chart.shift_pair [CharP (ResidueField V) 13] (z : Chart r)
    (hr : HighCenter (z.P.map π) (z.U.map π) H 0 b) :
    ∃ a P U, ShiftPair z a P U := by
  have ht := unit_two V (by decide : 2<13)
  have h8 : IsUnit (8:V) := by rw [show (8:V)=2^3 by norm_num];exact ht.pow _
  obtain ⟨k,hk⟩ := h8.exists_right_inv
  let a := k*z.P.coeff 7
  have h7 : z.P.coeff 7=8*a := by unfold a;rw [← mul_assoc,hk,one_mul]
  have h3 : z.U.coeff 3=4*a := by
    have he := coeff_eq_zero_of_natDegree_lt (z.stepL.trans_lt (by decide : 3<7))
    rw [coeff_sub,sq,(leading_pair z.fitU.degree z.fitU.degree).2,z.fitU.top,h7] at he
    apply ht.mul_right_inj.mp
    linear_combination he
  have hb : CenterBand (z.P^2) ((taylor (-a) z.P)^2) a := by
    rw [← taylor_pow]
    refine center_band (by rw [natDegree_pow];have := z.fitP.degree;omega) ?_ ?_ z.exactL
    · rw [sq,(leading_pair z.fitP.degree z.fitP.degree).1,z.fitP.top,one_mul]
    rw [sq,(leading_pair z.fitP.degree z.fitP.degree).2,z.fitP.top,h7];ring
  refine ⟨a,taylor (-a) z.P,taylor (-a) z.U,?_,rfl,rfl,h7,h3,
    by rw [natDegree_taylor];exact z.fitP.degree,
    (shift_top_row _ z.fitP.degree).trans z.fitP.top,?_,
    by rw [natDegree_taylor];exact z.fitU.degree,
    (shift_top_row _ z.fitU.degree).trans z.fitU.top,?_,?_,?_,hb⟩
  · unfold a;rw [map_mul,← coeff_map,hr.roots.p7,mul_zero,mul_zero]
  · rw [shift_subtop_row (n:=7) _ z.fitP.degree,z.fitP.top,h7];norm_num
  · rw [shift_subtop_row (n:=3) _ z.fitU.degree,z.fitU.top,h3];norm_num
  · rw [← taylor_pow,← map_sub,natDegree_taylor];exact z.stepL
  rw [← taylor_pow,← map_sub];exact shift_top_row _ z.stepL

end MF01.LastGate.ContactLift.Ends.Twins
