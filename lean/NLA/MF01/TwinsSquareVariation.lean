import NLA.MF01.TwinsOddVariation

/-! Compute the third coefficient of the square column directly from
the quotient before reduction. Only the opposite quartic is needed. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {S B A D P U W K M N T L : V[X]} {t x y a : V} {k : ℕ}
variable {s d : ResidueField V}

lemma opposite_first (hs : π t=0) (h : Fits t 4 P U) :
    AtOrder t ((taylor 1 P).coeff 0-1) (π (U.coeff 3)) := by
  have he : P=pack 5 P.coeff := by
    ext i
    rw [coeff_pack]
    split
    · rfl
    rw [h.coeff,coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by omega : 4 < i)),zero_mul]
  refine ⟨U.coeff 0*t^3+U.coeff 1*t^2+U.coeff 2*t+U.coeff 3,?_,?_⟩
  · rw [congrArg (taylor 1) he]
    simp only [pack,Finset.sum_range_succ,Finset.sum_range_zero,map_add,map_zero,taylor_mul,
      taylor_C,taylor_pow,taylor_X,coeff_add,coeff_C_mul,coeff_X_add_C_pow,h.coeff]
    norm_num [Nat.choose,h.top];ring
  simp only [map_add,map_mul,map_pow,hs];ring

noncomputable def thirdDrift {F : Type*} [Field F] (U : F[X]) (H x s d i : F) :=
  2*x*i-H^2*(U.coeff 3*d+U.coeff 2*s)

lemma Variation.square (a₀ : Variation t A D P U s d)
    (ht : t≠0) (hx : I.coeff 0=t^2*x) (hy : I.coeff 1=t*y)
    (hb : B.comp (C t*X)=C (t^4)*D) (hq : I^2-C (a^2)*B=C t*Q) :
    AtOrder t (Q.coeff 3-(2*y*I.coeff 2-a^2*U.coeff 3))
      (thirdDrift (U.map π) (π a) (π x) s d (π (I.coeff 3))) := by
  obtain ⟨M,hM,hm⟩ := a₀.bot
  have hh := congrArg (fun F : V[X] => F.coeff 3) hb
  rw [comp_C_mul_X_coeff,coeff_C_mul,hM,coeff_add,coeff_C_mul] at hh
  have h3 : B.coeff 3=t*(U.coeff 3+t*M.coeff 3) := by
    apply mul_right_cancel₀ (pow_ne_zero 3 ht)
    linear_combination hh
  have he := congrArg (fun F : V[X] => F.coeff 3) hq
  rw [coeff_sub,coeff_C_mul,coeff_C_mul] at he
  simp only [sq I,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.reduceSub,hx,hy,h3] at he
  refine ⟨2*x*I.coeff 3-a^2*M.coeff 3,?_,?_⟩
  · apply mul_left_cancel₀ ht;linear_combination -he
  rw [map_sub,map_mul,map_mul,map_ofNat,map_mul,map_pow,← coeff_map π 3,← coeff_map π 3,hm,
    mul_add,← mul_assoc _ (C s),coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_C,thirdDrift,coeff_map]

end MF01.LastGate.ContactLift.Ends.Twins
