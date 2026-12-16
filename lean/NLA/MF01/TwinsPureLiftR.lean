import NLA.MF01.TwinsPureColumns

/-! Two successive dilations of the actual local remainder are one
dilation and a thirteenth power. This identity is exact. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

lemma InnerRight.iterate (n : InnerRight z s P U) :
    thirdLift z.t z.Q z.W=C (s^13)*thirdLift (z.t*s) P U := by
  obtain ⟨hm,hn⟩ := stretch_monic z.fitW
  have hh : (short z.Q).comp (C s*X)=C (s^16)*short P := by
    ext i
    rw [comp_C_mul_X_coeff,coeff_C_mul,short,short,coeff_pack,coeff_pack]
    by_cases hi : i<8
    · rw [if_pos hi,if_pos hi,n.octic.sq_coeff,mul_assoc,← pow_add,
        Nat.sub_add_cancel (by omega : i≤8+8),mul_comm]
    rw [if_neg hi,if_neg hi,zero_mul,mul_zero]
  ext i
  rw [thirdLift,thirdLift,coeff_C_mul,coeff_pack,coeff_pack]
  by_cases hi : i<4
  · rw [if_pos hi,if_pos hi,stretch_read (n:=3) n.live hm hn n.quartic hh i (by omega),
      show 16-i=13+(3-i) by omega,pow_add,mul_pow]
    simp only [mul_assoc]
    rw [mul_left_comm]
  rw [if_neg hi,if_neg hi,mul_zero]

lemma FifthBalance.scales {t : V} (h : FifthBalance t s v m p q) :
    t^3=s^9*m^2*(m*p^3) ∧ s^13=s^9*m^2*q^2 ∧
    t^2*(s^3*m)^2=s^9*m^2*(s^3*v^2) ∧
    t*s^6*(t*(s^3*m)^2)=(s^9*m^2)^2*p^2 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [h.fifth.1];ring1
  · rw [mul_assoc,← mul_pow,← h.other];ring1
  · rw [h.cube];ring1
  rw [h.fifth.1];ring1

theorem Rezoom.right_lift (n : Rezoom z I s v m p q P U) :
    ∃ D : V[X], z.liftR=C (s^9*m^2)*D ∧
      D.map π=C ((π q)^2*rho (P.map π) (U.map π))*(X-1)^3 := by
  have ht : π (z.t*s)=0 := by rw [map_mul,n.small,mul_zero]
  have eq : (thirdLift (z.t*s) P U).map π=(thirdLift s P U).map π := by
    ext i
    simp only [thirdLift,coeff_map,coeff_pack]
    split
    · rw [map_mul,map_mul,map_pow,map_pow,ht,n.small]
    rfl
  refine ⟨C (q^2)*taylor (-1:V) (thirdLift (z.t*s) P U),?_,?_⟩
  · rw [Chart.liftR,n.iterate,n.balance.scales.2.1,taylor_mul,taylor_C,map_mul,mul_assoc]
  rw [Polynomial.map_mul,Polynomial.map_C,map_taylor,map_neg,map_one,eq,third_map n.small n.quartic,
    taylor_mul,taylor_C,taylor_pow,taylor_X,map_neg,map_one,← sub_eq_add_neg,map_pow,map_mul,
    mul_assoc]

end MF01.LastGate.ContactLift.Ends.Twins
