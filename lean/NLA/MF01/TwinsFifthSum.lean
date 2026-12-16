import NLA.MF01.TwinsFifthMod

/-! The two fifth coefficients sum to zero modulo every common
divisor of t and the complete quotient. This works without a unit hypothesis. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


lemma quartic_slope_sum {J : R[X]} (hd : J.natDegree≤4) :
    J.coeff 1+(taylor 1 J).coeff 1=
      2*((taylor 1 J).coeff 0-J.coeff 0)+J.coeff 3+2*J.coeff 4 := by
  have he : J=pack 5 J.coeff := by
    ext i
    rw [coeff_pack]
    split
    · rfl
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  rw [congrArg (taylor 1) he]
  simp only [pack,Finset.sum_range_succ,Finset.sum_range_zero,map_add,map_zero,taylor_mul,
    taylor_C,taylor_pow,taylor_X,coeff_add,coeff_C_mul,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  ring

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}

variable [CharP (ResidueField V) 13]

lemma Chart.Layer.slope_sum {x y u v : V} (h : Chart.Layer z I Z w)
    (e : Both z H I x y u v) :
    ∃ a : V, y+v=2*z.t*(u-x)+2*a*z.h := by
  obtain ⟨l,m,T,hb⟩ := z.basis
  obtain ⟨a,ha⟩ := hb.linear
  have hk := h.head.2
  rw [hb.exact7,ha] at hk
  have he := quartic_slope_sum h.cap
  rw [e.left.constant,e.right.constant,e.left.linear,e.right.linear,h.head.1] at he
  refine ⟨a,?_⟩
  apply mul_left_cancel₀ z.live
  apply mul_left_cancel₀ (unit_two V (by decide : 2<13)).ne_zero
  linear_combination 2*he+hk

lemma Measured.fifth_sum {δ : V} (h : Measured z H j I Z Q w)
    (ht : δ∣z.t) (hI : C δ∣I) : δ∣(z.P^2).coeff 5+(z.Q^2).coeff 5 := by
  let M := Ideal.span ({δ} : Set V)
  let φ := Ideal.Quotient.mk M
  have hz : φ z.t=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ht)
  have hi : I.map φ=0 := by
    rw [C_dvd_iff_dvd_coeff] at hI
    ext i
    rw [coeff_map,coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hI _))
  have hh : φ z.h=0 := by rw [← h.full.head.1,← coeff_map,hi,coeff_zero]
  obtain ⟨x,y,u,v,e⟩ := h.endpoints
  obtain ⟨a,ha⟩ := h.full.slope_sum e
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=M)).mp
  rw [map_add,h.full.left_mod5 hz hi e.left.constant e.left.linear,
    h.full.right_mod5 hz hi e.right.constant e.right.linear,← map_add φ,ha]
  simp only [map_add,map_mul,hz,hh,mul_zero,zero_mul,add_zero]

end MF01.LastGate.ContactLift.Ends.Twins
