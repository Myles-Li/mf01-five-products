import NLA.MF01.TwinsLeftRows

/-! Use the original upper link to read the first nonzero
perturbation of the fifth coefficient on the left. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {F : Type*} [Field F] [CharP F 13]
lemma left_compare {A L : F[X]} {x : F}
    (he : X^8∣X^4*(X-1)^4*L-(X-1)^16*A)
    (ha : X^4∣A) (h4 : A.coeff 4=3*x^12)
    (hl : L=C (4*x^12)*(X^2*(X-1)^2+4*X*(X-1))+C (3*x^12)*(1-X)) :
    A.coeff 5=4*x^12 := by
  have h0 := X_pow_dvd_iff.mp ha
  have h1 := coeff_dvd_sub he (by decide : 5<8)
  have hl' : L=C (4*x^12)*X^4+C (-8*x^12)*X^3+C (20*x^12)*X^2+
      C (-19*x^12)*X+C (3*x^12) := by
    rw [hl];simp only [map_neg,map_mul,map_pow,map_ofNat];ring
  rw [mul_assoc,coeff_X_pow_mul _ 4 1,conv_n,conv_n ((X-1)^16),hl',
    show (X-1:F[X])=X+C (-1) by simp [sub_eq_add_neg]] at h1
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,coeff_add,coeff_C_mul,
    coeff_X_pow,coeff_X,coeff_C,coeff_X_add_C_pow,h4,h0 3 (by decide),h0 2 (by decide),
    h0 1 (by decide),h0 0 (by decide)] at h1
  norm_num [Nat.choose] at h1
  linear_combination -h1+x^12*(Outer.thirteen (R:=F))

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}
variable {a β η : V}

variable [CharP (ResidueField V) 13]

lemma Single.left_rows (s : Single z j I w x L) (h : OneTest z H j I Z Q w)
    (d : RamifiedData z x a β η) : LeftRows z.t a z.P z.U := by
  obtain ⟨α,ha,hm,hu⟩ := h.full.divide_upper s.data.divide
  have hr := multiply_condition (π α) r.upperL
  rw [hm,f.octic] at hr
  let M := C α*r.upper.T
  have he : C z.a*r.upper.T=C (z.t^2)*M := by rw [ha,map_mul,mul_assoc]
  have hn := (natDegree_C_mul_le z.a r.upper.T).trans_lt r.upper.degT
  have hx (i : ℕ) (hi : i≤4) := z.highL.four_low he i hi
  have hl : X^4∣M.map π := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_map,hx i hi.le,map_mul,map_pow,z.small,zero_pow (by omega : 4-i≠0),mul_zero]
  have h4 : (M.map π).coeff 4=3*x^12 := by
    rw [coeff_map,hx 4 le_rfl,Nat.sub_self,pow_zero,mul_one,← coeff_map,
      Polynomial.map_pow,s.leftFourth]
  have hs := s.data.leading
  rw [s.leftFourth] at hs
  have ht : π (M.coeff 5)=4*x^12 := by
    rw [← coeff_map]
    apply left_compare _ hl h4 hs
    unfold M;rw [Polynomial.map_mul,Polynomial.map_C];exact hr
  refine ⟨⟨_,d.exact13⟩,⟨M.coeff 5,?_,by rw [d.lift];exact ht⟩,?_,?_,?_⟩
  · have hh := z.highL.early 5 (by decide)
    rw [he,coeff_C_mul,show 6-5=(1:ℕ) by decide,pow_one] at hh
    apply mul_right_cancel₀ z.live
    linear_combination -hh
  · rw [z.highL.late 6 le_rfl (by decide),he,coeff_C_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [z.highL.late 7 (by decide) (by decide),he,coeff_C_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  intro i hi hj;exact z.highL.zero _ (by omega) hj (hn.trans_le hi)

end MF01.LastGate.ContactLift.Ends.Twins
