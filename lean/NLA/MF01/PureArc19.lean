import NLA.MF01.PureScale19

/-! The two possible relative orders of z and the common scale. -/

open Polynomial IsLocalRing
namespace MF01.Hermite19.Pure

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]
variable {s : Scale R F} {z a : R} {m : R[X]}

structure Arc (s : Scale R F) (z a : R) (f : ℕ → F) : Prop where
  middle : ∀ i, i ≤ 18 → ∃ u, 19*z^i=s.t^i*u ∧ (i<18 → s.π u=0)
  fixed : ∀ i, i ≤ 7 → s.L (5+i) (a*z^i) (f i)

namespace Data
variable (d : Data s z a m)

include d in
lemma power18 : ∃ u, 19*z^18=s.t^18*u := by
  obtain ⟨w,hw⟩ := (s.u2.pow 19).exists_right_inv
  refine ⟨d.U*d.D*3985034625*w,?_⟩
  apply mul_left_cancel₀ s.ub.ne_zero
  calc
    _ = (a*z^8*3985034625)*z^18*(2^19*w) := by rw [d.rel,hw];ring
    _ = (a*z^7)*(2*z)^19*3985034625*w := by ring
    _ = _ := by rw [d.hu,d.hd];ring

variable [CharP F 19]

lemma outer (v : R) (hv : z=s.t*v) :
    Arc s z a (fun i => s.π d.A * (s.π v)^i) ∧
    s.π d.D=0 ∧ s.π d.U=s.π d.A * (s.π v)^7 := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i _
    refine ⟨19*v^i,by rw [hv,mul_pow];ring,fun _ => ?_⟩
    have ht : (19:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 19
    rw [map_mul,map_ofNat,ht,zero_mul]
  · intro i hi
    refine ⟨d.A*v^i,?_,by rw [map_mul,map_pow]⟩
    rw [Scale.factor,if_pos (by omega),pow_add]
    conv_lhs => rw [hv,d.ha,mul_pow]
    ring
  · have he : s.β*d.D=s.t^13*(2*v)^19 := by
      apply mul_left_cancel₀ (pow_ne_zero 6 s.nt)
      rw [← mul_assoc,← d.hd,hv]
      ring
    have hπ := congrArg s.π he
    rw [map_mul,map_mul,map_pow,s.rt,zero_pow (by decide),zero_mul] at hπ
    exact (mul_eq_zero.mp hπ).resolve_left (s.ub.map s.π).ne_zero
  · have he : d.U=d.A*v^7 := by
      apply mul_left_cancel₀ (pow_ne_zero 12 s.nt)
      rw [← d.hu]
      conv_lhs => rw [hv,d.ha]
      ring
    rw [he,map_mul,map_pow]

omit [CharP F 19] in
lemma inner (v : R) (hv : s.t=z*v) (hr : s.π v=0) :
    Arc s z a (fun i => if i=7 then s.π d.U else 0) ∧ s.π d.A=0 := by
  have e (i : ℕ) (hi : i≤7) : a*z^i=s.t^(5+i)*(d.U*v^(7-i)) := by
    apply mul_left_cancel₀ (pow_ne_zero (7-i) d.nz)
    calc
      _ = a*z^7 := by rw [mul_left_comm,← pow_add,show 7-i+i=7 by omega]
      _ = s.t^(5+i+(7-i))*d.U := by rw [show 5+i+(7-i)=12 by omega,d.hu]
      _ = _ := by rw [pow_add,hv,mul_pow];ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨k,hk⟩ := d.power18
    refine ⟨k*v^(18-i),?_,fun hi' => ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero (18-i) d.nz)
      calc
        _ = 19*z^18 := by rw [mul_left_comm,← pow_add,show 18-i+i=18 by omega]
        _ = s.t^(i+(18-i))*k := by rw [Nat.add_sub_of_le hi,hk]
        _ = _ := by rw [pow_add,hv,mul_pow];ring
    rw [map_mul,map_pow,hr,zero_pow (by omega),mul_zero]
  · intro i hi
    refine ⟨d.U*v^(7-i),by rw [Scale.factor,if_pos (by omega),e i hi],?_⟩
    by_cases he : i=7
    · simp [he]
    rw [map_mul,map_pow,hr,zero_pow (by omega),mul_zero,if_neg he]
  · have h := e 0 (by decide)
    rw [pow_zero,mul_one] at h
    replace h := d.ha.symm.trans h
    have hu := mul_left_cancel₀ (pow_ne_zero 5 s.nt) h
    rw [hu,map_mul,map_pow,hr,zero_pow (by decide),mul_zero]

end Data

variable {V : ValuationSubring K}

lemma cases (t z : V) : (∃ v, z=t*v) ∨ ∃ v, t=z*v ∧ residue V v=0 := by
  by_cases h : t ∣ z
  · exact .inl h
  obtain ⟨v,hv⟩ := ((PreValuationRing.iff_dvd_total.mp
    (inferInstance : PreValuationRing V)).total t z).resolve_left h
  refine .inr ⟨v,hv,?_⟩
  by_contra hn
  obtain ⟨w,hw⟩ := (Cubic19.unit_of_residue hn).exists_right_inv
  exact h ⟨w,by rw [hv,mul_assoc,hw,mul_one]⟩

end MF01.Hermite19.Pure
