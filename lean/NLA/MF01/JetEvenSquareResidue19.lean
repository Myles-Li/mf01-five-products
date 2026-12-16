import NLA.MF01.JetEvenSquareMap19

/-! A necessary congruence on the original three parameters. The
    27-weight table is evaluated here on arbitrary actual candidates
    in the normalized even-square chart. -/

open Polynomial IsLocalRing
namespace MF01.JetRadix.Bucket.EvenSquare
open Hermite19.Jets

set_option maxRecDepth 22000

variable {R T : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
  [PreValuationRing R] [CommRing T] [CharP (ResidueField R) 19]

local notation "π" => residue R

theorem vanishing (f : R →+* T)
    (hf : ∀ c ∈ RingHom.ker f, π c=0)
    (h2 : IsUnit (2:R)) (z a b : R) (hz : π z=0) (ha : π a=0) (hb : π b=0)
    (hv : Negligible (f z) (f a) (f b) 27)
    {m s q l : R[X]} (hm : m.natDegree ≤ 4) (hm0 : m.coeff 0=1) (hm1 : m.coeff 2=2)
    (hρ : m.map π=(1+X^2)^2)
    (he : Rows 1 (original z a b m) s q l 0 0 0) :
    entry (f z) (f a) (f b) data.r17=0 ∧
    entry (f z) (f a) (f b) data.r21=0 ∧
    entry (f z) (f a) (f b) data.r25=0 := by
  have hden : IsUnit (data.d:R) := by
    by_contra hn
    apply (show π (data.d:R)≠0 from ?_) ((residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hn))
    rw [map_intCast]
    change ((3965162677122596113930819542028480675840000000000:ℤ):ResidueField R)≠0
    exact_mod_cast Hermite19.cast19_ne (F:=ResidueField R)
      3965162677122596113930819542028480675840000000000 (by decide)
  obtain ⟨t,ht⟩ := hden.exists_left_inv
  have pt : π t*(data.d:ResidueField R)=1 := by rw [← map_intCast π,← map_mul,ht,map_one]
  have ft : f t*(data.d:T)=1 := by rw [← map_intCast f,← map_mul,ht,map_one]
  have hd : (1+X^2:(ResidueField R)[X]).natDegree=2 := by
    apply le_antisymm (by compute_degree!)
    apply le_natDegree_of_ne_zero
    norm_num [coeff_add,coeff_X_pow,coeff_one]
  have ho : (out z a b data.m t).map π=(1+X^2)^2 := by
    rw [out_map,hz,ha,hb,origin_m _ pt]
  obtain ⟨dm,ds,dq,m0,m1,s0,q0⟩ := data_bounds z a b t ht
  have hr := out_rows (f z) (f a) (f b) (f t) ft hv
  rw [← out_map z a b t f data.m,← out_map z a b t f data.s,← out_map z a b t f data.b] at hr
  obtain ⟨h17,h21,h25⟩ := square_transfer f hf h2 hz ha hb hd (by simp) regular_even hm hm0 hm1 hρ he dm ds dq m0 m1 s0 q0 ho hr
  have zero (x : T) (hx : x*f t=0) : x=0 := by
    simpa only [mul_assoc,ft,mul_one,zero_mul] using congrArg (fun r => r*(data.d:T)) hx
  exact ⟨zero _ h17,zero _ h21,zero _ h25⟩

end MF01.JetRadix.Bucket.EvenSquare
