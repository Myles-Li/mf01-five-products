import NLA.MF01.JetRepeatedMap19

/-! A necessary congruence on the original three parameters. The
    20-weight table is evaluated here on arbitrary actual candidates
    in the normalized repeated chart. -/

open Polynomial IsLocalRing
namespace MF01.JetRadix.Bucket.Repeated
open Hermite19.Jets

set_option maxRecDepth 12000

variable {R T : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
  [PreValuationRing R] [CommRing T]

local notation "π" => residue R

theorem vanishing (f : R →+* T)
    (hf : ∀ c ∈ RingHom.ker f, π c=0)
    (h2 : IsUnit (2:R)) (z a b : R) (hz : π z=0) (ha : π a=0) (hb : π b=0)
    (hv : Negligible (f z) (f a) (f b) 20)
    {u : ResidueField R} (hu : 2*u=1)
    {m s q l : R[X]} (hm : m.natDegree ≤ 4) (hm0 : m.coeff 0=1) (hm1 : m.coeff 1=2)
    (hρ : m.map π=(1+C u*X)^4)
    (he : Rows 1 (original z a b m) s q l 0 0 0) :
    entry (f z) (f a) (f b) data.r17=0 ∧
    entry (f z) (f a) (f b) data.r21=0 ∧
    entry (f z) (f a) (f b) data.r25=0 := by
  obtain ⟨t,ht⟩ := (denominator h2).exists_left_inv
  have pt : π t*(data.d:ResidueField R)=1 := by rw [← map_intCast π,← map_mul,ht,map_one]
  have ft : f t*(data.d:T)=1 := by rw [← map_intCast f,← map_mul,ht,map_one]
  have hw : Hermite19.Jets.Repeated (RingHom.ker f) z a b (1+C u*X) := by
    refine ⟨?_,hf,hz,ha,hb,?_,?_⟩
    · intro hn
      rw [hn,zero_mul] at hu
      exact zero_ne_one hu
    · have hd : (1+C u*X).natDegree ≤ 1 := by compute_degree!
      have hu' : u≠0 := by
        intro hn
        rw [hn,mul_zero] at hu
        exact zero_ne_one hu
      apply le_antisymm hd
      apply le_natDegree_of_ne_zero
      simpa only [coeff_add,coeff_one,coeff_C_mul_X,if_true,
        if_neg (show (1:ℕ)≠0 by decide),zero_add] using hu'
    · simp
  have ho : (out z a b data.m t).map π=(1+C u*X)^4 := by
    rw [out_map,hz,ha,hb,origin_m _ hu pt]
  obtain ⟨dm,ds,dq,m0,m1,s0,q0⟩ := data_bounds z a b t ht
  have hr := out_rows (f z) (f a) (f b) (f t) ft hv
  rw [← out_map z a b t f data.m,← out_map z a b t f data.s,← out_map z a b t f data.b] at hr
  obtain ⟨h17,h21,h25⟩ := hw.transfer f h2 hm hm0 hm1 hρ he dm ds dq m0 m1 s0 q0 ho hr
  have zero (x : T) (hx : x*f t=0) : x=0 := by
    simpa only [mul_assoc,ft,mul_one,zero_mul] using congrArg (fun r => r*(data.d:T)) hx
  exact ⟨zero _ h17,zero _ h21,zero _ h25⟩

end MF01.JetRadix.Bucket.Repeated
