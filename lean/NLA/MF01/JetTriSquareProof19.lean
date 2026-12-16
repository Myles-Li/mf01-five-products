import NLA.MF01.JetTriSquareOrigin19
import NLA.MF01.JetTriSquareCheck19

/-! Output of the final table over a general truncated quotient and
    comparison with a genuine collision. -/
open Polynomial IsLocalRing
namespace MF01.JetRadix.Tri.Square
open Hermite19.Jets Cubic

variable {R T : Type*} [CommRing R] [CommRing T] (z a b v u : R)

lemma table_rows (hr : relation v) (hu : u*(system.d:R)=1) (hv : Negligible z a b 19) :
    Rows 1 (original z a b (output z a b v u system.m))
      (output z a b v u system.s) (output z a b v u system.b) (output z a b v u system.l)
      (C ((total z a b v 19 system.r19).coeff 0*u)*X^19)
      ((total z a b v 19 system.r21).coeff 0*u) ((total z a b v 19 system.r25).coeff 0*u) := by
  have he := system.scaled z a b v hr (hv.kills _ _ _) support hu mainRows restRows
  rw [show system.base=Axial.endpoint 19 from rfl,show system.extra=Axial.correction 19 true from rfl,
    input_endpoint _ _ _ 19 le_rfl,input_extra _ _ _ 19 le_rfl] at he
  have hpow := total_const z a b v (d:=19) constant.1
  have hg : total z a b v 19 system.r19*X^19*C u=
      C ((total z a b v 19 system.r19).coeff 0*u)*X^19 := by
    conv_lhs => rw [hpow,mul_right_comm (C _),← map_mul]
  rw [hg] at he
  unfold original output
  exact he

variable [IsLocalRing R] [PreValuationRing R] [NoZeroDivisors R] [CharP (ResidueField R) 19]
local notation "π" => residue R

theorem vanishing (f : R →+* T) (hf : ∀ c ∈ RingHom.ker f, π c=0)
    (h2 : IsUnit (2:R)) (hz : π z=0) (ha : π a=0) (hb : π b=0)
    (hv : relation v) (hu : u*(system.d:R)=1)
    {r : ResidueField R} (hr : equation r=0) (heq : 140*r=4*(π v)^2-28*π v-77)
    (ht : Negligible (f z) (f a) (f b) 19)
    {m s q l : R[X]} (hm : m.natDegree≤4) (hm0 : m.coeff 0=1) (hm1 : m.coeff 1=2)
    (hρ : m.map π=(1+X+C r*X^2)^2)
    (he : Rows 1 (original z a b m) s q l 0 0 0) :
    (total (f z) (f a) (f b) (f v) 19 system.r19).coeff 0=0 ∧
    (total (f z) (f a) (f b) (f v) 19 system.r21).coeff 0=0 ∧
    (total (f z) (f a) (f b) (f v) 19 system.r25).coeff 0=0 := by
  have hu' : f u*(system.d:T)=1 := by rw [← map_intCast f,← map_mul,hu,map_one]
  have hU : π u*(system.d:ResidueField R)=1 := by rw [← map_intCast π,← map_mul,hu,map_one]
  have ho : (output z a b v u system.m).map π=(1+X+C r*X^2)^2 := by
    rw [mapped,hz,ha,hb,initial _ _ (relation_map _ π hv) hU heq
      (by exact_mod_cast Hermite19.cast19_ne (F:=ResidueField R) 35 (by decide))]
  obtain ⟨dm,ds,dq,m0,m1,s0,q0⟩ := bounds z a b v u hu
  have hh := table_rows _ _ _ _ _ (relation_map _ f hv) hu' ht
  rw [← mapped z a b v u f system.m,← mapped z a b v u f system.s,← mapped z a b v u f system.b] at hh
  have hd : (1+X+C r*X^2).natDegree=2 := by
    apply le_antisymm (by compute_degree!)
    apply le_natDegree_of_ne_zero
    simpa [coeff_add,coeff_one,coeff_X,coeff_C_mul_X,coeff_C_mul_X_pow] using Cubic.nonzero hr
  obtain ⟨e1,e2,e3⟩ := square_transfer f hf h2 hz ha hb hd (by simp) (regular hr)
    hm hm0 hm1 hρ he dm ds dq m0 m1 s0 q0 ho hh
  have zero (x : T) (hx : x*f u=0) : x=0 := by
    simpa only [mul_assoc,hu',mul_one,zero_mul] using congrArg (fun r => r*(system.d:T)) hx
  exact ⟨zero _ e1,zero _ e2,zero _ e3⟩

end MF01.JetRadix.Tri.Square
