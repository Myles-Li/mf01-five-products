import NLA.MF01.TwinsAlternatives

/-! The apparent bound on the upper scale is sharp for every remaining
pair of inputs. Its normalized coefficient must be a unit. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}
variable {m p q : V}


lemma Coupling.joint_mark (a : Coupling z I s v m p q P U)
    (h4 : ((z.P.map π)^2).coeff 4≠0) :
    (π p)^2*((z.P.map π)^2).coeff 4≠0 ∨ (π q)^2*innerSix P≠0 := by
  by_cases hp : π p=0
  · rcases a.alternatives with ⟨_,he,_⟩|⟨hq,_,hs⟩
    · exact (zero_ne_one (hp.symm.trans he)).elim
    obtain ⟨_,hh,_⟩ := hs.resolve_right (fun hn => hn.1 (by rw [hp,zero_mul]))
    exact .inr (mul_ne_zero (pow_ne_zero _ hq) hh)
  exact .inl (mul_ne_zero (pow_ne_zero _ hp) h4)

lemma Coupling.unit_upper [CharP (ResidueField V) 13] (a : Coupling z I s v m p q P U)
    (h4 : ((z.P.map π)^2).coeff 4≠0) :
    ∃ α : V, z.a=(s^3*m)^2*α ∧ π α≠0 := by
  obtain ⟨α,hα⟩ := a.data.upper
  refine ⟨α,hα,?_⟩
  intro hz
  have hn : (s^3*m)^2≠0 := by
    apply pow_ne_zero
    exact fun he => z.live (by rw [a.balance.fifth.1,he,zero_mul])
  have h6 := z.highL.early 6 le_rfl
  have h6' := z.highR.early 6 le_rfl
  rw [coeff_C_mul,hα,mul_assoc,Nat.sub_self,pow_zero,mul_one] at h6
  rw [taylor_mul,taylor_C,coeff_C_mul,hα,mul_assoc,Nat.sub_self,pow_zero,mul_one] at h6'
  have hr : (π q)^2*innerSix P=0 := by
    apply AtOrder.unique _ ⟨_,h6'.symm,by rw [map_mul,hz,zero_mul]⟩ hn
    refine ⟨q^2*(P^2).coeff 6,?_,?_⟩
    · rw [a.toInnerRight.six,show s^10=(s^5)^2 by ring,a.balance.fifth.2,mul_pow,mul_assoc]
    rw [map_mul,map_pow,← coeff_map,Polynomial.map_pow,innerSix]
  have hl := a.data.left6.unique ⟨_,h6.symm,by rw [map_mul,hz,zero_mul]⟩ hn
  have hx := a.joint_mark h4
  rw [innerSix] at hr
  rw [hr,zero_add] at hl
  exact hx.elim (fun hu => mul_ne_zero two_unit13 hu hl) (fun hu => hu hr)

end MF01.LastGate.ContactLift.Ends.Twins
