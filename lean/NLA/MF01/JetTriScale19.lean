import NLA.MF01.JetTriBezout19

open IsLocalRing
namespace MF01.Hermite19.Jets.Cubic.Ordinary
open JetRadix Tri.Even

variable {V : ValuationSubring K}
local notation "π" => residue V

variable (g : Case V) {d : V} {I : Ideal V}
local notation "f" => Ideal.Quotient.mk I

lemma inner_fit (hd : smaller d ≤ I) (hb : d∣g.b) (hz : d∣g.z^19) :
    Negligible ((f g.z)^19) (f g.b) 0 1 := by
  intro i j k hi
  by_cases hk : k=0
  · rw [hk,pow_zero,mul_one,← map_pow,← map_pow,← map_pow,← map_mul,← pow_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hd
    by_cases hj : j=0
    · rw [hj,pow_zero,mul_one]
      exact layer.power g.rz (by omega : 19 < 19*i) 1 (mul_one _).symm hz
    by_cases hj' : 1<j
    · exact layer.power g.rb hj' _ (mul_comm _ _) (by simpa using hb)
    obtain ⟨u,hu⟩ := hb
    change layer d _ 0
    rw [show j=1 by omega,pow_one,hu]
    exact ⟨g.z^(19*i)*u,by ring,by simp [g.rz,zero_pow (by omega : 19*i≠0)]⟩
  rw [zero_pow hk,mul_zero]

lemma fit (hd : smaller d ≤ I) (hb : d∣g.b) (hz : d∣g.z^19)
    (h8 : EvenNegligible (f g.z) (f g.a) 5) :
    ∃ t, Fits (f g.z) (f g.a) (f g.b) t := by
  obtain ⟨t,ht,hh⟩ := Truncated19.choose_common [g.z^19,g.b] (by simp)
  refine ⟨f t,h8,inner_fit g hd hb hz,?_,?_,?_,map_dvd f (hh _ (by simp))⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · rw [map_pow,show (f g.z)^19*f g.z*19=(19*(f g.z)^(5+1))*(f g.z)^14 by ring,h8.2,zero_mul]
    have he : f (g.b*g.z)=0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply hd
      obtain ⟨u,hu⟩ := hb
      exact show layer d _ 0 from ⟨u*g.z,by rw [hu,mul_assoc],by rw [map_mul,g.rz,mul_zero]⟩
    rw [← map_mul,he,zero_mul]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · rw [map_pow]
      simpa only [pow_one] using h8.1 19 1 (by decide) (by decide)
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hd
    obtain ⟨u,hu⟩ := hb
    exact show layer d _ 0 from ⟨u*g.a,by rw [hu,mul_assoc],by rw [map_mul,g.ra,mul_zero]⟩
  rw [← map_pow]
  exact map_dvd f (hh _ (by simp))

structure Scales (g : Case V) where
  w : V
  t : V
  x : V
  y : V
  X : V
  Y : V
  nw : w≠0
  nt : t≠0
  rw0 : residue V w=0
  hx : g.a=w*x
  hy : g.z=w*y
  hX : g.a=t*X
  hY : 19*g.z=t*Y
  hw : residue V x≠0 ∨ residue V y≠0
  ht : residue V X≠0 ∨ residue V Y≠0

lemma exists_scales : Nonempty (Scales g) := by
  obtain ⟨w,x,y,nw,hx,hy,hw,hw'⟩ := Axis.two_scales (y:=g.z) g.na
  obtain ⟨t,X,Y,nt,hX,hY,ht,_⟩ := Axis.two_scales (y:=19*g.z) g.na
  have rw0 : π w=0 := hw'.elim (fun e => e ▸ g.ra) (fun e => e ▸ g.rz)
  exact ⟨⟨w,t,x,y,X,Y,nw,nt,rw0,hx,hy,hX,hY,hw,ht⟩⟩

namespace Scales
variable {g : Case V} (s : Scales g)

noncomputable abbrev H := s.t*s.w^4
lemma nonzero : s.H≠0 := mul_ne_zero s.nt (pow_ne_zero 4 s.nw)
lemma small : π s.H=0 := by simp [H,s.rw0]

include s in
lemma prepare {d : V} (hd : smaller d ≤ I) (hb : d∣g.b) (hz : d∣g.z^19)
    (hh : d∣s.H) : ∃ t, Fits (f g.z) (f g.a) (f g.b) t := by
  apply fit g hd hb hz
  constructor
  · intro i j hij hj
    rw [← map_pow,← map_pow,← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hd
    apply layer.extend _ hh
    refine ⟨s.w^(i+j-1-4)*s.y^i*s.X*s.x^(j-1),?_,?_⟩
    · rw [show g.a^j=(s.t*s.X)*g.a^(j-1) by rw [← s.hX,← pow_succ',Nat.sub_add_cancel hj],
        s.hy,s.hx,mul_pow,mul_pow]
      have he : s.w^i*s.w^(j-1)=s.w^4*s.w^(i+j-1-4) := by rw [← pow_add,← pow_add];congr 1;omega
      unfold H
      linear_combination (s.t*s.X*s.y^i*s.x^(j-1))*he
    simp [s.rw0,zero_pow (by omega : i+j-1-4≠0)]
  rw [← map_pow,← map_ofNat f 19,← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply hd
  apply layer.extend _ hh
  refine ⟨s.Y*s.w*s.y^5,?_,by simp [s.rw0]⟩
  rw [pow_succ',← mul_assoc,s.hY,s.hy,H]
  ring

end Scales
end MF01.Hermite19.Jets.Cubic.Ordinary
