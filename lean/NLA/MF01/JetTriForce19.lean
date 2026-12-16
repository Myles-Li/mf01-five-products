import NLA.MF01.JetTriScale19

open IsLocalRing
namespace MF01.Hermite19.Jets.Cubic.Ordinary
open JetRadix.Tri.Even Co

variable {R : Type*} [CommRing R]

def short (v x y X Y : R) :=
  atV v A0*Y*y^2+X*(atV v A1*y^2+atV v A2*y*x+atV v A3*x^2)

def high (v x y X Y : R) (e : Packet) :=
  atV v (by19 (e 4))*Y*y^4+X*(atV v (e 5)*y^4+atV v (e 6)*y^3*x+
    atV v (e 7)*y^2*x^2+atV v (e 8)*y*x^3+atV v (e 9)*x^4)

lemma nineteen (v : R) {p : Co} (hp : divides p) : atV v p=19*atV v (by19 p) := by
  conv_lhs => rw [show p=x19 (by19 p) from hp]
  simp only [atV,x19,Int.cast_mul,Int.cast_ofNat]
  ring

variable {V : ValuationSubring K} {g : Case V}
local notation "π" => residue V

namespace Scales
variable (s : Scales g)

lemma three : cubic g.z g.a g.v r19=s.t*s.w^2*short g.v s.x s.y s.X s.Y := by
  have he := nineteen g.v divisible.2.2.2
  unfold cubic short A0 A1 A2 A3
  rw [he]
  have a := congrArg (fun r => atV g.v (by19 (r19 0))*r*g.z^2) s.hY
  have b := congrArg (fun r => r*(atV g.v (r19 1)*g.z^2+atV g.v (r19 2)*g.z*g.a+
      atV g.v (r19 3)*g.a^2)) s.hX
  simp only [s.hy,s.hx] at a b ⊢
  linear_combination a+b

lemma five {e : Packet} (h : divides (e 4)) :
    quintic g.z g.a g.v e=s.H*high g.v s.x s.y s.X s.Y e := by
  unfold quintic high H
  rw [nineteen _ h]
  have a := congrArg (fun r => atV g.v (by19 (e 4))*r*g.z^4) s.hY
  have b := congrArg (fun r => r*(atV g.v (e 5)*g.z^4+atV g.v (e 6)*g.z^3*g.a+
    atV g.v (e 7)*g.z^2*g.a^2+atV g.v (e 8)*g.z*g.a^3+atV g.v (e 9)*g.a^4)) s.hX
  simp only [s.hy,s.hx] at a b ⊢
  linear_combination a+b

variable [CharP (ResidueField V) 19]

lemma determinant_unit : IsUnit (atV g.v determinant) := by
  apply Cubic19.unit_of_residue
  simp only [atV,map_add,map_mul,map_pow,map_intCast]
  exact (nonvanish (JetRadix.Tri.relation_map _ π g.root)).1

lemma force (hg : Branch g) :
    s.H∣g.b ∧ s.H∣g.z^19 ∧ s.H∣cubic g.z g.a g.v r19 := by
  obtain ⟨d,hd,hh⟩ := Truncated19.choose_common [g.b,g.z^19,s.H] (by simp)
  have nd : d≠0 := by
    intro he
    have hu := hh s.H (by simp)
    rw [he,zero_dvd_iff] at hu
    exact s.nonzero hu
  obtain ⟨I,hH,hL,hπ,hdiv⟩ := Axis.cutoff s.small nd
  have hf := s.prepare hL (hh _ (by simp)) (hh _ (by simp)) (hh _ (by simp))
  obtain ⟨u,w,hu,hw,h1,h2,h3⟩ := local_rows g hg I hπ hf
  have cancel {x y : V} (h : y+x∈I) (hy : y∈I) : x∈I := by
    simpa only [add_sub_cancel_left] using I.sub_mem h hy
  have unit {x v : V} (hv : IsUnit v) (h : x*v∈I) : x∈I := by
    obtain ⟨r,hr⟩ := hv.exists_right_inv
    simpa only [mul_assoc,hr,mul_one] using I.mul_mem_right r h
  have kill {x y : V} (h : s.H*y*u+atV g.v determinant*x*w∈I) : x∈I := by
    have hs := cancel h (I.mul_mem_right _ (I.mul_mem_right _ hH))
    have hD := unit hw hs
    rw [mul_comm] at hD
    exact unit determinant_unit hD
  rw [s.five divisible.1] at h2
  rw [s.five divisible.2.1] at h3
  have hb := kill h2
  have hq := kill h3
  have hd' : d∈I := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact hb
    · exact hq
    exact hH
  refine ⟨hdiv hd' _ hb,hdiv hd' _ hq,hdiv hd' _ ?_⟩
  unfold action at h1
  have hr := I.mul_mem_right w (I.add_mem (I.mul_mem_left (atV g.v (r19 10)) hb)
    (I.mul_mem_left (atV g.v (r19 11)) hq))
  rw [add_comm] at h1
  have he := unit hu (cancel h1 hr)
  rw [add_comm,s.five divisible.2.2.1] at he
  exact cancel he (I.mul_mem_right _ hH)

end Scales
end MF01.Hermite19.Jets.Cubic.Ordinary
