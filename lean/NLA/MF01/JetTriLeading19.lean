import NLA.MF01.JetTriForce19

open IsLocalRing
namespace MF01.Hermite19.Jets.Cubic.Ordinary
open JetRadix.Tri.Even Co

variable {F : Type*} [Field F] [CharP F 19] {v x y X Y : F}

lemma ends (hv : relation v) (hw : x≠0 ∨ y≠0) (ht : X≠0 ∨ Y≠0)
    (hxy : x*Y=0) (he : short v x y X Y=0) : y≠0 ∧ X≠0 := by
  obtain ⟨_,h0,h3⟩ := nonvanish hv
  have hy : y≠0 := by
    intro hn
    have hx := hw.resolve_right (not_not.mpr hn)
    have hY := (mul_eq_zero.mp hxy).resolve_left hx
    have hX := ht.resolve_right (not_not.mpr hY)
    simp [short,hn,hx,hX,h3] at he
  refine ⟨hy,?_⟩
  intro hn
  have hY := ht.resolve_left (not_not.mpr hn)
  simp [short,hn,hY,hy,h0] at he

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
variable {g : Case V}
local notation "π" => residue V

namespace Scales
variable (s : Scales g)

lemma xy : π s.x*π s.Y=0 := by
  have hxy : s.x*s.Y=19*s.y*s.X := by
    apply mul_left_cancel₀ (mul_ne_zero s.nw s.nt)
    calc
      _ = g.a*(19*g.z) := by rw [s.hY,s.hx];ring
      _ = _ := by rw [s.hX,s.hy];ring
  have hp : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero _ 19
  rw [← map_mul,hxy,map_mul,map_mul,map_ofNat,hp,zero_mul,zero_mul]

omit [CharP (ResidueField V) 19] in
lemma first (hc : s.H∣cubic g.z g.a g.v r19) :
    short (π g.v) (π s.x) (π s.y) (π s.X) (π s.Y)=0 := by
  obtain ⟨u,hu⟩ := hc
  have he : short g.v s.x s.y s.X s.Y=s.w^2*u := by
    apply mul_left_cancel₀ (mul_ne_zero s.nt (pow_ne_zero 2 s.nw))
    rw [← s.three,hu,H]
    ring
  have h := congrArg π he
  rw [map_mul,map_pow,s.rw0,zero_pow (by decide),zero_mul] at h
  simpa only [short,atV,map_mul,map_add,map_pow,map_intCast] using h

lemma late (hb : s.H∣g.b) (hy : π s.y≠0) (hX : π s.X≠0) :
    layer s.H (g.z^19) 0 := by
  obtain ⟨b,hb⟩ := hb
  have e : s.w^4*(s.X*s.y^8*3985034625)=19*b := by
    apply mul_left_cancel₀ s.nonzero
    have hh := g.parameters
    rw [s.hX,s.hy,hb,H] at hh
    unfold H
    linear_combination hh
  have hunit : IsUnit (s.X*s.y^8*3985034625) :=
    ((Cubic19.unit_of_residue hX).mul ((Cubic19.unit_of_residue hy).pow 8)).mul
      ResidualChart.unitK
  obtain ⟨u,hu⟩ := hunit.exists_right_inv
  have ht : s.w^4=19*(b*u) := by
    rw [← mul_assoc,← e,mul_assoc,hu,mul_one]
  refine ⟨s.Y*b*u*s.w^10*s.y^18,?_,?_⟩
  · calc
      _ = g.z*s.w^4*s.w^14*s.y^18 := by rw [s.hy];ring
      _ = (19*g.z)*(b*u)*s.w^14*s.y^18 := by rw [ht];ring
      _ = _ := by rw [s.hY,H];ring
  rw [map_mul,map_mul,map_pow,s.rw0,zero_pow (by decide),mul_zero,zero_mul]

lemma second (hg : Branch g) (hb : s.H∣g.b) (hz : s.H∣g.z^19)
    (hl : layer s.H (g.z^19) 0) : high (π g.v) (π s.x) (π s.y) (π s.X) (π s.Y) tau=0 := by
  let I := smaller s.H
  have hI : ∀ x∈ I, π x=0 := by
    intro x hx
    obtain ⟨u,hu,ru⟩ := (show layer s.H x 0 from hx)
    rw [hu,map_mul,ru,mul_zero]
  obtain ⟨u,w,hu,_,_,_,h⟩ := local_rows g hg I hI (s.prepare le_rfl hb hz (dvd_refl _))
  rw [s.five divisible.2.1] at h
  have hq := I.mul_mem_right w (I.mul_mem_left (atV g.v determinant)
    (show g.z^19∈I from hl))
  have he := I.sub_mem h hq
  rw [add_sub_cancel_right,mul_assoc] at he
  obtain ⟨p,hp,rp⟩ := (show layer s.H _ 0 from he)
  have hr : π (high g.v s.x s.y s.X s.Y tau)=0 := by
    have e := congrArg π (mul_left_cancel₀ s.nonzero hp)
    rw [map_mul,rp] at e
    exact (mul_eq_zero.mp e).resolve_right (hu.map π).ne_zero
  simpa only [high,atV,map_mul,map_add,map_pow,map_intCast] using hr

end Scales
end MF01.Hermite19.Jets.Cubic.Ordinary
