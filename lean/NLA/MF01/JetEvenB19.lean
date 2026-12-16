import NLA.MF01.JetEvenBTrace19

/-! Compare the four scales. The tie at ν(b)=3ν(w) belongs to the
    first branch, where the two projected columns cannot cancel. -/
open IsLocalRing
namespace MF01.Hermite19.Jets.Even

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

namespace Scale
variable {g : Case V} {w x y : V} (s : Scale g w x y)

include s in
lemma cubic : ¬g.b∣w^3 := by
  rintro ⟨k,hk⟩
  have ha : g.b*w^8*x=g.b^3*(w^2*k^2*x) := by
    rw [show w^8=w^2*(w^3)^2 by ring,hk]
    ring
  have hc : g.b^2*w^3*x=g.b^3*(k*x) := by rw [hk];ring
  have hg : g.z^19=g.b^3*(w^10*k^3*y^19) := by
    rw [s.hz,mul_pow,show w^19=w^10*(w^3)^3 by ring,hk]
    ring
  obtain ⟨e2,e3⟩ := s.second (pow_ne_zero 3 g.nb) ha hc (mul_one _).symm hg
  simp only [map_mul,map_pow,s.hw,map_one,zero_pow (by decide : (2:ℕ)≠0),
    zero_pow (by decide : (10:ℕ)≠0),zero_mul,zero_add,add_zero,one_mul] at e2 e3
  rw [prop_j] at e3
  have hp : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero _ 19
  have he : (12:ResidueField V)=0 := by linear_combination 5*e2-e3-hp
  exact (show (12:ResidueField V)≠0 by exact_mod_cast nonzero (F:=ResidueField V) (n:=12) (by decide)) he

include s in
lemma force_first {k : V} (hk : g.b=w^3*k) (rk : π k=0) : f (π x) (π y)=0 := by
  obtain ⟨v,A,H,G,nd,ha,hh,hg,hn⟩ :=
    common (g.b*w^6*x) (g.b^3) (g.z^19) (pow_ne_zero _ g.nz)
  have hc : g.b^2*w^3*x=v*(A*k) := by
    rw [← mul_assoc,← ha,hk]
    ring
  have ha' : g.b*w^8*x=v*(A*w^2) := by rw [← mul_assoc,← ha];ring
  have e1 := s.first nd ha hc hh hg
  obtain ⟨e2,e3⟩ := s.second nd ha' hc hh hg
  simp only [map_mul,map_pow,s.hw,rk,zero_pow (by decide : (2:ℕ)≠0),mul_zero,
    zero_mul,zero_add,add_zero] at e1 e2 e3
  have hp : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero _ 19
  have hH : π H=0 := by
    linear_combination 3*e2+14*e3-(4*π H+9*π G)*hp
  have hG : π G=0 := by simpa only [hH,zero_mul,zero_add] using e2
  have hA : π A≠0 := hn.resolve_right
    (fun h => h.elim (fun p => p hH) (fun p => p hG))
  rw [hH,hG,zero_mul,zero_mul,add_zero,add_zero] at e1
  exact (mul_eq_zero.mp e1).resolve_left hA

include s in
lemma impossible (hn : π x≠0 ∨ π y≠0) : False := by
  obtain ⟨k,hk,rk⟩ := reverse_divisor s.cubic
  have he := s.force_first hk rk
  obtain ⟨hx,hy⟩ := no_axes hn he
  obtain ⟨u,hu⟩ := (Cubic19.unit_of_residue hx).exists_right_inv
  obtain ⟨l,hl,_⟩ := s.small
  have nw : w≠0 := fun h => g.nz (by rw [s.hz,h,zero_mul])
  obtain ⟨v,A,Y,B,nd,ha,hy',hc,hN⟩ := common (g.b*w^8*x) 0 (g.b^2*w^3*x)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ g.nb) (pow_ne_zero _ nw))
      (fun h => hx (by rw [h,map_zero])))
  have hY : π Y=0 := by rw [(mul_eq_zero.mp hy'.symm).resolve_left nd,map_zero]
  have hh : g.b^3=v*(B*k*u) := by
    rw [← mul_assoc,← mul_assoc,← hc]
    calc
      _ = g.b^2*(w^3*k)*(x*u) := by rw [← hk,hu];ring
      _ = _ := by ring
  have hg : g.z^19=v*(A*w^2*l*y^19*u) := by
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,← ha,s.hz,mul_pow]
    calc
      _ = w^10*(g.b*l)*y^19*(x*u) := by rw [← hl,hu];ring
      _ = _ := by ring
  obtain ⟨e2,e3⟩ := s.second nd ha hc hh hg
  simp only [map_mul,map_pow,s.hw,rk,zero_pow (by decide : (2:ℕ)≠0),mul_zero,
    zero_mul,add_zero] at e2 e3
  obtain ⟨hA,hB⟩ := no_second hy he e2 e3
  exact hN.elim (fun h => h hA) (fun h => h.elim (fun p => p hY) (fun p => p hB))

end Scale
end MF01.Hermite19.Jets.Even
