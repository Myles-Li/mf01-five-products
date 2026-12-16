import NLA.MF01.JetAxialScale19

/-! In the fourfold-symmetric direction, the projected coefficients
    imply exact divisibility by t w⁸. Modulo the maximal ideal the
    parameter relation then contradicts one of the two end terms. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets.Axis
open JetRadix Axial

variable {V : ValuationSubring K}
local notation "π" => residue V

lemma two_scales {x y : V} (hx : x≠0) :
    ∃ w u v : V, w≠0 ∧ x=w*u ∧ y=w*v ∧ (π u≠0 ∨ π v≠0) ∧ (w=x ∨ w=y) := by
  obtain ⟨w,hw,h⟩ := Truncated19.choose_common [x,y] (by simp)
  obtain ⟨u,hu⟩ := h x (by simp)
  obtain ⟨v,hv⟩ := h y (by simp)
  have nw : w≠0 := fun he => hx (by rw [hu,he,zero_mul])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  refine ⟨w,u,v,nw,hu,hv,?_,hw⟩
  rcases hw with h|h
  · exact .inl (nonzero_normal nw h hu)
  exact .inr (nonzero_normal nw h hv)

def edge {R : Type*} [CommRing R] (x y X Y : R) :=
  (-338829120:R)*Y*y^4+X*((-235417964332320)*y^4-
    16317594125272440000*y^3*x+605799889182521683650000*y^2*x^2+
    72600153209208359695898437500*y*x^3+1552082375383060917758764746093750*x^4)

lemma expand_edge {R : Type*} [CommRing R] {w t x y X Y z a : R}
    (hx : a=w*x) (hy : z=w*y) (hX : a=t*X) (hY : 19*z=t*Y) :
    quintic z a=t*w^4*edge x y X Y := by
  unfold quintic edge
  rw [hY]
  conv_lhs =>
    arg 2
    arg 1
    rw [hX]
  rw [hx,hy]
  ring

lemma edge_nonzero {F : Type*} [Field F] [CharP F 19] {x y X Y : F}
    (hw : x≠0 ∨ y≠0) (ht : X≠0 ∨ Y≠0) (hxy : x*Y=0)
    (hXy : X*y^8=0) : edge x y X Y≠0 := by
  have h0 : (338829120:F)≠0 := by exact_mod_cast cast19_ne (F:=F) 338829120 (by decide)
  have h4 : (1552082375383060917758764746093750:F)≠0 := by
    exact_mod_cast cast19_ne (F:=F) 1552082375383060917758764746093750 (by decide)
  by_cases hy : y=0
  · have hx := hw.resolve_right (not_not.mpr hy)
    have hY := (mul_eq_zero.mp hxy).resolve_left hx
    have hX := ht.resolve_right (not_not.mpr hY)
    unfold edge
    simp [hy,hX,hx,h4]
  have hX := (mul_eq_zero.mp hXy).resolve_right (pow_ne_zero 8 hy)
  have hY := ht.resolve_left (not_not.mpr hX)
  unfold edge
  simp [hX,hY,hy,h0]

variable [CharP (ResidueField V) 19]

theorem Case.exclude (g : Case V) : False := by
  obtain ⟨w,x,y,nw,hx,hy,hw,hw'⟩ := two_scales (y:=g.z) g.na
  obtain ⟨t,X,Y,nt,hX,hY,ht,_⟩ := two_scales (y:=19*g.z) g.na
  have rw0 : π w=0 := hw'.elim (fun e => e ▸ g.ra) (fun e => e ▸ g.rz)
  have h8 : ∀ i j : ℕ, 8 < i+j → 0<j → t*w^8∣g.z^i*g.a^j := by
    intro i j hij hj
    refine ⟨w^(i+j-1-8)*y^i*X*x^(j-1),?_⟩
    rw [show g.a^j=(t*X)*g.a^(j-1) by rw [← hX,← pow_succ',Nat.sub_add_cancel hj],
      hy,hx,mul_pow,mul_pow]
    have he : w^i*w^(j-1)=w^8*w^(i+j-1-8) := by rw [← pow_add,← pow_add];congr 1;omega
    linear_combination (t*X*y^i*x^(j-1))*he
  have hz : t*w^8∣19*g.z^9 := by
    refine ⟨Y*y^8,?_⟩
    rw [pow_succ',← mul_assoc,hY,hy,mul_pow]
    ring
  obtain ⟨⟨b,hb⟩,c,hc⟩ := g.force (H:=t*w^8) (by simp [rw0]) h8 hz
  have hK : X*y^8*3985034625=19*b := by
    apply mul_left_cancel₀ (mul_ne_zero nt (pow_ne_zero 8 nw))
    have he := g.relation
    rw [hX,hy,hb] at he
    linear_combination he
  have hxy : x*Y=19*y*X := by
    apply mul_left_cancel₀ (mul_ne_zero nw nt)
    calc
      _ = g.a*(19*g.z) := by rw [hY,hx];ring
      _ = _ := by rw [hX,hy];ring
  have hp : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero _ 19
  have he1 : π x*π Y=0 := by rw [← map_mul,hxy,map_mul,map_mul,map_ofNat,hp,zero_mul,zero_mul]
  have he2 : π X*(π y)^8=0 := by
    have he := congrArg π hK
    rw [map_mul,map_mul,map_pow,map_mul,map_ofNat π 19,hp,zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_right ((ResidualChart.unitK (V:=V)).map π).ne_zero
  have hedge : edge x y X Y=w^4*c := by
    apply mul_left_cancel₀ (mul_ne_zero nt (pow_ne_zero 4 nw))
    rw [← expand_edge hx hy hX hY,hc]
    ring
  apply edge_nonzero hw ht he1 he2
  have e := congrArg π hedge
  rw [map_mul,map_pow,rw0,zero_pow (by decide),zero_mul] at e
  simpa only [edge,map_mul,map_ofNat,map_neg,map_pow,map_add,map_sub] using e

end MF01.Hermite19.Jets.Axis

namespace MF01.Hermite19.Jets
variable {V : ValuationSubring K} [CharP (ResidueField V) 19]

theorem no_axial (c : CollisionInput V) (s : ResidueField V) :
    c.m.map (residue V)≠X^4+C s := by
  intro he
  by_cases hs : s=0
  · exact c.not_pure (by simpa only [hs,map_zero,add_zero] using he)
  obtain ⟨g⟩ := Axis.chart c he hs
  exact g.exclude

end MF01.Hermite19.Jets
