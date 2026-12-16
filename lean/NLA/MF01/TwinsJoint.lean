import NLA.MF01.TwinsDifference

/-! One relation between the degree-five coefficients in all
three cases, with a sharper bound for the endpoint value. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

variable [CharP (ResidueField V) 13]
variable {z : Chart r} {H j : ResidueField V}

omit [CharP (ResidueField V) 13] in
lemma Initial.top (h : Initial z H j) : π z.h=H := by
  have ht := ((Triple.y_monic (ResidueField V)).pow 6).coeff_natDegree
  rw [deg_right] at ht
  rw [Chart.h,← coeff_map,Chart.G,Polynomial.map_mul,Polynomial.map_C,h.upper,
    coeff_C_mul,coeff_X_pow_mul _ 6 6,ht,mul_one]

structure Joint (z : Chart r) (H j : ResidueField V) : Prop extends Split z H j where
  value : ∃ u, c.θ=z.t^11*u ∧ π u=0
  equation : 2*(z.l+z.q)=3*z.m*H
  correction : ∃ Z : V[X], z.diff=C z.t*Z ∧
    Z.map π=C z.l*(X^5*(X-1)^6)+C z.q*(X^6*(X-1)^5)

theorem Split.joint (h : Split z H j) : Joint z H j := by
  obtain ⟨p,a,w,b₁,b₂,b₃,Z,hp,ht,hw,h1,h2,h3,hZ,hn⟩ :=
    Pair.next_scale z.diff z.v 0 0 0 z.live
  obtain ⟨hx,hy⟩ := z.cuts hp ht hw hZ
  have hd := z.cap
  rw [hZ,natDegree_C_mul hp] at hd
  have hw0 := (z.move hp ht (h:=z.h) hZ).kill hx hy
  rw [hw0,map_zero,add_zero] at hy
  obtain ⟨hz,hc⟩ := fifth_shape (natDegree_map_le.trans hd) hx hy
  have kill (x : V) (he : (0:V)=p*x) : π x=0 :=
    by rw [(mul_eq_zero.mp he.symm).resolve_left hp,map_zero]
  have ha : π a≠0 := by
    intro he
    simp [kill _ h1,kill _ h2,kill _ h3,hw0,hz,he] at hn
  obtain ⟨b,hb⟩ := ((residue_ne_zero_iff_isUnit _).mp ha).exists_right_inv
  have hv : z.t*b=p := by rw [ht,mul_assoc,hb,mul_one]
  refine ⟨h,⟨b*w,?_,by rw [map_mul,hw0,mul_zero]⟩,?_,C b*Z,?_,?_⟩
  · rw [z.value,hw]
    linear_combination -z.t^10*w*hv
  · have he := z.slope hp ht hZ
    rw [hc,h.toInitial.top] at he
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (two_unit13 (F:=ResidueField V))) ha)
    linear_combination he
  · rw [hZ,← mul_assoc,← map_mul,hv]
  rw [Polynomial.map_mul,Polynomial.map_C,hz]
  have hb' : C (π b)*C (π a)=(1:(ResidueField V)[X]) := by rw [← map_mul,← map_mul,mul_comm,hb,map_one,map_one]
  simp only [map_mul]
  linear_combination (C z.l*(X^5*(X-1)^6)+C z.q*(X^6*(X-1)^5))*hb'

def Joined (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r) (H j : ResidueField V), Joint z H j

theorem join (h : Classified c) : Joined c := by
  obtain ⟨f,g,r,z,H,j,hh⟩ := h
  exact ⟨f,g,r,z,H,j,hh.joint⟩

end MF01.LastGate.ContactLift.Ends.Twins
