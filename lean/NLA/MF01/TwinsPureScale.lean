import NLA.MF01.TwinsPureTransfer

/-! Recover the common scale of the remainder and endpoint value from
two quartic congruences with arbitrary transported polynomials. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable {A B E : V[X]} {μ δ a u : V}

lemma fine_read (r : Roots g) {Z E A B : V[X]} {μ δ a w u : V}
    (h1 : r.lower.P∣Z+C w*g.H-C μ*A) (h2 : r.lower.Q∣Z+C w*g.H-C μ*B)
    (hd : δ≠0) (he : Z=C δ*E) (hw : w=δ*u) (ha : μ=δ*a) :
    X^4∣E.map π-C (π a)*A.map π ∧ (X-1)^4∣E.map π+C (π u)-C (π a)*B.map π := by
  have read {F M : V[X]} (h : F∣Z+C w*g.H-C μ*M) (hm : F.Monic) :
      F.map π∣E.map π+C (π u)*g.H.map π-C (π a)*M.map π := by
    have ht : F∣C δ*(E+C u*g.H-C a*M) := by
      convert h using 1
      rw [he,hw,ha];simp only [map_mul];ring
    have hh := Polynomial.map_dvd π (cancel_scalar hd hm ht)
    simpa only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] using hh
  have hl := read h1 r.lower.monicP
  have hr := read h2 r.lower.monicQ
  rw [r.lower.redP] at hl
  rw [r.lower.redQ] at hr
  have hx := Polynomial.map_dvd π g.left
  rw [Polynomial.map_pow,Polynomial.map_X] at hx
  have hy := Polynomial.map_dvd π g.right
  rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,
    Polynomial.map_sub,Polynomial.map_one] at hy
  constructor
  · convert dvd_sub hl (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide : 4≤12)).trans hx)
      (C (π u))) using 1
    ring
  convert dvd_sub hr (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide : 4≤14)).trans hy)
    (C (π u))) using 1
  ring

theorem fine_scale [CharP (ResidueField V) 13] (r : Roots g)
    {Z A B : V[X]} {μ w : V} (hm : μ≠0) (hd : Z.natDegree≤6)
    (h1 : r.lower.P∣Z+C w*g.H-C μ*A) (h2 : r.lower.Q∣Z+C w*g.H-C μ*B) :
    ∃ (E : V[X]) (u : V), Z=C μ*E ∧ w=μ*u ∧ E.natDegree≤6 ∧
      X^4∣E.map π-A.map π ∧ (X-1)^4∣E.map π+C (π u)-B.map π := by
  obtain ⟨δ,a,x,b₁,b₂,b₃,K,hδ,ha,hx,hb,hc,he,hK,hn⟩ := Pair.next_scale Z w 0 0 0 hm
  have hu : π a≠0 := by
    intro hz
    obtain ⟨hl,hr⟩ := fine_read r h1 h2 hδ hK hx ha
    rw [hz,map_zero,zero_mul,sub_zero] at hl hr
    rw [hK,natDegree_C_mul hδ] at hd
    have hx0 := fourth_value (natDegree_map_le.trans hd) hl hr
    have h0 : K.map π=0 := by
      rw [hx0,map_zero,add_zero] at hr
      apply Outer.agree (n:=6) ((monic_X.pow 4).mul ((Triple.y_monic _).pow 4)) _
        (natDegree_map_le.trans hd) (by simp)
      · rw [sub_zero];exact coprime01.pow.mul_dvd hl hr
      rw [(monic_X.pow 4).natDegree_mul ((Triple.y_monic _).pow 4),natDegree_X_pow,deg_right]
      decide
    have kill (b : V) (hh : (0:V)=δ*b) : π b=0 :=
      by rw [(mul_eq_zero.mp hh.symm).resolve_left hδ,map_zero]
    simp [hz,hx0,kill _ hb,kill _ hc,kill _ he,h0] at hn
  obtain ⟨i,hi⟩ := ((residue_ne_zero_iff_isUnit _).mp hu).exists_right_inv
  have hi' : μ*i=δ := by rw [ha,mul_assoc,hi,mul_one]
  have hZ : Z=C μ*(C i*K) := by rw [hK,← mul_assoc,← map_mul,hi']
  have hw : w=μ*(i*x) := by rw [hx,← mul_assoc,hi']
  rw [hZ,natDegree_C_mul hm] at hd
  refine ⟨_,_,hZ,hw,hd,?_⟩
  simpa only [map_one,one_mul] using fine_read r h1 h2 hm hZ hw (mul_one μ).symm

end MF01.LastGate.ContactLift.Ends.Twins
