import NLA.MF01.TripleJetSystem

/-! The coordinate of t is always a unit. This also recovers
the four initial lower-error coefficients. -/
namespace MF01.LastGate.ContactLift.Ends.Triple.Jet
variable {F : Type*} [Field F] [CharP F 13] {x : Jet F}

structure Values (x : Jet F) : Prop where
  d : x.d=5*x.l*x.e
  w : x.w=x.l^2*x.e^2
  j : x.j=6*x.l^3*x.e^2
  k : x.k=x.l^4*x.e^2

theorem System.values (h : x.System) : x.Values := by
  have hz := Outer.thirteen (R:=F)
  have hd : x.d=5*x.l*x.e := by
    have he := h.sixth
    rw [lead6] at he
    apply mul_right_cancel₀ (pow_ne_zero 2 h.live)
    linear_combination 7*he+(13*x.d*x.e^2+5*x.l*x.e^3)*hz
  have hw : x.w=x.l^2*x.e^2 := by
    have he := h.seventh
    rw [lead7,hd] at he
    apply mul_right_cancel₀ h.live
    linear_combination 3*he+(x.w*x.e+71*x.l^2*x.e^3)*hz
  have hj : x.j=6*x.l^3*x.e^2 := by
    have he := h.eighth
    rw [lead8,hd,hw] at he
    apply mul_right_cancel₀ h.live
    linear_combination 3*he+(x.j*x.e-111*x.l^3*x.e^3)*hz
  refine ⟨hd,hw,hj,?_⟩
  have he := h.fourth
  rw [hd,hw,hj] at he
  linear_combination he-4*x.l^4*x.e^2*hz

theorem System.unit (h : x.System) (seen : x.Seen) : x.l≠0 := by
  intro hl
  obtain ⟨hd,hw,hj,hk⟩ := h.values
  simp [hl] at hd hw hj hk
  have hz := Outer.thirteen (R:=F)
  have hc : x.c=6*x.a^3 := by
    have he := h.twelfth
    rw [lead12,hd,hw] at he
    apply mul_right_cancel₀ h.live
    linear_combination -he+(x.c*x.e-2*x.a^3*x.e)*hz
  have hb : x.b=0 := by
    have he := h.last
    rw [lead13,hd,hj] at he
    apply mul_right_cancel₀ h.live
    linear_combination -he+x.b*x.e*hz
  have hv : x.v=7*x.a^4*x.e := by
    have he := h.eleventh
    rw [lead11,hc,hd,hw] at he
    linear_combination 6*he+(x.v-67*x.a^4*x.e)*hz
  have hu : x.u=8*x.a^5*x.e := by
    have he := h.tenth
    rw [lead10,hc,hd,hw,hv] at he
    linear_combination 6*he+(x.u+40*x.a^5*x.e)*hz
  have ha : x.a^6*x.e=0 := by
    have he := h.ninth
    rw [lead9,hc,hd,hw,hv,hu,hj,hk,hl] at he
    linear_combination -2*he+41*x.a^6*x.e*hz
  have ha0 : x.a=0 := by
    by_contra hn
    exact mul_ne_zero (pow_ne_zero _ hn) h.live ha
  simp [Seen,hl,hb,hc,hd,hu,hv,hw,hj,hk,ha0] at seen

end MF01.LastGate.ContactLift.Ends.Triple.Jet
