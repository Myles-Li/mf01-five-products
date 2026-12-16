import NLA.MF01.TripleJetQuot
import NLA.MF01.TripleJetUnit

/-! Initial remainder, before and after the equations are used. -/
namespace MF01.LastGate.ContactLift.Ends.Triple.Jet
variable {R S : Type*} [CommRing R] [CommRing S]

def read (x : Jet R) : ℕ → R
  | 0 => 12*x.e^4
  | 1 => 48*x.d*x.e^3
  | 2 => 48*x.d^2*x.e^2+8*x.e^2*x.w
  | 3 => 16*x.d*x.e*x.w+8*x.e^2*x.j
  | 4 => -3*x.d^4+2*x.d^2*x.w+12*x.d*x.e*x.j+4*x.e^2*x.k+x.w^2-x.e*x.lead9
  | _ => 0

lemma QuotData.initial {x : Jet R} {s : R} {u : ℕ → R} (h : x.QuotData s u)
    (m : R →+* S) (hs : m s=0) :
    m (u 0)=(x.change m).lead5 ∧ m (u 1)=(x.change m).lead6 ∧
    m (u 2)=(x.change m).lead7 ∧ m (u 3)=(x.change m).lead8 ∧
    m (u 4)=(x.change m).lead9 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h.zero,map_sub,map_mul,map_pow,hs,zero_pow (by decide : (5:ℕ)≠0),zero_mul,
      sub_zero,red5 _ _ hs]
  · rw [h.one,map_sub,map_mul,map_pow,hs,zero_pow (by decide : (5:ℕ)≠0),zero_mul,
      sub_zero,red6 _ _ hs]
  · rw [h.two]
    simp only [map_sub,map_mul,map_pow,hs,zero_pow (by decide : (5:ℕ)≠0),
      zero_pow (by decide : (10:ℕ)≠0),zero_mul,sub_zero,red7 _ _ hs]
  · rw [h.three,map_sub,map_mul,map_mul,map_pow,hs,zero_pow (by decide : (5:ℕ)≠0),
      zero_mul,zero_mul,sub_zero,red8 _ _ hs]
  · rw [h.four,red9 _ _ hs]

set_option linter.unusedSimpArgs false in
lemma QuotData.remainder {x : Jet R} {s : R} {u : ℕ → R} (h : x.QuotData s u)
    (m : R →+* S) (hs : m s=0) (i : ℕ) (hi : i<5) :
    m (x.rem s u i)=(x.change m).read i := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h.initial m hs
  interval_cases i <;>
    simp only [rem,read,t0,t1,q3,map_add,map_sub,map_mul,map_pow,map_ofNat,
      red0 _ _ hs,red1 _ _ hs,red2 _ _ hs,red3 _ _ hs,red4 _ _ hs,
      hs,zero_pow (by decide : (5:ℕ)≠0),zero_pow (by decide : (10:ℕ)≠0),
      h0,h1,h2,h3,h4,lead0,lead1,lead2,lead3,lead4,lead5,lead6,lead7,lead8,change] <;> ring

variable {F : Type*} [Field F] [CharP F 13] {x : Jet F}
lemma System.read (h : x.System) (i : ℕ) (hi : i<5) :
    x.read i=x.l^i*x.e^4*((![12,6,12,11,7] : Fin 5 → F) ⟨i,hi⟩) := by
  have hz := Outer.thirteen (R:=F)
  obtain ⟨hd,hw,hj,hk⟩ := h.values
  interval_cases i
  · change x.read 0=x.l^0*x.e^4*12
    rw [Jet.read]
    ring
  · change x.read 1=x.l^1*x.e^4*6
    rw [Jet.read,hd]
    linear_combination 18*x.l^1*x.e^4*hz
  · change x.read 2=x.l^2*x.e^4*12
    rw [Jet.read,hd,hw]
    linear_combination 92*x.l^2*x.e^4*hz
  · change x.read 3=x.l^3*x.e^4*11
    rw [Jet.read,hd,hw,hj]
    linear_combination 9*x.l^3*x.e^4*hz
  · change x.read 4=x.l^4*x.e^4*7
    rw [Jet.read,hd,hw,hj,hk,h.ninth]
    linear_combination -113*x.l^4*x.e^4*hz

end MF01.LastGate.ContactLift.Ends.Triple.Jet
