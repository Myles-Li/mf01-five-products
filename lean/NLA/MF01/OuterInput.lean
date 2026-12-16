import NLA.MF01.OuterRoots
import NLA.MF01.OuterError

/-! In the second-order quotient the normalized error has only two
free coefficients. Keep the ninth term as a parameter. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Outer
variable {R : Type*} [CommRing R] [CharP R 13]

lemma reduce_terms {e f w r v : R} (hw : e*w=0) (hz : w^2=0)
    (hf : e*f=term9 r v w) :
    e*term11 r v w=8*e*term10 r v w+8*e^2*f ∧
    e^2*term12 r v w=2*e^2*term10 r v w ∧
    term13 w=4 ∧ e*term14 w=16*e ∧ e^2*term15 w=0 := by
  have zero (i : ℕ) (hi : 2 ≤ i) : w^i=0 := pow_eq_zero_of_le hi hz
  have h := thirteen (R:=R)
  rw [show 8*e^2*f=8*e*(e*f) by ring,hf]
  simp only [term9,term10,term11,term12,term13,term14,term15,hz,
    zero 3 (by decide),zero 4 (by decide),zero 5 (by decide),zero 6 (by decide),
    zero 7 (by decide)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination (-208*r-13728*v)*e*h+(10384*r+97440*v)*hw
  · linear_combination (136*r+8712*v)*e^2*h+(-6336*r-73920*v)*e*hw
  · linear_combination (-7108+25440*w)*h
  · linear_combination 16448*e*h-816816*hw
  linear_combination -34848*e^2*h+1840608*e*hw

lemma reduce_error {e f w r v : R} (he : e^3=0) (hw : e*w=0) (hz : w^2=0)
    (hf : e*f=term9 r v w) :
    C (10:R)*taylor (-1) (upperError e r v w f)=input e (10*f) (10*term10 r v w) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := reduce_terms hw hz hf
  rw [upperError,h1,h2,h3,h4,h5,he]
  simp only [map_add,taylor_C,taylor_mul,taylor_pow,taylor_X,map_neg,map_one,
    map_zero,zero_mul,add_zero,input,n7,n6,n3]
  simp only [map_mul,map_ofNat,map_pow]
  linear_combination (3*(X-1)^3+12*C e*(X-1)^2)*(thirteen (R:=R[X]))

variable {V : ValuationSubring AlgClosureReal} {φ : V →+* R} {a w r v f : V}

omit [CharP R 13] in
lemma read_error (φ : V →+* R) (a r v w f : V) :
    (upperError a r v w f).map φ=upperError (φ a) (φ r) (φ v) (φ w) (φ f) := by
  simp only [upperError,term10,term11,term12,term13,term14,term15,term16,
    Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_C,map_ofNat φ,map_pow φ,map_mul φ,map_sub φ,map_neg φ,map_add φ]

theorem Window.upper {c : IntegralUnit V 12 14} {u : V} {A N : V[X]}
    (h : Window φ a w) (hl : Quarter.Layer c a w r u A N) :
    ∃ f g : R, C (10:R)*(taylor (-1) N).map φ=input (φ a) f g := by
  obtain ⟨v,hv,-⟩ := hl.depth
  obtain ⟨hf,hn⟩ := read_all hl.live hl.ram hv hl.residue
  have hm : φ a*φ (N.coeff 7)=term9 (φ r) (φ v) (φ w) := by
    simpa only [term9,map_ofNat,map_pow,map_mul,map_sub,map_neg,map_add] using congrArg φ hf
  rw [map_taylor,map_neg,map_one,hn,read_error]
  exact ⟨_,_,reduce_error h.third h.mixed h.square hm⟩

end MF01.LastGate.ContactLift.Outer
