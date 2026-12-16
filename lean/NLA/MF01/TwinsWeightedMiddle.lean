import NLA.MF01.TwinsValueEven

/-! Multiply by a common weight first. Thus the determinant can be
kept throughout the calculation, even at a singular input. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {S B A D P U W K M N T L : V[X]} {t x y a : V} {k : ℕ}
variable {s d : ResidueField V}
variable {p q o : ResidueField V} {m : V}

theorem ContactRows.weighted [CharP (ResidueField V) 13]
    (h : ContactRows t x y P U I Z s d)
    (e : Values t I (P.map π) (U.map π) H x y) (ev : EvenLow (P.map π) (U.map π))
    (ht : π t=0) (hy : π y=0) (hd : P.natDegree≤8) (hp : P.coeff 8=1)
    (hu : U.natDegree≤4) (ha : U.coeff 4=1) (hs : (U^2-P).natDegree≤3)
    (h9 : (P^2).coeff 9=0) (h11 : (P^2).coeff 11=0) (h6 : ((P.map π)^2).coeff 6=H)
    (h5 : AtOrder t (m*P.coeff 5) p) (h7 : AtOrder t (m*P.coeff 7) q)
    (ho : AtOrder t (oddResponse P U) o) :
    AtOrder t (Z.coeff 2) (middleTwo (P.map π) (U.map π) H) ∧
    AtOrder t (m*(4*Z.coeff 3))
      (middleThird (P.map π) (U.map π) H s (π (I.coeff 3)) p q o (π m)) := by
  obtain ⟨N,hN,r2,r3,r5,_⟩ := h.move
  obtain ⟨hx,h2,_,_⟩ := e.even_remainder ev hy
  have hD := e.even_drift ev hy hu ha h6 hN
  obtain ⟨f,hf,hf'⟩ := h5
  obtain ⟨g,hg,hg'⟩ := h7
  obtain ⟨k,hk,hk'⟩ := ho
  have hr := contact_odd_linear (x:=x) (y:=y) (a:=I.coeff 2) hd hp hu ha hs h9 h11
  refine ⟨⟨_,r2,by rw [map_add,map_mul,ht,zero_mul,add_zero,h2]⟩,
    ⟨valueOdd5 P (I.coeff 2)*f+valueOdd7 P U x (I.coeff 2)*g-2*U.coeff 2*m*k+
      m*(4*(N.coeff 3-U.coeff 2*N.coeff 5+t*U.coeff 2*Z.coeff 5)),?_,?_⟩⟩
  · linear_combination 4*m*r3+m*hr+valueOdd5 P (I.coeff 2)*hf+
      valueOdd7 P U x (I.coeff 2)*hg-2*U.coeff 2*m*hk+4*m*U.coeff 2*r5
  have h5' : π (valueOdd5 P (I.coeff 2))=valueOdd5 (P.map π) H := by
    simp only [valueOdd5,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,e.second,coeff_map]
  have h7' : π (valueOdd7 P U x (I.coeff 2))=
      valueOdd7 (P.map π) (U.map π) (middleX (P.map π) (U.map π) H) H := by
    simp only [valueOdd7,map_add,map_sub,map_mul,map_neg,map_ofNat,e.second,hx,
      ← coeff_map,Polynomial.map_pow]
  simp only [map_add,map_sub,map_mul,map_ofNat,h5',h7',hf',hg',hk',ht,zero_mul,add_zero,
    middleThird,← hD,coeff_map]

end MF01.LastGate.ContactLift.Ends.Twins
