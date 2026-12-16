import NLA.MF01.ContactQuarterLayer

/-! Divide the local error integrally before reducing. The ninth
term has a different scale from the other seven. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Outer
open Local
variable {R : Type*} [CommRing R]

def term9 (r v w : R) := (-440+1056*w)*r+(-11088+3360*w-280*w^2)*v
def term10 (r v w : R) := (616-1848*w)*r+(25872-11760*w+1960*w^2-56*w^3)*v
def term11 (r v w : R) := (-1296+4048*w)*r+(-60192+30240*w-6160*w^2+336*w^3)*v
def term12 (r v w : R) := (3000-10032*w)*r+(165000-97440*w+26600*w^2-2800*w^3+56*w^4)*v
def term13 (w : R) := -92400+330720*w-458832*w^2+308544*w^3-102032*w^4+14560*w^5-560*w^6
def term14 (w : R) := 213840-816816*w+1233936*w^2-931824*w^3+364784*w^4-68880*w^5+5040*w^6-80*w^7
def term15 (w : R) := -453024+1840608*w-3008544*w^2+2521440*w^3-1140960*w^4+267680*w^5-28000*w^6+800*w^7
def term16 (w : R) := 736164-3171168*w+5577264*w^2-5137440*w^3+2639640*w^4-742560*w^5+103600*w^6-5600*w^7+100*w^8

noncomputable def upperError (a r v w f : R) :=
  C f*X^7+
  C (term10 r v w)*X^6+
  C (a*term11 r v w)*X^5+
  C (a^2*term12 r v w)*X^4+
  C (term13 w)*X^3+
  C (a*term14 w)*X^2+
  C (a^2*term15 w)*X+
  C (a^3*term16 w)

variable {a w r v : R}

lemma factor9 (hr : (13:R)=a^3*r) (hv : w^2=a^3*v) :
    F8 a (a^2*w)=
      a^12*term9 r v w := by
  unfold F8 term9
  linear_combination a^9*(-440+1056*w)*hr+a^9*(-11088+3360*w-280*w^2)*hv

lemma factor10 (hr : (13:R)=a^3*r) (hv : w^2=a^3*v) :
    G8 a (a^2*w)=
      a^13*term10 r v w := by
  unfold G8 term10
  linear_combination a^10*(616-1848*w)*hr+a^10*(25872-11760*w+1960*w^2-56*w^3)*hv

lemma factor11 (hr : (13:R)=a^3*r) (hv : w^2=a^3*v) :
    -16848*a^11+52624*a^9*(a^2*w)-60192*a^7*(a^2*w)^2+30240*a^5*(a^2*w)^3-6160*a^3*(a^2*w)^4+336*a*(a^2*w)^5=
      a^14*term11 r v w := by
  unfold term11
  linear_combination a^11*(-1296+4048*w)*hr+a^11*(-60192+30240*w-6160*w^2+336*w^3)*hv

lemma factor12 (hr : (13:R)=a^3*r) (hv : w^2=a^3*v) :
    39000*a^12-130416*a^10*(a^2*w)+165000*a^8*(a^2*w)^2-97440*a^6*(a^2*w)^3+26600*a^4*(a^2*w)^4-2800*a^2*(a^2*w)^5+56*(a^2*w)^6=
      a^15*term12 r v w := by
  unfold term12
  linear_combination a^12*(3000-10032*w)*hr+a^12*(165000-97440*w+26600*w^2-2800*w^3+56*w^4)*hv

lemma factor13 (a w : R) :
    Z8 a (a^2*w)=
      a^13*term13 w := by
  unfold Z8 term13
  ring

lemma factor14 (a w : R) :
    213840*a^14-816816*a^12*(a^2*w)+1233936*a^10*(a^2*w)^2-931824*a^8*(a^2*w)^3+364784*a^6*(a^2*w)^4-68880*a^4*(a^2*w)^5+5040*a^2*(a^2*w)^6-80*(a^2*w)^7=
      a^14*term14 w := by
  unfold term14
  ring

lemma factor15 (a w : R) :
    -453024*a^15+1840608*a^13*(a^2*w)-3008544*a^11*(a^2*w)^2+2521440*a^9*(a^2*w)^3-1140960*a^7*(a^2*w)^4+267680*a^5*(a^2*w)^5-28000*a^3*(a^2*w)^6+800*a*(a^2*w)^7=
      a^15*term15 w := by
  unfold term15
  ring

lemma factor16 (a w : R) :
    736164*a^16-3171168*a^14*(a^2*w)+5577264*a^12*(a^2*w)^2-5137440*a^10*(a^2*w)^3+2639640*a^8*(a^2*w)^4-742560*a^6*(a^2*w)^5+103600*a^4*(a^2*w)^6-5600*a^2*(a^2*w)^7+100*(a^2*w)^8=
      a^16*term16 w := by
  unfold term16
  ring

lemma factor_all {f : R} (hr : (13:R)=a^3*r) (hv : w^2=a^3*v)
    (hf : F8 a (a^2*w)=a^13*f) :
    low8 a (a^2*w)=C (a^13)*upperError a r v w f := by
  rw [low8,hf,factor10 hr hv,
    factor11 hr hv,
    factor12 hr hv,
    factor13 a w,
    factor14 a w,
    factor15 a w,
    factor16 a w,upperError]
  simp only [map_mul,map_pow]
  ring

lemma read_all [IsDomain R] {N : R[X]} (ha : a≠0)
    (hr : (13:R)=a^3*r) (hv : w^2=a^3*v) (hn : low8 a (a^2*w)=C (a^13)*N) :
    a*N.coeff 7=term9 r v w ∧ N=upperError a r v w (N.coeff 7) := by
  have hf := (read8 a (a^2*w)).1
  rw [hn,coeff_C_mul] at hf
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 12 ha)
    rw [← mul_assoc,← pow_succ, hf,factor9 hr hv]
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 13 ha))
  rw [← hn]
  exact factor_all hr hv hf.symm

end MF01.LastGate.ContactLift.Outer
