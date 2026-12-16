import NLA.MF01.TwinsEvenHigh

/-! Both ends now use exactly the same cubic coordinates. Distinct
quadratic parameters force both translations to vanish. At a genuine
even quartic there is at most one coincidence. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {t u : ResidueField V}

def CenterMatch (z : Chart r) (H : ResidueField V) (w : V) (t u : ResidueField V) : Prop :=
  ∃ a b, HighCenter (z.P.map π) (z.U.map π) H a b ∧
    (b=u ∨ (b≠u ∧ a=0 ∧ t=0 ∧ AtOrder z.t w 0))

def EvenMatch (z : Chart r) (H : ResidueField V) (w : V) (t u : ResidueField V) : Prop :=
  ∃ b d, b≠0 ∧ d≠0 ∧ Read (z.P.map π) (z.U.map π) (four 0 b 0 d) H 0 ∧
    H= -2*b*(d-6*b^2)*(d+3*b^2) ∧ z.rhoL=0 ∧
    let B := 7*b^3+2*b*d
    let E := 8*B^2-d^2*(d+b^2)
    z.leftTwo=B ∧ highEntry H (z.P.map π) (z.U.map π)=E ∧
    ¬(B=7*u^3 ∧ E=2*u^6) ∧ (B=7*u^3 ∨ E=2*u^6 ∨ (t=0 ∧ AtOrder z.t w 0))

def MatchedHigh (z : Chart r) (H : ResidueField V) (w : V) : Prop :=
  ∃ t u, HighCenter (z.Q.map π) (z.W.map π) H t u ∧ t*(t^2+u)=0 ∧
    (CenterMatch z H w t u ∨ EvenMatch z H w t u)

variable [CharP (ResidueField V) 13]

lemma HighSharp.center {a b : ResidueField V} (h : HighSharp z H w)
    (hl : HighCenter (z.P.map π) (z.U.map π) H a b)
    (hr : HighCenter (z.Q.map π) (z.W.map π) H t u) : CenterMatch z H w t u := by
  refine ⟨a,b,hl,?_⟩
  by_cases he : b=u
  · exact .inl he
  have hn : ¬(7*b^3=7*u^3 ∨ 2*b^6=2*u^6) := fun hv =>
    he (center_equal hl.live (hl.upper.symm.trans hr.upper) hv)
  unfold HighSharp Chart.leftTwo innerTwo at h
  rw [hl.lower,hr.lower,hl.entry,hr.entry,Chart.rhoL,Chart.rhoR,hl.third,hr.third] at h
  rcases h with hB|hE|⟨h1,h2,hw,_⟩
  · exact (hn (.inl hB)).elim
  · exact (hn (.inr hE)).elim
  exact .inr ⟨he,by by_contra hv;exact pow_ne_zero _ hv h1,
    by by_contra hv;exact pow_ne_zero _ hv h2,hw⟩

lemma HighSharp.even {b d : ResidueField V} (h : HighSharp z H w)
    (hl : Read (z.P.map π) (z.U.map π) (four 0 b 0 d) H 0)
    (hs : Side 12 (z.P.map π) (z.U.map π) H 0)
    (hr : HighCenter (z.Q.map π) (z.W.map π) H t u)
    (hb : b≠0) (hd : d≠0) (hh : H= -2*b*(d-6*b^2)*(d+3*b^2)) :
    EvenMatch z H w t u := by
  obtain ⟨hB,hE,hρ⟩ := hl.even_high hs hh
  refine ⟨b,d,hb,hd,hl,hh,hρ,hB,hE,fun he =>
    even_not_both hb hd (hh.symm.trans hr.upper) he.1 he.2,?_⟩
  unfold HighSharp Chart.leftTwo innerTwo at h
  rw [hB,hE,hr.lower,hr.entry,Chart.rhoR,hr.third] at h
  rcases h with ha|ha|⟨_,ht,hw,_⟩
  · exact .inl ha
  · exact .inr (.inl ha)
  exact .inr (.inr ⟨by by_contra hn;exact pow_ne_zero _ hn ht,hw⟩)

theorem Catalog.high_match (h : Catalog z H j) (hh : H≠0)
    (e : HighReduced z H) (s : HighSharp z H w) : MatchedHigh z H w := by
  obtain ⟨hj,⟨x,y,hr,hl,_⟩,_⟩ := h.early hh
  subst j
  have hs := h.left
  rw [neg_zero] at hs
  have hr' : Read (z.Q.map π) (z.W.map π) (four x y 0 0) H 0 := by
    simpa [four] using hr
  obtain ⟨t,u,hc,ht⟩ := hr'.centered h.right (by decide) hh hl
  refine ⟨t,u,hc,ht.symm,?_⟩
  obtain ⟨_,_,a,b,c,d,ha,_,he⟩ := e
  rcases he with ⟨rfl,hx,_⟩|⟨hd,rfl,rfl,hb,hH⟩
  · obtain ⟨a,b,hL,_⟩ := ha.centered hs (by decide) hh hx
    exact .inl (s.center hL hc)
  exact .inr (s.even ha hs hc hb hd hH)

def MatchedHighPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Recovered z H j I Z Q w ∧
      (H=0 → LaterInput z j ∧ ∃ u v l k y, Displacements z j Z w u v l k y) ∧
      (H≠0 → MatchedHigh z H w ∧ HighSharp z H w ∧ HighReduced z H)

theorem matched_high_pairs (h : RecoveredPairs c) : MatchedHighPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,hs⟩ := sharp_pairs h
  refine ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,?_⟩
  intro hn
  obtain ⟨_,he,hs'⟩ := hs hn
  exact ⟨hh.high_match hn he hs',hs',he⟩

end MF01.LastGate.ContactLift.Ends.Twins
