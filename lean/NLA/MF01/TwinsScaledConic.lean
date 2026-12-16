import NLA.MF01.TwinsPureMiddle

/-! Remove all three scales before reducing the determinant and the
binary resultants. No nonvanishing assumption on the reduced ratio. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins

section
variable {R : Type*} [CommRing R]

def minors (p : R) (A E Q : Row → R) : Prop :=
  let F : Row → Quad R := fun i => ⟨A i,E i,Q i⟩
  det3 (F .sixth) (F .fifth) (F .skew)=0 ∧
  ∀ i j, p^2*(A i*Q j-Q i*A j)^2-4*(A i*E j-E i*A j)*(E i*Q j-Q i*E j)=0

lemma scaled_minors [IsDomain R] {A E Q : Row → R} {a b c p : R}
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (he : a*c=b^2*p^2)
    (h : Common (fun i => a*A i) (fun i => b*E i) (fun i => c*Q i) 1 1) :
    minors p A E Q := by
  obtain ⟨u,v,hn,hu⟩ := h
  let F : Row → Quad R := fun i => ⟨a*A i,b*E i,c*Q i⟩
  have hh (i : Row) : (F i).atPair u v=0 := by
    simpa only [one_mul,F,Quad.atPair] using hu i
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) hc)
    have ht := det_zero hn (hh .sixth) (hh .fifth) (hh .skew)
    simp only [F,det3] at ht ⊢
    linear_combination ht
  intro i j
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha hc) (pow_ne_zero 2 hb))
  have hr := resultant_zero hn (hh i) (hh j)
  simp only [F,resultant2] at hr
  linear_combination hr-a*c*(A i*Q j-Q i*A j)^2*he

lemma minors.map {S : Type*} [CommRing S] {A E Q : Row → R} {p : R}
    (h : minors p A E Q) (f : R →+* S) :
    minors (f p) (fun i => f (A i)) (fun i => f (E i)) (fun i => f (Q i)) := by
  constructor
  · simpa only [det3,map_add,map_sub,map_mul,map_zero] using congrArg f h.1
  intro i j
  simpa only [map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg f (h.2 i j)
end

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

lemma scaled_columns {B J Z Q D E K : V[X]} {a b c p : V}
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (he : a*c=b^2*p^2)
    (h : Common (project B J) (project B Z) (project B Q) 1 1)
    (hJ : J=C a*D) (hZ : Z=C b*E) (hQ : Q=C c*K) :
    minors (π p) (project (B.map π) (D.map π)) (project (B.map π) (E.map π))
      (project (B.map π) (K.map π)) := by
  have hh : Common (fun i => a*project B D i) (fun i => b*project B E i)
      (fun i => c*project B K i) 1 1 := by
    simpa only [hJ,hZ,hQ,show ∀ (u : V) (P : V[X]), project B (C u*P)=
      fun i => u*project B P i from fun u P => funext fun i => by rw [Quarter.project_scale]] using h
  simpa only [Quarter.project_map] using (scaled_minors ha hb hc he hh).map π

end MF01.LastGate.ContactLift.Ends.Twins
