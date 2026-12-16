import NLA.MF01.ContactPull

/-! A tenth coefficient can never survive together with the
two thirteenth coefficients. Increase the right contact by one. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Local
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

theorem joint {P S A P' S' A' : V[X]} {d : V} {U U' : (ResidueField V)[X]}
    (hd : d≠0) (hz : π d=0)
    (hm : P.Monic) (hx : X^12∣P) (hs : S.map π=X^7*U)
    (hu : U.eval 0≠0) (hg : S^2-P=C d*A)
    (hm' : P'.Monic) (hx' : X^14∣P') (hs' : S'.map π=X^8*U')
    (hu' : U'.eval 0≠0) (hg' : S'^2-P'=C d*A')
    (hl : ∃ c, X^5∣A.map π-C c*X^1*U^2)
    (hr : ∃ c, X^6∣A'.map π-C c*X^3*U'^2) :
    X^5∣A.map π ∨ X^6∣A'.map π ∨ ∃ c, X^7∣A'.map π-C c*X^3*U'^2 := by
  obtain ⟨x,hx0⟩ := hl
  obtain ⟨y,hy0⟩ := hr
  by_cases ht : x=0
  · exact .inl (by simpa [ht] using hx0)
  by_cases ht' : y=0
  · exact .inr (.inl (by simpa [ht'] using hy0))
  obtain ⟨a,b,L,ha,-,hL,hdiv⟩ := pull (n:=6) root7 low7 monic7 sq7 gap7
    (image7 π) hm hx hs hu hd hz hg
  obtain ⟨a',b',L',ha',-,hL',hdiv'⟩ := pull (n:=7) root8 low8 monic8 sq8 gap8
    (image8 π) hm' hx' hs' hu' hd hz hg'
  have h1 := read_local hu hdiv hx0 (by decide) (by decide)
  have h2 := read_local hu' hdiv' hy0 (by decide) (by decide)
  rw [coeff_map] at h1 h2
  obtain ⟨hf,hg,hz7⟩ := read7 a b
  obtain ⟨hf',hg',hz8⟩ := read8 a' b'
  rw [hL,coeff_C_mul] at hf hg hz7
  rw [hL',coeff_C_mul] at hf' hg' hz8
  have h6 := compare_powers hd hz ha ha' hf.symm hg.symm hz7.symm
    hf'.symm hg'.symm hz8.symm (h1.trans_ne ht) (h2.trans_ne ht')
  exact .inr (.inr ⟨y,next_local hu' hdiv' hy0 (by decide) (by decide)
    (by rw [coeff_map,h6])⟩)

end MF01.LastGate.ContactLift.Local
