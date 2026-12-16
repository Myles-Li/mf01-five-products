import NLA.MF01.ContactLevels

/-! Retain the actual endpoint blocks in a pure first direction.
The signs are opposite since (X-1)^13=X^13-1 after reduction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Local
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

lemma pull_factor {P S A : V[X]} {d : V} {U : (ResidueField V)[X]} {n : ℕ}
    (r low : V → V → V[X])
    (hr : ∀ a b, (r a b).Monic)
    (he : ∀ a b, r a b^2-block n a b=low a b)
    (hdeg : ∀ a b, (low a b).natDegree<n+1)
    (hmap : ∀ {a b}, π a=0 → π b=0 → (r a b).map π=X^(n+1))
    (hm : P.Monic) (hx : X^(2*n)∣P) (hs : S.map π=X^(n+1)*U)
    (hu : U.eval 0≠0) (hd : d≠0) (hz : π d=0) (hg : S^2-P=C d*A) :
    ∃ (a b : V) (L : V[X]), block n a b∣P ∧ π a=0 ∧ low a b=C d*L ∧
      X^(n+1)∣A.map π-U^2*L.map π := by
  obtain ⟨a,b,W,ha,hb,hw,hp⟩ := extract hm hx hs hg hz
  have hi := hmap ha hb
  have hR : (r a b).natDegree=n+1 := by
    rw [← (hr a b).natDegree_map π,hi,natDegree_X_pow]
  have h1 : r a b≠1 := by
    intro heq
    rw [heq,natDegree_one] at hR
    omega
  have hc : IsCoprime X U := irreducible_X.coprime_iff_not_dvd.mpr (by
    rwa [X_dvd_iff,coeff_zero_eq_eval_zero])
  rw [hp] at hg
  obtain ⟨L,hL,hdiv⟩ := transfer (U:=U) hd hg (hr a b) h1
    (by rw [he,hR];exact hdeg _ _) (by rwa [hi]) hw (by rw [hi];exact hc.pow_left)
  rw [he] at hL
  rw [hi] at hdiv
  exact ⟨a,b,L,⟨W,hp⟩,ha,hL,hdiv⟩

structure Small (a w d : V) : Prop where
  small : π a=0
  shape : π w=0
  value : ∃ Z, a^13=d*Z ∧ π Z≠0

lemma retain7 {P S A : V[X]} {d : V} {z : ResidueField V} {U : (ResidueField V)[X]}
    (hd : d≠0) (hd0 : π d=0) (hz : z≠0)
    (hm : P.Monic) (hx : X^12∣P) (hs : S.map π=X^7*U)
    (hu : U.eval 0≠0) (hg : S^2-P=C d*A)
    (hc : X^7∣A.map π-C z*X^1*U^2) :
    ∃ a w r : V, block 6 a (a^2*w)∣P ∧ Small a w d ∧ Z7 a (a^2*w)=d*r ∧ π r=z := by
  obtain ⟨a,b,L,hp,ha,hL,hdiv⟩ := pull_factor (n:=6) root7 low7 monic7 sq7 gap7
    (image7 π) hm hx hs hu hd hd0 hg
  have he := read_local hu hdiv hc (by decide) (by decide)
  rw [coeff_map] at he
  obtain ⟨hf,hg,hz'⟩ := read7 a b
  rw [hL,coeff_C_mul] at hf hg hz'
  obtain ⟨w,hw,hw0,hval,-⟩ := bound7 hd ha (he.trans_ne hz) hf.symm hg.symm hz'.symm
  subst b
  exact ⟨a,w,L.coeff 1,hp,⟨ha,hw0,hval⟩,hz'.symm,he⟩

lemma retain8 {P S A : V[X]} {d : V} {z : ResidueField V} {U : (ResidueField V)[X]}
    (hd : d≠0) (hd0 : π d=0) (hz : z≠0)
    (hm : P.Monic) (hx : X^14∣P) (hs : S.map π=X^8*U)
    (hu : U.eval 0≠0) (hg : S^2-P=C d*A)
    (hc : X^8∣A.map π-C z*X^3*U^2) :
    ∃ a w r : V, block 7 a (a^2*w)∣P ∧ Small a w d ∧ Z8 a (a^2*w)=d*r ∧ π r=z := by
  obtain ⟨a,b,L,hp,ha,hL,hdiv⟩ := pull_factor (n:=7) root8 low8 monic8 sq8 gap8
    (image8 π) hm hx hs hu hd hd0 hg
  have he := read_local hu hdiv hc (by decide) (by decide)
  rw [coeff_map] at he
  obtain ⟨hf,hg,hz'⟩ := read8 a b
  rw [hL,coeff_C_mul] at hf hg hz'
  obtain ⟨w,hw,hw0,hval,-⟩ := bound8 hd ha (he.trans_ne hz) hf.symm hg.symm hz'.symm
  subst b
  exact ⟨a,w,L.coeff 3,hp,⟨ha,hw0,hval⟩,hz'.symm,he⟩

end MF01.LastGate.ContactLift.Local
