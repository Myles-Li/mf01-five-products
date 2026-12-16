import NLA.MF01.TwinsBlocks
import NLA.MF01.TripleLocalSquare

/-! A single square-root lemma for both operations. The two
local errors and the global product error use the same scalar. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V

variable [CharP (ResidueField V) 13]

structure Link (n : ℕ) (L R S : V[X]) (d : V) where
  P : V[X]
  Q : V[X]
  T : V[X]
  D : V[X]
  K : V[X]
  monicP : P.Monic
  monicQ : Q.Monic
  degP : P.natDegree=n
  degQ : Q.natDegree=n
  redP : P.map π=X^n
  redQ : Q.map π=(X-1)^n
  sqP : P^2-L=C d*T
  sqQ : Q^2-R=C d*D
  degT : T.natDegree<n
  degD : D.natDegree<n
  product : S-P*Q=C d*K

theorem coupled {L R S A : V[X]} {n : ℕ} {d : V}
    (hn : 0<n) (hd : d≠0) (hl : L.Monic) (hr : R.Monic)
    (hx : L.map π=X^(n+n)) (hy : R.map π=(X-1)^(n+n))
    (hs : S.map π=X^n*(X-1)^n)
    (hsd : S.natDegree≤n+n) (hst : S.coeff (n+n)=1)
    (he : S^2-L*R=C d*A) :
    ∃ e : Link n L R S d, X^n∣A.map π-(X-1)^(n+n)*e.T.map π ∧
      (X-1)^n∣A.map π-X^(n+n)*e.D.map π := by
  have hdL : L.natDegree=n+n := by rw [← hl.natDegree_map π,hx,natDegree_X_pow]
  have hu := unit_two V (by decide : 2<13)
  obtain ⟨P,hP,hdP,heP⟩ := root_part hu hn hl hdL
  have hxP : P.map π=X^n := by
    have hh := natDegree_map_le (f:=π) |>.trans_lt heP
    rw [Polynomial.map_sub,Polynomial.map_pow,hx,pow_add,← sq] at hh
    exact unique_part two_unit13 (hP.map π) ((hP.natDegree_map π).trans hdP)
      (monic_X.pow n) (natDegree_X_pow n) hh
  obtain ⟨Q,hQ,hdQ,hyQ,heQ⟩ := Triple.part_at_one hn hr hy
  have hP1 : P≠1 := by intro h;rw [h,natDegree_one] at hdP;omega
  have hQ1 : Q≠1 := by intro h;rw [h,natDegree_one] at hdQ;omega
  obtain ⟨T,hT,hT0⟩ := transfer (U:=(X-1)^n) hd he hP hP1
    (by rw [hdP];exact heP) (by rw [hxP,hs]) (by rw [hy,pow_add,sq])
    (by rw [hxP];exact coprime01.pow)
  have he' : S^2-R*L=C d*A := by rw [mul_comm R,he]
  obtain ⟨D,hD,hD0⟩ := transfer (U:=X^n) hd he' hQ hQ1
    (by rw [hdQ];exact heQ) (by rw [hyQ,hs,mul_comm]) (by rw [hx,pow_add,sq])
    (by rw [hyQ];exact coprime01.symm.pow)
  have hf : C d∣S^2-(P*Q)^2 := by
    refine ⟨A-T*R-P^2*D,?_⟩
    linear_combination he-R*hT-P^2*hD
  obtain ⟨K,hK⟩ := square_difference hu hsd hst (hP.mul hQ)
    (by rw [hP.natDegree_mul hQ,hdP,hdQ]) hf
  rw [hT,natDegree_C_mul hd] at heP
  rw [hD,natDegree_C_mul hd] at heQ
  rw [hxP,sq,← pow_add] at hT0
  rw [hyQ,sq,← pow_add] at hD0
  exact ⟨⟨P,Q,T,D,K,hP,hQ,hdP,hdQ,hxP,hyQ,hT,hD,heP,heQ,hK⟩,hT0,hD0⟩

end MF01.LastGate.ContactLift.Ends.Twins
