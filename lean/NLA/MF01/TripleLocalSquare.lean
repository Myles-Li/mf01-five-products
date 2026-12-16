import NLA.MF01.TripleBlock

/-! The same degree argument transfers each of the two global
errors to one local square root. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

theorem local_square {S Q A : V[X]} {d : V} {k n : ℕ}
    (hn : 0<n) (hd : d≠0) (hm : Q.Monic) (hQ : Q.map π=(X-1)^(n+n))
    (hs : S.map π=X^k*(X-1)^n) (hsd : S.natDegree≤k+n) (hst : S.coeff (k+n)=1)
    (he : S^2-Q*X^(k+k)=C d*A) :
    ∃ R T K : V[X], R.Monic ∧ R.natDegree=n ∧ R.map π=(X-1)^n ∧
      R^2-Q=C d*T ∧ T.natDegree<n ∧ S-X^k*R=C d*K ∧
      (X-1)^n∣A.map π-X^(k+k)*T.map π := by
  obtain ⟨R,hr,hR,hr0,hl⟩ := part_at_one hn hm hQ
  have hi : R≠1 := by intro h;rw [h,natDegree_one] at hR;omega
  have h1 : S.map π=R.map π*X^k := by rw [hs,hr0,mul_comm]
  have h2 : ((X:V[X])^(k+k)).map π=(X^k)^2 := by
    rw [Polynomial.map_pow,Polynomial.map_X,pow_add,sq]
  have h3 : IsCoprime (R.map π) (X^k) := by rw [hr0];exact coprime01.symm.pow
  obtain ⟨T,hT,hdiv⟩ := transfer hd he hr hi (by rw [hR];exact hl) h1 h2 h3
  rw [hT,natDegree_C_mul hd] at hl
  rw [hr0,sq,← pow_add] at hdiv
  have hf : C d∣S^2-(X^k*R)^2 := by
    refine ⟨A-X^(k+k)*T,?_⟩
    rw [pow_add] at he ⊢
    linear_combination he-X^k*X^k*hT
  obtain ⟨K,hK⟩ := square_difference (unit_two V (by decide : 2<13)) hsd hst
    ((monic_X.pow k).mul hr) (by rw [(monic_X.pow k).natDegree_mul hr,natDegree_X_pow,hR]) hf
  exact ⟨R,T,K,hr,hR,hr0,hT,hl,hK,hdiv⟩

end MF01.LastGate.ContactLift.Ends.Triple
