import NLA.MF01.ContactPowers

/-! Pull the comparison back to two actual endpoint polynomials.
Both contacts must use the same nonzero scalar d. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Local
variable {F : Type*} [Field F] {A L U : F[X]} {c : F} {s i j : ℕ}

lemma cancel_local (hU : U.eval 0≠0) (hd : X^s∣A-U^2*L)
    (ha : X^i∣A-C c*X^j*U^2) (hi : i≤s) :
    X^i∣L-C c*X^j := by
  have hc : IsCoprime X U := irreducible_X.coprime_iff_not_dvd.mpr (by
    rwa [X_dvd_iff,coeff_zero_eq_eval_zero])
  apply (hc.pow (m:=i) (n:=2)).dvd_of_dvd_mul_left
  convert dvd_sub ha ((pow_dvd_pow X hi).trans hd) using 1
  ring

lemma read_local (hU : U.eval 0≠0) (hd : X^s∣A-U^2*L)
    (ha : X^i∣A-C c*X^j*U^2) (hi : i≤s) (hj : j < i) :
    L.coeff j=c := by
  have hh := X_pow_dvd_iff.mp (cancel_local hU hd ha hi) j hj
  simpa [coeff_sub,coeff_C_mul_X_pow,sub_eq_zero] using hh

lemma next_local (hU : U.eval 0≠0) (hd : X^s∣A-U^2*L)
    (ha : X^i∣A-C c*X^j*U^2) (hi : i<s) (hj : j < i) (hz : L.coeff i=0) :
    X^(i+1)∣A-C c*X^j*U^2 := by
  have hm : X^(i+1)∣L-C c*X^j := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    by_cases h : n=i
    · subst n
      simp [coeff_sub,hz,Ne.symm hj.ne]
    exact X_pow_dvd_iff.mp (cancel_local hU hd ha hi.le) n (by omega)
  convert dvd_add ((pow_dvd_pow X (Nat.succ_le_of_lt hi)).trans hd) (dvd_mul_of_dvd_right hm (U^2)) using 1
  ring

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

lemma pull {P S A : V[X]} {d : V} {U : (ResidueField V)[X]} {n : ℕ}
    (r low : V → V → V[X])
    (hr : ∀ a b, (r a b).Monic)
    (he : ∀ a b, r a b^2-block n a b=low a b)
    (hdeg : ∀ a b, (low a b).natDegree<n+1)
    (hmap : ∀ {a b}, π a=0 → π b=0 → (r a b).map π=X^(n+1))
    (hm : P.Monic) (hx : X^(2*n)∣P) (hs : S.map π=X^(n+1)*U)
    (hu : U.eval 0≠0) (hd : d≠0) (hz : π d=0) (hg : S^2-P=C d*A) :
    ∃ (a b : V) (L : V[X]), π a=0 ∧ π b=0 ∧ low a b=C d*L ∧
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
  exact ⟨a,b,L,ha,hb,hL,hdiv⟩

end MF01.LastGate.ContactLift.Local
