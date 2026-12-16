import NLA.MF01.ContactResonance
import NLA.MF01.ContactActive

/-! Both ends with an extra root use the same formula. At most one
free coefficient survives through the indicated order. -/
open Polynomial
namespace MF01.LastGate.ContactLift
variable {F : Type*} [Field F] [CharP F 13] {U S A B D : F[X]} {x u : F} {d s : ℕ}

lemma index_eq {k : ℕ} (hs : 7≤s) (hs' : s≤10) (hk : k≤6) :
    2*(s:F)=(k:F) ↔ k=2*s-13 := by
  have he : 2*(s:F)-(k:F)=((2*s-k:ℕ):F) := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  rw [← sub_eq_zero,he,CharP.cast_eq_zero_iff F 13]
  omega

lemma one_term (hu : U.eval x≠0) (h : (X-C x)^d∣wr ((X-C x)^s*U) A)
    (hs : 7≤s) (hs' : s≤10) (hd : s≤d) (hd' : d≤13) :
    ∃ c : F, (X-C x)^(d+1-s)∣A-C c*(X-C x)^(2*s-13)*U^2 := by
  by_cases hk : s+(2*s-13)≤d
  · apply resonance hu h hk ((index_eq hs hs' (by omega)).mpr rfl)
    exact fun k h1 h2 h3 => h2 ((index_eq hs hs' (by omega)).mp h3)
  refine ⟨0,?_⟩
  rw [map_zero,zero_mul,zero_mul,sub_zero]
  apply ascend hu h (i:=0) (by simp) (by omega) (by omega)
  intro k _ h1 h2
  have ht := (index_eq hs hs' (by omega)).mp h2
  omega

lemma Jet.at_zero (h : Jet S B A u) {i : ℕ} (hi : 1 ≤ i) (hu : i≤3)
    (he : S=T F*D) (hd : D=X^i*U) (hn : U.eval 0≠0) :
    ∃ c : F, X^(6-i)∣A-C c*X^(2*i-1)*((X-1)^7*U)^2 := by
  have hx : S=(X-C 0)^(6+i)*((X-1)^7*U) := by
    rw [he,T,hd,map_zero,sub_zero,pow_add]
    ring
  have ht : (X-C 0)^11∣wr ((X-C 0)^(6+i)*((X-1)^7*U)) A := by
    rw [← hx,map_zero,sub_zero]
    exact h.left
  have hU : eval (0:F) ((X-1)^7*U) ≠ (0:F) := by simp [hn]
  have hh := one_term hU ht
    (by omega) (by omega) (by omega) (by omega)
  rwa [map_zero,sub_zero,show 11+1-(6+i)=6-i by omega,show 2*(6+i)-13=2*i-1 by omega] at hh

lemma Jet.at_one (h : Jet S B A u) {i : ℕ} (hi : 1 ≤ i) (hu : i≤3)
    (he : S=T F*D) (hd : D=(X-1)^i*U) (hn : U.eval 1≠0) :
    ∃ c : F, (X-1)^(7-i)∣A+C u-C c*(X-1)^(2*i+1)*(X^6*U)^2 := by
  have hx : S=(X-C 1)^(7+i)*(X^6*U) := by
    rw [he,T,hd,map_one,pow_add]
    ring
  have ht : (X-C 1)^13∣wr ((X-C 1)^(7+i)*(X^6*U)) (A+C u) := by
    rw [← hx,map_one]
    exact h.right
  have hU : eval (1:F) (X^6*U) ≠ (0:F) := by simp [hn]
  have hh := one_term hU ht
    (by omega) (by omega) (by omega) (by omega)
  rwa [map_one,show 13+1-(7+i)=7-i by omega,show 2*(7+i)-13=2*i+1 by omega] at hh

end MF01.LastGate.ContactLift
