import NLA.MF01.LastShape

/-! From a five-product program to the characteristic-19 residual case or
one of four instances of the same scalar tests in characteristic 13.
The latter tests do not use any intermediate circuit polynomials. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate

def shape {F : Type*} [Field F] (a b : ℕ) (U : F[X]) (d θ : F) : Prop :=
  U.coeff 0=1 ∧
  ((d=1 ∧ ∃ M : F[X], M.coeff 0=1 ∧ M.natDegree≤32-a-b ∧
    U=(1-X)^(b-13)*M-C θ*X^6) ∨
   (d=0 ∧ U≠1 ∧ U.natDegree≤7 ∧ (a+b=27 → U.natDegree≤6) ∧ (a≠13 → θ=0)))

def reduced (a b : ℕ) : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (U : (ResidueField V)[X]) (d θ : ResidueField V), shape a b U d θ ∧ tests U d θ

theorem Common.to_reduced {a b : ℕ} (hc : Common a b) (hp : Covered a b) : reduced a b := by
  obtain ⟨V,hV,c,r,_⟩ := hc
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,r.top,r.d,r.θ,⟨r.top_const,?_⟩,r.all_tests⟩
  rcases r.cases with ⟨h,_⟩|⟨h,_⟩
  · exact .inl ⟨h,r.separate_shape hp h⟩
  · exact .inr ⟨h,r.collision_shape h⟩

end LastGate
open LastGate

theorem strict_powers (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    Square19Required ∨ reduced 10 17 ∨ reduced 11 16 ∨ reduced 12 14 ∨ reduced 13 13 := by
  rcases strict_shared p a b hp hm hp' ha hb hs with h|h|h|h|h
  · exact .inl h
  · exact .inr (.inl (h.to_reduced (.inl ⟨rfl,rfl⟩)))
  · exact .inr (.inr (.inl (h.to_reduced (.inr (.inl ⟨rfl,rfl⟩)))))
  · exact .inr (.inr (.inr (.inl (h.to_reduced (.inr (.inr (.inl ⟨rfl,rfl⟩)))))))
  · exact .inr (.inr (.inr (.inr (h.to_reduced (.inr (.inr (.inr ⟨rfl,rfl⟩)))))))

end MF01
