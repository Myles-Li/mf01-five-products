import NLA.MF01.StrictFive
import NLA.MF01.LastCore13
import NLA.MF01.JetExcludeOrdinary19

/-! One system for the four characteristic-13 groups, including
coalescence. All equations are necessary. -/
open Polynomial IsLocalRing
namespace MF01
namespace LastGate

variable {a b : ℕ} {F : Type*} [Field F]

lemma Core.theta_eq (r : Core F a b) :
    r.θ=(r.S^2-X^10*(X-C r.d)^13*r.D).coeff 13 := by
  have he := coeff_eq_zero_of_natDegree_lt (r.prog.degG.trans_lt (by decide : 12<13))
  rw [universal,← sub_sub,coeff_sub,coeff_C_mul_X_pow,if_pos rfl,sub_eq_zero] at he
  exact he.symm

def compatible (S B L E : F[X]) : Prop :=
  let t := rows S B L E
  det3 (t .sixth) (t .fifth) (t .skew)=0 ∧ ∀ i j, resultant2 (t i) (t j)=0

def Common (a b : ℕ) : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V a b) (r : Core (ResidueField V) a b),
      compatible r.S r.B r.L r.E ∧
      r.θ=(r.S^2-X^10*(X-C r.d)^13*r.D).coeff 13 ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V)) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32))

theorem common_of_candidate (hc : Candidate a b) (h : Covered a b) : Common a b := by
  obtain ⟨V,hV,⟨c⟩⟩ := local_data hc (by unfold Covered Pair26 at h;omega)
    (by unfold Covered Pair26 at h;omega) (by decide : Nat.Prime 13) (by decide)
  obtain ⟨r,hr⟩ := c.core h
  exact ⟨V,hV,c,r,necessary r.prog,r.theta_eq,hr⟩

end LastGate
open LastGate

def Square19Required : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 19 ∧
    ∃ g : Hermite19.Jets.Cubic.Case V, g.m.coeff 1=2 ∧
      g.m.map (residue V)=(1+X+C g.r*X^2)^2

theorem strict_shared (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    Square19Required ∨ Common 10 17 ∨ Common 11 16 ∨ Common 12 14 ∨ Common 13 13 := by
  rcases strict_five p a b hp hm hp' ha hb hs with h|h|h|h|h
  · exact .inl (Hermite19.Jets.Cubic.square_only h)
  · exact .inr (.inl (common_of_candidate h (.inl ⟨rfl,rfl⟩)))
  · exact .inr (.inr (.inl (common_of_candidate h (.inr (.inl ⟨rfl,rfl⟩)))))
  · exact .inr (.inr (.inr (.inl (common_of_candidate h (.inr (.inr (.inl ⟨rfl,rfl⟩)))))))
  · exact .inr (.inr (.inr (.inr (common_of_candidate h (.inr (.inr (.inr ⟨rfl,rfl⟩)))))))

end MF01
