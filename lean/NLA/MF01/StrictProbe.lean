import NLA.MF01.StrictPureEven
import NLA.MF01.TwinsProbeTest

/-! Two necessary rows in the distinct cubic case. -/
open Polynomial IsLocalRing
namespace MF01
open LastGate

abbrev ProbeFiltered := RefinedTwelve (@ContactLift.Ends.Twins.ProbePairs)

theorem strict_probe (p : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 p)
    (hm : p.eval (-1) = -1) (hp' : p.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ p + 1) (hb : (X - 1) ^ b ∣ p - 1)
    (hs : 165 < a * b) :
    LiftFiltered 10 17 ∨ LiftFiltered 11 16 ∨ ProbeFiltered ∨ ContactBalanced := by
  rcases strict_recovered p a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (refine_twelve (T:=@ContactLift.Ends.Twins.ProbePairs)
      (fun h => ContactLift.Ends.Twins.probe_pairs h) h)))
  · exact .inr (.inr (.inr h))

end MF01
