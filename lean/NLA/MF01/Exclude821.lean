import NLA.MF01.EndpointExcluded7
import NLA.MF01.SigmaSix7

/-! The (8,21) candidate is impossible for a real program with
at most five nonscalar multiplications. -/
open IsLocalRing
namespace MF01

namespace Whole7.SigmaJet
open PureChart Hermite19
variable {V : ValuationSubring K} [CharP (ResidueField V) 7]

theorem no_sigma : ¬SCase V := by
  intro h
  obtain ⟨k,s,w,a,b,c,h7,hs,hw,hs0,hw0,hb,he⟩ := normalized_all h
  obtain ⟨y,hy,ha,hb',hc⟩ := base_sigma hw0 hs0 he hb
  have hforce : Forces k s w y := fun d hd =>
    actual (below d) hd.small h7 hy hs0 hw0 ha hb' hc he
  cases k
  · exact no_six hs hw hs0 hw0 hforce
  · exact no_three hw hs0 hw0 hy hforce

end Whole7.SigmaJet

theorem exclude_8_21 : ¬ Candidate 8 21 := by
  intro h
  obtain ⟨V,h7,hv⟩ := Whole7.PureChart.only_sigma h
  exact Whole7.SigmaJet.no_sigma hv

end MF01
