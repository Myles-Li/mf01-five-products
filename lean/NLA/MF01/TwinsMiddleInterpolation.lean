import NLA.MF01.TwinsWeightedMiddle

/-! Interpolation for the middle column under the value delay w/t → 0.
The right data include the constant w. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {S B A D P U W K M N T L : V[X]} {t x y a : V} {k : ℕ}
variable {s d : ResidueField V}
variable {p q u v : ResidueField V} {m : V}

theorem ValueJets.interpolate (h : ValueJets Z t w L T) (hd : Z.natDegree≤6)
    (ht : t≠0) (hs : π t=0) (hw : AtOrder t w 0)
    (hl : AtOrder t (Z.coeff 2) p) (hr : AtOrder t ((taylor 1 Z+C w).coeff 2) q)
    (hL : AtOrder t (m*(4*Z.coeff 3)) u)
    (hR : AtOrder t (4*(taylor 1 Z+C w).coeff 3) v) :
    u+π m*v=16*π m*(q-p) := by
  obtain ⟨e,he,he'⟩ := hw
  obtain ⟨b,hb,hb'⟩ := hl
  obtain ⟨a,ha,ha'⟩ := hr
  obtain ⟨l,hl,hl'⟩ := hL
  obtain ⟨r,hr,hr'⟩ := hR
  have h0 := h.left 0 (by decide)
  have h1 := h.left 1 (by decide)
  have g0 := h.right 0 (by decide)
  have g1 := h.right 1 (by decide)
  norm_num only [coeff_add,coeff_C,add_zero,if_false,if_true,Nat.reduceSub] at h0 h1 g0 g1 ha hr
  let y := 80*(t^2*(T.coeff 0-L.coeff 0)-e)-40*t*(L.coeff 1+T.coeff 1)+16*(a-b)
  have hh : l+m*r=m*y := by
    apply mul_left_cancel₀ ht
    unfold y
    linear_combination 4*m*cubic_sum hd-hl-m*hr+80*m*(g0-h0-he)-
      40*m*(h1+g1)+16*m*(ha-hb)
  have hv := congrArg π hh
  simp only [y,map_mul,map_sub,map_add,map_ofNat,map_pow,hs,he',ha',hb',hl',hr',
    zero_pow (by decide : (2:ℕ)≠0),zero_mul,sub_zero,mul_zero,zero_add] at hv
  linear_combination hv

end MF01.LastGate.ContactLift.Ends.Twins
