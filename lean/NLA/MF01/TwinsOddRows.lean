import NLA.MF01.TwinsFifthSum

/-! The left fifth row divided by the common scale is determined even
when t is much smaller. In that case the product formula alone loses a factor. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}
variable {m p q : V}


variable {ℓ : V}

lemma Measured.fifth_dvd [CharP (ResidueField V) 13] (h : Measured z H j I Z Q w)
    (d : Response z I (ℓ^2) x y) (hδ : δ∣z.t) (hl : δ∣ℓ^2) :
    δ∣(z.P^2).coeff 5 := by
  obtain ⟨K,hK,_⟩ := d.full
  have hi : C δ∣I := (map_dvd C hl).trans ⟨K,hK⟩
  exact (dvd_add_left (hl.trans d.right5)).mp (h.fifth_sum hδ hi)

lemma Measured.fifth_order [CharP (ResidueField V) 13] (h : Measured z H j I Z Q w)
    (ht : z.t=ℓ*p) (hl : π ℓ=0)
    (d : Response z I (ℓ^2) ((π p)^2*x) y) :
    AtOrder ℓ ((z.P^2).coeff 5) (-3*π p*x) := by
  have hn : ℓ≠0 := fun hz => z.live (by rw [ht,hz,zero_mul])
  by_cases hp : π p=0
  · rw [hp,mul_zero,zero_mul]
    rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total
      p ℓ with ⟨r,hr⟩|⟨r,hr⟩
    · obtain ⟨a,ha⟩ := h.fifth_dvd d (dvd_refl _) ⟨r,by rw [ht,mul_assoc,← hr,pow_two]⟩
      exact ⟨p*a,by rw [ha,ht,mul_assoc],by rw [map_mul,hp,zero_mul]⟩
    obtain ⟨a,ha⟩ := h.fifth_dvd d ⟨r,by rw [ht,hr,pow_two,mul_assoc]⟩ (dvd_refl _)
    exact ⟨ℓ*a,by rw [ha,pow_two,mul_assoc],by rw [map_mul,hl,zero_mul]⟩
  obtain ⟨a,ha⟩ := h.fifth_dvd d ⟨p,ht⟩ (dvd_pow_self _ (by decide))
  obtain ⟨v,hv,hv'⟩ := d.left5
  have he : p*a=v := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [← hv,ht,ha];ring
  refine ⟨a,ha,?_⟩
  apply mul_left_cancel₀ hp
  rw [← map_mul,he,hv'];ring

lemma Rezoom.odd_rows [CharP (ResidueField V) 13]
    (a : Rezoom z I s v m p q P U) (h : Measured z H j I Z Q w) :
    AtOrder (s^3*m) ((z.P^2).coeff 5) (-3*π p*((z.P.map π)^2).coeff 4) ∧
    AtOrder (s^3*m) ((z.P^2).coeff 7) 0 := by
  refine ⟨h.fifth_order a.balance.fifth.1 (by rw [map_mul,map_pow,a.small];ring) a.data,?_⟩
  obtain ⟨u,hu,_⟩ := a.data.left7
  exact ⟨z.t*(s^3*m)*u,by rw [hu];ring,by rw [map_mul,map_mul,z.small,zero_mul,zero_mul]⟩

end MF01.LastGate.ContactLift.Ends.Twins
