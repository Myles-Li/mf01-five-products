import NLA.MF01.TwinsInnerTables

/-! The fixed two-row resultant separates the two nonzero high inputs. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

variable [CharP F 13]

lemma ShortTwo.axis_values (a : ShortTwo P U 0 y) (hu : U.Monic) (hd : U.natDegree=4)
    (h7 : (P^2).coeff 7=0) :
    (U^2-P).coeff 2=7*y^3 ∧ (P^2).coeff 6=10*y^5 ∧ rho P U=0 := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,_,u0,u1,u2,u3⟩ := a.axis
  rw [low_two_entry,rho_high hu hd h7]
  simp only [sq P,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,zero_add,
    p0,p1,p2,p3,p4,p5,p6,u0,u1,u2,u3]
  have hp := Outer.thirteen (R:=F)
  exact ⟨by linear_combination 8*y^3*hp,by linear_combination 20*y^5*hp,by ring⟩

lemma ShortTwo.inclined_values (a : ShortTwo P U x (6*x^2))
    (hu : U.Monic) (hd : U.natDegree=4) (h7 : (P^2).coeff 7=0) :
    (U^2-P).coeff 2=6*x^6 ∧ (P^2).coeff 6=x^10 ∧ rho P U=9*x^13 := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,_,u0,u1,u2,u3⟩ := a.inclined
  rw [low_two_entry,rho_high hu hd h7]
  simp only [sq P,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,zero_add,
    p0,p1,p2,p3,p4,p5,p6,u0,u1,u2,u3]
  have hp := Outer.thirteen (R:=F)
  exact ⟨by linear_combination 9*x^6*hp,by linear_combination 11*x^10*hp,
    by linear_combination -10791*x^13*hp⟩

lemma inclined_conflict (hx : x≠0) (h : 9*x^13=0 ∨ 8*(9*x^13)^2+6*x^6*(x^10)^2=0) :
    False := by
  rcases h with h|h
  · have hn : (9:F)≠0 := by
      exact_mod_cast (show ((9:ℕ):F)≠0 from fun hz =>
        (by decide : ¬13∣9) ((CharP.cast_eq_zero_iff _ 13 9).mp hz))
    exact mul_ne_zero hn (pow_ne_zero _ hx) h
  have h4 : (4:F)≠0 := by rw [show (4:F)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  apply mul_ne_zero h4 (pow_ne_zero 26 hx)
  linear_combination h-50*x^26*(Outer.thirteen (R:=F))

section
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable [CharP (ResidueField V) 13]

theorem OuterPair.axis (o : OuterPair z I Q s v m p q P U d)
    (h : Depth z H j I Z Q w) :
    π p=0 ∧ ∃ y, y≠0 ∧ ShortTwo (P.map π) (U.map π) 0 y ∧
      innerTwo P U=7*y^3 ∧ innerSix P=10*y^5 := by
  have hv := o.small_cube h
  have n := o.narrow
  have h7 : ((P.map π)^2).coeff 7=0 := by rw [n.value,hv];ring
  have hd : (U.map π).natDegree≤4 := natDegree_map_le.trans n.quartic.degree
  have ht : (U.map π).coeff 4=1 := by rw [coeff_map,n.quartic.top,map_one]
  have hu := monic_of_natDegree_le_of_coeff_eq_one 4 hd ht
  have hu' := natDegree_eq_of_le_of_coeff_ne_zero hd (ht.trans_ne one_ne_zero)
  obtain ⟨_,x,y,hr,hy,hx⟩ := o.high hv
  rcases hx with rfl|rfl
  · obtain ⟨h2,h6,hρ⟩ := hr.short_two.axis_values hu hu' h7
    have h₇ : (7:ResidueField V)≠0 := by
      exact_mod_cast (show ((7:ℕ):ResidueField V)≠0 from fun hz =>
        (by decide : ¬13∣7) ((CharP.cast_eq_zero_iff _ 13 7).mp hz))
    have hb : innerTwo P U≠0 := h2.trans_ne (mul_ne_zero h₇ (pow_ne_zero _ hy))
    have he := o.high_case h hv hb
    have hn : innerSix P≠0 := (o.high hv).1
    refine ⟨(he.resolve_right ?_).1,y,hy,hr.short_two,h2,h6⟩
    rw [hρ,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add]
    exact mul_ne_zero hb (pow_ne_zero _ hn)
  obtain ⟨h2,h6,hρ⟩ := hr.short_two.inclined_values hu hu' h7
  have hx : x≠0 := by intro hz;apply hy;rw [hz];ring
  have h₆ : (6:ResidueField V)≠0 := fun hz => hy (by rw [hz,zero_mul])
  have he := o.high_case h hv (h2.trans_ne (mul_ne_zero h₆ (pow_ne_zero _ hx)))
  rw [innerTwo,innerSix,h2,h6,hρ] at he
  exact (inclined_conflict hx (he.imp_left And.right)).elim
end

end MF01.LastGate.ContactLift.Ends.Twins
