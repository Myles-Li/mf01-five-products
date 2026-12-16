import NLA.MF01.JetTriProject19

/-! Actual residual identities in an arbitrary quotient of the
    coefficient valuation ring. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets.Cubic.Ordinary
open JetRadix Tri.Even

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

def Branch (g : Case V) := g.m.coeff 2=1 ∧ g.m.map π=1+X^2+C g.r*X^4

lemma local_rows (g : Case V) (hg : Branch g)
    (I : Ideal V) (hi : ∀ x ∈ I, π x=0)
    (hf : ∃ t, Fits (Ideal.Quotient.mk I g.z) (Ideal.Quotient.mk I g.a)
      (Ideal.Quotient.mk I g.b) t) :
    ∃ u w : V, IsUnit u ∧ IsUnit w ∧
      Tri.Even.action g.z g.a g.b g.v u w r19∈I ∧
      Tri.Even.quintic g.z g.a g.v beta*u+Tri.Even.Co.atV g.v determinant*g.b*w∈I ∧
      Tri.Even.quintic g.z g.a g.v tau*u+Tri.Even.Co.atV g.v determinant*g.z^19*w∈I := by
  obtain ⟨t,ht⟩ := hf
  let f := Ideal.Quotient.mk I
  have ha : IsUnit (az.d:V) := by
    change IsUnit ((60793539923916800000:ℤ):V)
    rw [Int.cast_ofNat]
    exact_mod_cast Axis.unit_nat V 60793539923916800000 (by decide)
  have hb : IsUnit (qb.d:V) := by
    change IsUnit ((194769935360000:ℤ):V)
    rw [Int.cast_ofNat]
    exact_mod_cast Axis.unit_nat V 194769935360000 (by decide)
  obtain ⟨u,hu⟩ := ha.exists_left_inv
  obtain ⟨w,hw⟩ := hb.exists_left_inv
  obtain ⟨e1,e2,e3⟩ := joint_vanish g.z g.a g.b g.v u w f
    (fun x hx => hi _ (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx)))
    (two_unit V) g.rz g.ra g.rb g.root hu hw g.shape g.fix ht g.degree g.one hg.1 hg.2 g.rows
  rw [read_packet _ _ _ _ _ _ packet19] at e1
  rw [read_packet _ _ _ _ _ _ packet21] at e2
  rw [read_packet _ _ _ _ _ _ packet25] at e3
  have he : Residues (f g.z) (f g.a) (f g.b) (f g.v) (f u) (f w) := ⟨e1,e2,e3⟩
  obtain ⟨e4,e5⟩ := both _ _ _ _ _ _ (Tri.relation_map _ f g.root) he
  refine ⟨u,w,IsUnit.of_mul_eq_one _ hu,IsUnit.of_mul_eq_one _ hw,
    Ideal.Quotient.eq_zero_iff_mem.mp ?_,Ideal.Quotient.eq_zero_iff_mem.mp ?_,
    Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  · rw [residual_map]
    exact e1
  · simp only [Tri.Even.quintic,Tri.Even.Co.atV,map_add,map_mul,map_pow,map_intCast]
    exact e4
  simp only [Tri.Even.quintic,Tri.Even.Co.atV,map_add,map_mul,map_pow,map_intCast]
  exact e5

end MF01.Hermite19.Jets.Cubic.Ordinary
