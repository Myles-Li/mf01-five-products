import NLA.MF01.CubicEnd

/-! A combined statement with the integral data and restrictions on
their reductions. No choices of valuation or polynomial are changed
between the clauses. -/

open Polynomial IsLocalRing
namespace MF01.Hermite19

structure CollisionInput (V : ValuationSubring K) where
  z : V
  a : V
  b : V
  r : V[X]
  m : V[X]
  S : V[X]
  B : V[X]
  L : V[X]
  E : V[X]
  distance : z ≠ 0
  collide : residue V z = 0
  difference : b ≠ 0
  relation : a*z^8 = 19*b
  fixed : ∀ i, r.coeff i = (rest.getD i 0 : V)*z^(27-i)
  monic : m.Monic
  degree : m.natDegree = 4
  nontrivial : residue V a ≠ 0 ∨ residue V b ≠ 0 ∨ m.map (residue V) ≠ X^4
  rows : Six ((X+C z)^9*(X-C z)^19*m + (C (b*3985034625)*X^19+C a*r)) S B L E

namespace CollisionInput

variable {V : ValuationSubring K} [CharP (ResidueField V) 19] (d : CollisionInput V)

local notation "π" => residue V

lemma rows_mod : Six (X^28*d.m.map π+
    (C (π d.b*9)*X^19+C (π d.a*12)*X^27))
    (d.S.map π) (d.B.map π) (d.L.map π) (d.E.map π) := by
  have h := d.rows.map π
  have he := reduce_rest d.z d.a d.r d.fixed (.inl d.collide)
  have h9 : (3985034625:ResidueField V) = 9 := by
    exact_mod_cast CharP.natCast_eq_natCast' (ResidueField V) 19 (a:=3985034625) (b:=9) (by decide)
  have h12 : (82225:ResidueField V) = 12 := by
    exact_mod_cast CharP.natCast_eq_natCast' (ResidueField V) 19 (a:=82225) (b:=12) (by decide)
  simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,map_mul π,map_ofNat π,he,h9,h12,d.collide,
    map_zero,add_zero,sub_zero,← pow_add] at h
  exact h

lemma even (hx : (d.m.map π).coeff 3 = 0) :
    π d.a = 0 ∧ (d.m.map π).coeff 1 = 0 ∧
      (π d.b=0 ∨ d.m.map π=X^4) ∧
      Terms19.evenFactor ((d.m.map π).coeff 2) ((d.m.map π).coeff 0) = 0 := by
  apply zero_cubic_collision (d.monic.map π) ((d.monic.natDegree_map π).trans d.degree) hx
  rw [map_zero,add_zero,zero_pow (by decide),map_zero,sub_zero,← pow_add]
  exact root_free d.rows_mod

lemma pure (hx : d.m.map π=X^4) : π d.a=0 ∧ π d.b ≠ 0 := by
  have ha := (d.even (by rw [hx,coeff_X_pow,if_neg (by decide)])).1
  exact ⟨ha,(d.nontrivial.resolve_left (not_not.mpr ha)).resolve_right (not_not.mpr hx)⟩

end CollisionInput

theorem surviving_collision (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧ Nonempty (CollisionInput V) := by
  obtain ⟨V,hp,z,a,b,r,m,S,B,L,E,hz,hc,hb,hr,hf,hm,hd,hn,h⟩ := collision_only hc
  exact ⟨V,hp,⟨⟨z,a,b,r,m,S,B,L,E,hz,hc,hb,hr,hf,hm,hd,hn,h⟩⟩⟩

end MF01.Hermite19
