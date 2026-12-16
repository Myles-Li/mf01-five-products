import NLA.MF01.TripleRoots

/-! Two short divisibility tests establish the exact range of the
first local terms, with no expansion of either series. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f}
local notation "π" => residue V

lemma Roots.four (r : Roots g) : (X-1)^4∣r.T.map π := by
  have h := (pow_dvd_pow _ (by decide : 4≤10)).trans r.high
  exact coprime01.symm.pow.dvd_of_dvd_mul_left ((dvd_sub_right f.right).mp h)

lemma Roots.lower_order (r : Roots g) {i : ℕ} (hi : i≤5) :
    (X-1)^i∣r.D.map π ↔ (X-1)^i∣f.J.map π := by
  have h := (pow_dvd_pow _ hi).trans r.low
  constructor
  · exact fun hd => (dvd_sub_left (dvd_mul_of_dvd_right hd (X^6))).mp h
  exact fun hj => coprime01.symm.pow.dvd_of_dvd_mul_left ((dvd_sub_right hj).mp h)

lemma Roots.not_four (r : Roots g) : ¬(X-1)^4∣r.D.map π := by
  intro he
  have h := coprime01.pow.mul_dvd f.leftJ ((r.lower_order (by decide : 4≤5)).mp he)
  have hn := (natDegree_le_of_dvd h f.liveJ).trans f.boundJ
  rw [(monic_X.pow 3).natDegree_mul ((y_monic _).pow 4),natDegree_X_pow,deg_right] at hn
  exact (by decide : ¬3+4≤6) hn

variable [CharP (ResidueField V) 13]

lemma Frame.fifth (f : Frame c) (hy : (X-1)^5∣f.A.map π+C (π f.u)) : π f.u=0 := by
  have hb : (X-1)^5∣c.reduce.B := by
    change (X-1)^5∣c.B.map π
    rw [f.octic];exact dvd_mul_left _ _
  have ha : (X-1)^5∣f.A.map π-C (π f.u)*(X^3*v (ResidueField V)) := by
    rw [← f.rem,rem8,f.tail.equation]
    convert dvd_mul_of_dvd_left hb (f.L.map π+C ((f.E.map π).coeff 8)) using 1
    ring
  have hd : (X-1)^5∣(X-1)^4*(C (π f.u)*(1+4*X+10*X^2)) := by
    convert dvd_sub hy ha using 1
    unfold v;ring
  rw [show (5:ℕ)=4+1 by decide,pow_add,pow_one,mul_dvd_mul_iff_left (pow_ne_zero 4 one_ne_X),
    ← map_one (C : ResidueField V →+* (ResidueField V)[X]),dvd_iff_isRoot,IsRoot] at hd
  have hp := Outer.thirteen (R:=ResidueField V)
  have hh : π f.u*2=0 := by
    simp only [eval_mul,eval_add,eval_C,eval_pow,eval_X,eval_ofNat] at hd
    linear_combination hd-π f.u*hp
  exact (mul_eq_zero.mp hh).resolve_right two_unit13

lemma Roots.five (r : Roots g) : (X-1)^5∣r.T.map π ↔ π f.u=0 := by
  have h := (pow_dvd_pow _ (by decide : 5≤10)).trans r.high
  constructor
  · intro ht
    exact f.fifth ((dvd_sub_left (dvd_mul_of_dvd_right ht (X^12))).mp h)
  intro hu
  obtain ⟨z,-,hz⟩ := f.delayed hu
  rw [hu,map_zero,add_zero,hz] at h
  have hp := (dvd_sub_right (dvd_mul_of_dvd_left (dvd_mul_left ((X-1)^5) (C z*X^6)) (X+4))).mp h
  exact coprime01.symm.pow.dvd_of_dvd_mul_left hp

lemma Roots.not_six (r : Roots g) : ¬(X-1)^6∣r.T.map π := by
  intro ht
  have hu := r.five.mp ((pow_dvd_pow _ (by decide : 5≤6)).trans ht)
  obtain ⟨z,hz,hA⟩ := f.delayed hu
  have h := (pow_dvd_pow _ (by decide : 6≤10)).trans r.high
  have hh := (dvd_sub_left (dvd_mul_of_dvd_right ht (X^12))).mp h
  rw [hu,map_zero,add_zero,hA,
    show C z*X^6*(X-1)^5*(X+4)=(X-1)^5*(C z*X^6*(X+4)) by ring,
    show (6:ℕ)=5+1 by decide,pow_add,pow_one,mul_dvd_mul_iff_left (pow_ne_zero 5 one_ne_X),
    ← map_one (C : ResidueField V →+* (ResidueField V)[X]),dvd_iff_isRoot,IsRoot] at hh
  have hn : (5:ResidueField V)≠0 := by
    exact_mod_cast (show ((5:ℕ):ResidueField V)≠0 from fun h => (by decide : ¬13∣5)
      ((CharP.cast_eq_zero_iff _ 13 5).mp h))
  norm_num at hh
  exact hn (hh.resolve_left hz)

end MF01.LastGate.ContactLift.Ends.Triple
