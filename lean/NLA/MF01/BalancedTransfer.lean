import NLA.MF01.BalancedBranches

/-! Move the two residue tests to any extension field, in particular to
    an algebraic closure. The tests themselves are explicit hypotheses
    of after_tests only. No test is needed to establish from_candidate. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.Balanced

variable {F L : Type*} [Field F] [Field L]

lemma FrobRows.map {z h : F} {M : F[X]} (hf : FrobRows z h M) (f : F →+* L) :
    FrobRows (f z) (f h) (M.map f) := by
  obtain ⟨s,b,l,e,hr⟩ := hf.rows
  have ht := hr.map f f.injective
  simp only [frob,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,map_pow f] at ht
  exact ⟨hf.monic.map f,by rw [hf.monic.natDegree_map,hf.degree],_,_,_,_,ht⟩

lemma ExceptionalRows.map {w h : F} {M : F[X]} (hf : ExceptionalRows w h M) (f : F →+* L) :
    ExceptionalRows (f w) (f h) (M.map f) := by
  obtain ⟨s,b,l,e,hr⟩ := hf.rows
  have ht := hr.map f f.injective
  simp only [exceptional,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow] at ht
  exact ⟨(map_ne_zero f).mpr hf.nonzero,hf.monic.map f,
    by rw [hf.monic.natDegree_map,hf.degree],_,_,_,_,ht⟩

variable {K : Type*} [Field K] [CharZero K] {V : ValuationSubring K}
  [CharP (ResidueField V) 13]
local notation "π" => residue V

omit [CharZero K] in
lemma Both.collapse {c : LocalData V 13 13} {d k : V} (h : Both c d k) :
    g c∉V ↔ π (c.z*d)=0 ∧ (c.Q.scaleRoots d).map π=X^6 := by
  rcases h.cases with hi|he
  · obtain ⟨rfl,_,hg,_,_,hn⟩ := hi
    rw [mul_one,scaleRoots_one]
    exact ⟨fun e => (e hg).elim,fun e => (hn.elim (· e.1) (· e.2)).elim⟩
  obtain ⟨_,_,hg,_,_,_,_,_,_,hz,_,hq,_⟩ := he
  exact ⟨fun _ => ⟨hz,hq⟩,fun _ => hg⟩

/-- Conditional splice for the two remaining residue-field tests.
    The resulting regular rows remain available for classifying the sextic. -/
theorem after_tests (c : LocalData V 13 13) (f : ResidueField V →+* L)
    (v169 : ∀ (w h : L) M, ExceptionalRows w h M → False)
    (frob13 : ∀ (z h : L) M, FrobRows z h M → h=0) :
    Regular c ∧ v c=0 ∧ γ c=0 ∧ π (A c)=0 ∧ π (B c)=0 ∧ π c.t=0 ∧
    (π c.z≠0 ∨ c.Q.map π≠X^6) ∧ FrobRows (π c.z) 0 (c.Q.map π) := by
  rcases alternatives c with hr|he
  · obtain ⟨hv,hn,_,hf⟩ := hr
    have hg : γ c=0 := (map_eq_zero f).mp (frob13 _ _ _ (hf.map f))
    have ht := (reduced_U c).2
    rw [hg,zero_mul] at ht
    rw [hg] at hf
    exact ⟨regular c hv,hv,hg,(mod_A c).mpr hv,hg,ht,
      hn.imp_right (fun h => h.resolve_left (not_not.mpr hg)),hf⟩
  exact (v169 _ _ _ (he.2.2.2.2.map f)).elim

end MF01.LastGate.Balanced
