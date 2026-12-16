import NLA.MF01.JetDifference19

/-! A polynomial version of the first-order comparison. -/
open Polynomial IsLocalRing
namespace MF01.JetDifference

variable {R : Type*} [CommRing R] [IsLocalRing R]
local notation "π" => residue R

def FirstP (d : R) (f g : R[X]) (v : (ResidueField R)[X]) : Prop :=
  ∀ i, First d (f.coeff i) (g.coeff i) (v.coeff i)

lemma First.scalar_zero [NoZeroDivisors R] {d r : R} {a : ResidueField R}
    (h : First d r r a) (hd : d ≠ 0) : a=0 := by
  obtain ⟨u,hu,rfl⟩ := h
  rw [sub_self] at hu
  rw [(mul_eq_zero.mp hu.symm).resolve_left hd,map_zero]

namespace FirstP

variable {d : R} {f g p q : R[X]} {v w : (ResidueField R)[X]}

lemma const (d : R) (f : R[X]) : FirstP d f f 0 := by
  intro i
  rw [coeff_zero]
  exact First.const _ _

lemma same (h : FirstP d f g v) (hd : π d=0) : f.map π=g.map π := by
  ext i
  rw [coeff_map,coeff_map,(h i).same hd]

lemma add (h : FirstP d f g v) (k : FirstP d p q w) : FirstP d (f+p) (g+q) (v+w) := by
  intro i
  rw [coeff_add,coeff_add,coeff_add]
  exact (h i).add (k i)

lemma sub (h : FirstP d f g v) (k : FirstP d p q w) : FirstP d (f-p) (g-q) (v-w) := by
  intro i
  rw [coeff_sub,coeff_sub,coeff_sub]
  exact (h i).sub (k i)

lemma mul (h : FirstP d f g v) (k : FirstP d p q w) (hd : π d=0) :
    FirstP d (f*p) (g*q) (v*q.map π+g.map π*w) := by
  intro n
  rw [coeff_mul,coeff_mul,coeff_add,coeff_mul,coeff_mul,← Finset.sum_add_distrib]
  apply First.sum
  intro ij _
  rw [coeff_map,coeff_map]
  exact (h _).mul (k _) hd

lemma square (h : FirstP d f g v) (hd : π d=0) :
    FirstP d (f^2) (g^2) (2*g.map π*v) := by
  rw [sq,sq,show 2*g.map π*v=v*g.map π+g.map π*v by ring]
  exact h.mul h hd

lemma mul_right (h : FirstP d f g v) (q : R[X]) (hd : π d=0) :
    FirstP d (f*q) (g*q) (v*q.map π) := by
  simpa only [mul_zero,add_zero] using h.mul (const d q) hd

lemma mul_left (h : FirstP d f g v) (q : R[X]) (hd : π d=0) :
    FirstP d (q*f) (q*g) (q.map π*v) := by
  simpa only [zero_mul,zero_add] using (const d q).mul h hd

lemma zero_of_low {I : Ideal R} (h : FirstP d f g v) (hd : d∉I)
    {n : ℕ} (hv : v.natDegree ≤ n)
    (hI : ∀ i, i ≤ n → f.coeff i-g.coeff i ∈ I) : v=0 := by
  ext i
  rw [coeff_zero]
  by_cases hi : i ≤ n
  · exact (h i).zero_mod hd (hI i hi)
  exact coeff_eq_zero_of_natDegree_lt (hv.trans_lt (by omega))

lemma degree [NoZeroDivisors R] (h : FirstP d f g v) (hd : d≠0)
    {n : ℕ} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) : v.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  have h' := h i
  rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi),coeff_eq_zero_of_natDegree_lt
    (hg.trans_lt hi)] at h'
  exact h'.scalar_zero hd

lemma rigid [NoZeroDivisors R] (h : FirstP d f g v) (hd : d≠0)
    {i : ℕ} (hfg : f.coeff i=g.coeff i) : v.coeff i=0 := by
  have hi := h i
  rw [hfg] at hi
  exact hi.scalar_zero hd

end FirstP

lemma mapped_direction {d : R} {f g : R[X]} (h : ∀ i, d ∣ f.coeff i-g.coeff i) :
    ∃ v : (ResidueField R)[X], FirstP d f g v := by
  have he : C d ∣ f-g := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub]
    exact h i
  obtain ⟨u,hu⟩ := he
  refine ⟨u.map π,fun i => ⟨u.coeff i,?_,(coeff_map _ _).symm⟩⟩
  rw [← coeff_sub,hu,coeff_C_mul]

end MF01.JetDifference
