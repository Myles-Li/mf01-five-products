import NLA.MF01.CollisionWitness13

open Polynomial
namespace MF01.Seven.Big
open Digits13.Weighted Digits13.Weighted.Expr Ix LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ} {r : Core F a b}

omit [CharP F 13] in
lemma zero_from_row {x : Ix → F} {w : ℕ} {t : Block} {f : Expr Ix} {c : Cell}
    (ht : Valid x 120 w t) (hc : report f=c) (hf : ev x f=0) :
    Good (grade x) (2^120) (times (t.cell w) c) 0 := by
  obtain ⟨y,hy⟩ := ht.good
  have hr : Good (grade x) (2^120) (report f) (ev x f) := good x 120 f
  rw [hc,hf] at hr
  simpa only [mul_zero] using hy.mul hr

lemma seventeenth_power {x : Ix → F} (h : Input r x entries) : (x x7)^17=0 := by
  obtain ⟨ha,hb,hc,hd,he⟩ := h.five
  have a9 := zero_from_row (valid9 x) read_p10_9 (p10_9_eq.symm ▸ ha)
  have a17 := zero_from_row (valid17 x) read_p7_17 (p7_17_eq.symm ▸ hb)
  have a18 := zero_from_row (valid18 x) read_p7_18 (p7_18_eq.symm ▸ hc)
  have a21 := zero_from_row (valid21 x) (read_g1.trans packed_rows.1) (g1_eq.symm ▸ hd)
  have a25 := zero_from_row (valid25 x) (read_h5.trans packed_rows.2.1) (h5_eq.symm ▸ he)
  have a82 := zero_from_row (valid82 x) (read_delta.trans packed_rows.2.2) (delta_eq.symm ▸ h.det)
  have t := opposite_ok x
  have hh := (((((a9.add a17).add a18).add a21).add a25).add a82).add t
  simp only [zero_add] at hh
  exact neg_eq_zero.mp (zero x (r:=witness) hh checked)

def point (U : F[X]) : Ix → F
  | x2 => U.coeff 2
  | x3 => U.coeff 3
  | x4 => U.coeff 4
  | x5 => U.coeff 5
  | x6 => U.coeff 6
  | x7 => U.coeff 7

omit [CharP F 13] in
lemma reconstruct {U : F[X]} (hu : U.natDegree≤7)
    (h0 : U.coeff 0=1) (h1 : U.coeff 1=0) :
    series (point U) entries=U := by
  ext i
  rw [entry_series]
  by_cases hi : i≤7
  · interval_cases i <;> simp [entries,List.getD,point,h0,h1]
  rw [coeff_eq_zero_of_natDegree_lt (hu.trans_lt (lt_of_not_ge hi)),List.getD,
    List.getElem?_eq_none (show entries.length ≤ i from by
      rw [show entries.length=8 by rfl];omega)]
  exact ev_zero _

theorem drop (hd : r.d=0) (hu : r.top.natDegree≤7)
    (h1 : r.top.coeff 1=0) :
    r.top.coeff 7=0 := by
  have h : Input r (point r.top) entries :=
    ⟨hd,h1,hu,reconstruct hu r.top_const h1⟩
  exact eq_zero_of_pow_eq_zero (seventeenth_power h)

end MF01.Seven.Big

namespace MF01.LastGate.Core
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

theorem collision_first (r : Core F a b) (hd : r.d=0) (hu : r.top.natDegree=7) :
    r.top.coeff 1≠0 := by
  intro he
  have hz := Seven.Big.drop hd hu.le he
  have hn : r.top≠0 := by intro hh;rw [hh,natDegree_zero] at hu;contradiction
  rw [←hu] at hz
  exact (leadingCoeff_ne_zero.mpr hn) hz

end MF01.LastGate.Core
