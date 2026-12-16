import NLA.MF01.Peeling

/-! Necessary high rows and the last common quadratic condition.
    The projection is encoded by a low-degree remainder after subtracting B. -/

open Polynomial

namespace MF01

def Low4 (c : ℝ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ 4 ∧ p.coeff 3 = c * p.coeff 4

/-- For a polynomial of degree at most eight, subtract its multiple of B.
    Membership in Low4 then imposes the seventh, sixth, fifth and skew-third rows. -/
def Low8 (B p : ℝ[X]) : Prop :=
  p.natDegree ≤ 8 ∧ Low4 (B.coeff 7 / 2) (p - C (p.coeff 8) * B)

variable {U V T R : Set ℝ[X]} {S B Q Y p : ℝ[X]}

lemma Peel.seventh (h : Peel 1 V U B Q) : B.coeff 7 = 2 * Q.coeff 3 := by
  have hq : Q.natDegree = 4 := h.degree
  have he := h.monic.nextCoeff_mul h.monic
  rw [nextCoeff_of_natDegree_pos (by rw [h.monic.natDegree_mul h.monic,hq]; decide),
    nextCoeff_of_natDegree_pos (by omega), h.monic.natDegree_mul h.monic,hq] at he
  have hz := coeff_eq_zero_of_natDegree_lt (show (Q^2-B).natDegree < 7 from
    lt_of_le_of_lt h.basic_bound (by decide))
  rw [coeff_sub, sq, sub_eq_zero] at hz
  rw [← hz,two_mul]
  exact he

lemma Peel.low4 (h : Peel 1 V U B Q) (hq : Peel 0 U T Q Y)
    (hp : p ∈ U) : Low4 (B.coeff 7 / 2) p := by
  have ha := hq.prev.degree_bound (hq.lower _ hp)
  have hz := coeff_eq_zero_of_natDegree_lt (show (p - C (p.coeff 4)*Q).natDegree < 3 from
    lt_of_le_of_lt ha (by decide))
  rw [coeff_sub,coeff_C_mul,sub_eq_zero] at hz
  refine ⟨h.prev.degree_bound hp, ?_⟩
  rw [hz,h.seventh]
  ring

lemma Peel.low8 (h : Peel 1 V U B Q) (hq : Peel 0 U T Q Y)
    (hv : Program 3 V) (hp : p ∈ V) : Low8 B p :=
  ⟨hv.degree_bound hp, h.low4 hq (h.lower _ hp)⟩

lemma Peel.seventh_low (h : Peel 1 V U B Q) (hp : p ∈ V) :
    p.coeff 7 = B.coeff 7 * p.coeff 8 := by
  have ha := h.prev.degree_bound (h.lower _ hp)
  have hz := coeff_eq_zero_of_natDegree_lt (show (p - C (p.coeff 8)*B).natDegree < 7 from
    lt_of_le_of_lt ha (by decide))
  rw [coeff_sub,coeff_C_mul,sub_eq_zero] at hz
  rw [hz,mul_comm]

lemma Peel.square_low (h : Peel 1 V U B Q) (hq : Peel 0 U T Q Y)
    (hp : p ∈ U) : (p^2 - C ((p.coeff 4)^2)*B).natDegree ≤ 6 := by
  let a := p.coeff 4
  have hd : (p - C a*Q).natDegree ≤ 2 := hq.prev.degree_bound (hq.lower _ hp)
  have hd' : (p + C a*Q).natDegree ≤ 4 :=
    natDegree_add_le_of_degree_le (h.prev.degree_bound hp)
      ((natDegree_C_mul_le _ _).trans h.degree.le)
  rw [show p^2 - C ((p.coeff 4)^2)*B =
    (p - C a*Q) * (p + C a*Q) + C (a^2) * (Q^2-B) by
      dsimp [a]; rw [map_pow]; ring]
  exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le hd hd')
    ((natDegree_C_mul_le _ _).trans (h.basic_bound.trans (by decide)))

/-- Remove the constant from the positive-degree quotient. The change in
    the remainder uses only earlier generators, even for k = 0. -/
lemma Peel.center_last (h : Peel 3 R T p S) (hs : Peel 2 T V S B)
    (hb : Peel 1 V U B Q) :
    ∃ (k : ℝ) (A W : ℝ[X]), A ∈ U ∧ A.coeff 0 = 0 ∧ W ∈ V ∧
      S^2-p = C (k^2) * (B^2-S) + C (2*k) * B * A + A^2 + W := by
  obtain ⟨k,D,W,hD,hW,he⟩ := h.expand hs hb
  let s := D.coeff 0
  let A := D - C s
  let P := W + C ((2*k)*s)*B + C (s+s)*A + C (s^2)
  have hA : A ∈ U := hb.prev.sub_mem hD (hb.prev.const_mem s)
  have hP : P ∈ V := hs.prev.add_mem
    (hs.prev.add_mem (hs.prev.add_mem hW (hs.prev.scale_mem _ hs.mem))
      (hs.prev.scale_mem _ (hb.reuse hA))) (hs.prev.const_mem _)
  refine ⟨k,A,P,hA,by simp [A,s],hP,?_⟩
  rw [he]
  dsimp [P,A]
  rw [map_mul C (2*k),map_add,map_pow C s]
  ring

lemma Peel.last_rows (hs : Peel 2 T V S B) (hb : Peel 1 V U B Q)
    (hq : Peel 0 U R Q Y) {A W : ℝ[X]} (hA : A ∈ U) (hW : W ∈ V) (k : ℝ) :
    let E := C (k^2) * (B^2-S) + A^2 + W
    E.natDegree ≤ 8 ∧ E.coeff 7 = B.coeff 7 * E.coeff 8 := by
  intro E
  have hj : (B^2-S).natDegree ≤ 6 := hs.strong_bound hb hq
  let P := C ((A.coeff 4)^2)*B + W
  have hp : P ∈ V := hs.prev.add_mem (hs.prev.scale_mem _ hs.mem) hW
  have hr : (E - P).natDegree ≤ 6 := by
    rw [show E - P = C (k^2)*(B^2-S) + (A^2-C ((A.coeff 4)^2)*B) by dsimp [E,P]; ring]
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hj)
      (hb.square_low hq hA)
  have hdeg : P.natDegree ≤ 8 := hs.prev.degree_bound hp
  have h7 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr (by decide : 6 < 7))
  have h8 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr (by decide : 6 < 8))
  rw [coeff_sub,sub_eq_zero] at h7 h8
  constructor
  · rw [← sub_add_cancel E P]
    exact natDegree_add_le_of_degree_le (hr.trans (by decide)) hdeg
  · rw [h7,h8,hb.seventh_low hp]

/-- Necessary equations for the degree-32 polynomial divided by its
    leading coefficient. The final Low8 condition encodes the three
    simultaneous quadratic equations after removal of the top multiple. -/
structure Rows (P S B L E : ℝ[X]) (w : ℝ) : Prop where
  monicP : P.Monic
  degreeP : P.natDegree = 32
  monicS : S.Monic
  degreeS : S.natDegree = 16
  monicB : B.Monic
  degreeB : B.natDegree = 8
  boundG : (S^2-P).natDegree ≤ 12
  boundJ : (B^2-S).natDegree ≤ 6
  fourth : ∃ D : ℝ[X], Low4 (B.coeff 7 / 2) D ∧
    Low4 (B.coeff 7 / 2) ((B^2-S) - (D^2-C ((D.coeff 4)^2)*B))
  quotient : S^2-P = B*L+E
  lowL : Low4 (B.coeff 7 / 2) L
  zeroL : L.coeff 0 = 0
  boundE : E.natDegree ≤ 8
  seventhE : E.coeff 7 = B.coeff 7 * E.coeff 8
  nonneg : 0 ≤ w
  degenerate : w = 0 → L = 0
  common : Low8 B (C (4*w^2)*(B^2-S) - C (4*w)*E + L^2)

lemma Program.rows (h : Program 5 V) (hp : p ∈ V) (hm : p.Monic) (hd : p.natDegree = 32) :
    ∃ (S B L E : ℝ[X]) (w : ℝ), Rows p S B L E w := by
  obtain ⟨V4,S,h5⟩ := h.peel hp hm hd
  obtain ⟨V3,B,h4⟩ := h5.prev.peel h5.mem h5.monic h5.degree
  obtain ⟨V2,Q,h3⟩ := h4.prev.peel h4.mem h4.monic h4.degree
  obtain ⟨V1,Y,h2⟩ := h3.prev.peel h3.mem h3.monic h3.degree
  obtain ⟨k,A,W,hA,h0,hW,he⟩ := h5.center_last h4 h3
  let L := C (2*k)*A
  let E := C (k^2)*(B^2-S) + A^2 + W
  obtain ⟨hE,h7⟩ := h4.last_rows h3 h2 hA hW k
  have hL : L ∈ V2 := h3.prev.scale_mem _ hA
  refine ⟨S,B,L,E,k^2,hm,hd,h5.monic,h5.degree,h4.monic,h4.degree,
    h5.strong_bound h4 h3,h4.strong_bound h3 h2,?_,?_,h3.low4 h2 hL,?_,hE,h7,
    sq_nonneg _,?_,?_⟩
  · obtain ⟨D,R,hD,hR,hdD,hdR,hJ⟩ := h4.residual
    refine ⟨D,h3.low4 h2 (h3.smaller hD hdD),?_⟩
    rw [hJ,show 2^2 = (4:ℕ) by decide,add_sub_cancel_left]
    exact h3.low4 h2 (h3.smaller hR hdR)
  · rw [he]
    dsimp [L,E]
    ring
  · rw [show L = C (2*k)*A from rfl,coeff_C_mul,h0,mul_zero]
  · intro hk
    have hk' : k = 0 := sq_eq_zero_iff.mp hk
    simp [L,hk']
  · apply h3.low8 h2 h4.prev
    have h4k : C ((4:ℝ)*(k^2)^2) = C (4*k^2) * C (k^2) := by
      rw [← map_mul]
      congr 1
      ring
    have h2k : (C (2*k))^2 = C (4*k^2) := by
      rw [← map_pow]
      congr 1
      ring
    rw [show C (4*(k^2)^2)*(B^2-S) - C (4*k^2)*E + L^2 =
      -(C (4*k^2)*W) by dsimp [L,E]; rw [h4k,mul_pow,h2k]; ring]
    exact h4.prev.neg_mem (h4.prev.scale_mem _ hW)

end MF01
