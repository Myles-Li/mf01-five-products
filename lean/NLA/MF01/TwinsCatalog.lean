import NLA.MF01.TwinsSextic

/-! The visible upper error leaves the cubic, the even quartic,
or the normalized finite sextic family. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open CrossLift

section
variable {F : Type*} [Field F] [CharP F 13] {a b c d H : F} {P U : F[X]}

lemma Early.six (h : Early 1 b c d) (hd : d≠0) :
    ∃ x y : F, x≠0 ∧ y≠0 ∧ sixth x=0 ∧ y=recover x ∧
      b=4*x-4 ∧ c=1-3*x+2*y ∧ d=5*x*y ∧
      (four 1 b c d^7).coeff 10=planeT x y := by
  obtain ⟨x,y,hx,hy,hb,hc,hd'⟩ := h.normalize hd
  subst b c d
  obtain ⟨h9,h10,h11⟩ := plane_coeff x y
  have hu := (mul_eq_zero.mp (h9.symm.trans h.ninth)).resolve_left hy
  have ht := h10.symm.trans_ne h.tenth
  have hv := (mul_eq_zero.mp (h11.symm.trans (by simpa only [mul_one] using h.eleven))).resolve_left hy
  obtain ⟨hs,hr⟩ := solve_plane hx ht hu hv
  exact ⟨x,y,hx,hy,hs,hr,rfl,rfl,rfl,h10⟩

def EarlyCases (a b c d H : F) : Prop :=
  (d=0 ∧ line a b c=0 ∧ delta a b≠0 ∧ H= -4*delta a b^5) ∨
  (d≠0 ∧ a=0 ∧ c=0 ∧ b≠0 ∧ H= -2*b*(d-6*b^2)*(d+3*b^2)) ∨
  (d≠0 ∧ a≠0 ∧ ∃ x y : F, x≠0 ∧ y≠0 ∧ sixth x=0 ∧ y=recover x ∧
    b*(a⁻¹)^2=4*x-4 ∧ c*(a⁻¹)^3=1-3*x+2*y ∧ d*(a⁻¹)^4=5*x*y ∧
    H*(a⁻¹)^10= -2*planeT x y)

theorem Early.restrict (h : Early a b c d) (he : H= -2*(four a b c d^7).coeff 10) :
    EarlyCases a b c d H := by
  by_cases hd : d=0
  · subst d
    obtain ⟨hl,hm,hh⟩ := h.cubic
    exact .inl ⟨rfl,hl,hm,he.trans hh⟩
  right
  by_cases ha : a=0
  · subst a
    have hc := h.even
    subst c
    have hn := h.tenth
    rw [central10] at he hn
    exact .inl ⟨hd,rfl,rfl,fun h0 => hn (by rw [h0];ring),by linear_combination he⟩
  obtain ⟨x,y,hx,hy,hs,hr,hb,hc,hd',h10⟩ :=
    (h.scale ha).six (mul_ne_zero hd (pow_ne_zero _ (inv_ne_zero ha)))
  refine .inr ⟨hd,ha,x,y,hx,hy,hs,hr,hb,hc,hd',?_⟩
  have hl := stretch a b c d a⁻¹ 7 10
  rw [mul_inv_cancel₀ ha,h10] at hl
  rw [he,hl];ring

lemma Read.right_high (hr : Read P U (two a b) H 0) (hh : H≠0) :
    line a b 0=0 ∧ delta a b≠0 ∧ H= -4*delta a b^5 := by
  have hd : four a b 0 0=two a b := by simp [four]
  have he : (two a b^7).coeff 11+4*a*H=0 := by
    rw [hr.high,eleven_two,hr.ninth,mul_zero]
  rw [← hd] at hr he
  obtain ⟨hl,hv,hH⟩ := (hr.early hh he).cubic
  exact ⟨hl,hv,hr.high.trans hH⟩

end
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

variable [CharP (ResidueField V) 13] {z : Chart r} {H j : ResidueField V}

structure Catalog (z : Chart r) (H j : ResidueField V) : Prop extends Late z H j where
  early : H≠0 → j=0 ∧
    (∃ a b, Read (z.Q.map π) (z.W.map π) (two a b) H 0 ∧
      line a b 0=0 ∧ delta a b≠0 ∧ H= -4*delta a b^5) ∧
    ∃ a b c d, Read (z.P.map π) (z.U.map π) (four a b c d) H 0 ∧
      Early a b c d ∧ EarlyCases a b c d H

theorem Late.catalog (h : Late z H j) : Catalog z H j := by
  refine ⟨h,?_⟩
  intro hh
  have hj := (mul_eq_zero.mp h.separate).resolve_left hh
  subst j
  obtain ⟨u,v,hr⟩ := h.right.right
  obtain ⟨a,b,c,d,hl,h11⟩ := h.constraint
  rw [neg_zero] at hl
  have hp := hl.early hh h11
  exact ⟨rfl,⟨u,v,hr,hr.right_high hh⟩,a,b,c,d,hl,hp,hp.restrict hl.high⟩

def AllPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r) (H j : ResidueField V), Catalog z H j

theorem all_pairs (h : LatePair c) : AllPairs c := by
  obtain ⟨f,g,r,z,H,j,hh⟩ := h
  exact ⟨f,g,r,z,H,j,hh.catalog⟩

end MF01.LastGate.ContactLift.Ends.Twins
