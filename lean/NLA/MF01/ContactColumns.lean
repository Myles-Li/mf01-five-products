import NLA.MF01.ContactCross
open Polynomial
namespace MF01.LastGate.ContactLift.Single
open CrossLift
variable {F : Type*} [Field F] {S A B H N L E : F[X]}

structure Split (B A L E : F[X]) : Prop where
  quot : A=B*L+E
  zero : L.coeff 0=0
  low : E.natDegree≤8

variable {l e : Vec F[X]}
def Columns (B H N : F[X]) (l e : Vec F[X]) : Prop :=
  Split B (J F) l.x e.x ∧ Split B H l.y e.y ∧ Split B N l.z e.z

lemma Columns.combine (h : Columns B H N l e) (v : Vec F) :
    Split B (v.mix ⟨J F,H,N⟩) (v.mix l) (v.mix e) := by
  obtain ⟨h1,h2,h3⟩ := h
  constructor
  · unfold Vec.mix
    dsimp only
    rw [h1.quot,h2.quot,h3.quot]
    ring
  · simp only [Vec.mix,coeff_add,coeff_C_mul,h1.zero,h2.zero,h3.zero,mul_zero,add_zero]
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    ((natDegree_C_mul_le _ _).trans h1.low) ((natDegree_C_mul_le _ _).trans h2.low))
    ((natDegree_C_mul_le _ _).trans h3.low)

lemma Split.unique {L' E' : F[X]} (h : Split B A L E) (hb : B.natDegree=8)
    (h' : Tail S B A L' E') : L=L' ∧ E=E' := by
  have hl : L=L' := by
    apply sub_eq_zero.mp
    apply positive_unique hb
    · rw [coeff_sub,h.zero,h'.zeroL,sub_zero]
    rw [mul_sub,show B*L-B*L'=E'-E by linear_combination h'.equation-h.quot]
    exact (natDegree_sub_le _ _).trans (max_le h'.degE h.low)
  have he := h.quot.symm.trans h'.equation
  rw [hl] at he
  exact ⟨hl,add_left_cancel he⟩

noncomputable def high (B P : F[X]) := 2*P.coeff 3-B.coeff 7*P.coeff 4
noncomputable def low (B P : F[X]) := P.coeff 7-B.coeff 7*P.coeff 8

noncomputable def weight (B : F[X]) (l e : Vec F[X]) :=
  Vec.cross (l.fmap (high B)) (e.fmap (low B))

lemma read_high (B : F[X]) (v : Vec F) (l : Vec F[X]) :
    v.dot (l.fmap (high B))=high B (v.mix l) := by
  simp only [Vec.dot,Vec.mix,Vec.fmap,high,coeff_add,coeff_C_mul]
  ring

lemma read_low (B : F[X]) (v : Vec F) (e : Vec F[X]) :
    v.dot (e.fmap (low B))=low B (v.mix e) := by
  simp only [Vec.dot,Vec.mix,Vec.fmap,low,coeff_add,coeff_C_mul]
  ring

theorem Columns.force (h : Columns B H N l e) (hb : B.natDegree=8)
    (ha : Three H N A) (ht : Tail S B A L E) :
    Pass S B ((weight B l e).mix l) ((weight B l e).mix e) := by
  obtain ⟨x,y,z,hn,rfl⟩ := ha
  let v : Vec F := ⟨x,y,z⟩
  obtain ⟨hl,he⟩ := (h.combine v).unique hb ht
  have hp : v.dot (l.fmap (high B))=0 := by
    rw [read_high,hl,high,ht.skewL,sub_self]
  have hq : v.dot (e.fmap (low B))=0 := by
    rw [read_low,he,low,ht.skewE,sub_self]
  obtain ⟨t,hv⟩ := v.proportional _ _ hn hp hq
  rw [weight,hv,Vec.mix_mul,Vec.mix_mul,hl,he]
  exact pass_scale ht t

end MF01.LastGate.ContactLift.Single
