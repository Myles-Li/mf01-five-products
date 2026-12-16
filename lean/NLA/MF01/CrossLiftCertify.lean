import NLA.MF01.CrossLiftWitness

open Polynomial
namespace MF01.LastGate.CrossLift.Cert
open Digits13 Digits13.Form

structure Witness (l u : Form) : Prop where
  valid : ∃ (b : Box) (k : ℕ) (q : Form), modEq b k l u q=true

variable {F : Type*} [Field F] [CharP F 13] {r : F}

lemma Witness.pol {l u : Form} (h : Witness l u) (hr : ev r 0 0 Simple.gate=0) :
    image r l=image r u := by
  obtain ⟨⟨_,_,_,he⟩⟩ := h
  exact reduce r hr he

lemma Witness.num {l : Form} {n : ℕ} (h : Witness l (OfNat.ofNat n))
    (hr : ev r 0 0 Simple.gate=0) : ev r 0 0 l=(n:F) := by
  obtain ⟨⟨_,_,_,he⟩⟩ := h
  have hh := Form.same r 0 0 he
  rw [ev_add,ev_mul,hr,zero_mul,add_zero,ev_nat] at hh
  exact hh

namespace Column
variable (s : Column)

structure Verify (n i j l k : ℕ) : Prop where
  deg : s.h.length≤2 ∧ s.da.length≤13 ∧ s.db.length≤8 ∧ s.low.length≤13 ∧ s.rem.length≤7
  high : Witness (X₃^13*(book s.dm-2*(book d*book s.h))) (row s.dg*(2*(book d*book a)-1))
  mid : Witness (X₃^13*(2*(book s.h*book a+book d*book s.da))+row s.dg*book p)
    (book s.low+X₃^26*book s.top)
  root : Witness (2*(book b*book s.db)-(X₃^13*book s.h+row s.dg*book a))
    (book s.rem+OfNat.ofNat n*X₃^7)
  gap : Witness (2*(book a*book s.da)-(row s.df*(book w*book m)+
      row fac*((row s.dy*book v)*book m+book w*book s.dm+row s.dg*book t)))
    (book s.dp)
  fst : Witness s.result.fst (OfNat.ofNat i)
  snd : Witness s.result.snd (OfNat.ofNat j)
  left : Witness s.result.left (OfNat.ofNat l)
  right : Witness s.result.right (OfNat.ofNat k)

lemma checked {n i j l k : ℕ} (hr : ev r 0 0 Simple.gate=0) (hV : s.Verify n i j l k) :
    s.Check r (n:F) ⟨i,j,l,k⟩ := by
  refine ⟨hV.deg,?_,?_,?_,?_,hV.fst.num hr,hV.snd.num hr,hV.left.num hr,hV.right.num hr⟩
  · have he := hV.high.pol hr
    simp only [i_mul,i_sub,i_row,i_book,i_num r 2,i_pow,i_one,i_x] at he
    exact he
  · have he := hV.mid.pol hr
    simp only [i_add,i_mul,i_row,i_book,i_num r 2,i_pow,i_x] at he
    exact he
  · have he := hV.root.pol hr
    simp only [i_add,i_sub,i_mul,i_row,i_book,i_num r 2,i_nat r n,i_pow,i_x] at he
    exact he
  have he := hV.gap.pol hr
  simp only [i_add,i_mul,i_row,i_book,i_num r 2,i_sub] at he
  simp only [model,Base.variation,motionAt,get_even hr,get_vel hr,get_odd hr]
  exact he

lemma verified {n i j l k : ℕ} (hr : ev r 0 0 Simple.gate=0) (hV : s.Verify n i j l k) :
    ∃ u, Rel (model r) u (rows5 n ⟨i,j,l,k⟩) :=
  ⟨_,_,_,_,s.slope hr (s.checked hr hV),rfl,rfl⟩

end Column
end MF01.LastGate.CrossLift.Cert
