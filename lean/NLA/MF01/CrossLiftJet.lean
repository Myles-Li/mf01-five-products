import NLA.MF01.CrossLiftVariation

/-! A first-order scalar carries both a value and its variation.
    The same read and quad functions will be used for the actual
    variation, for linear combinations, and for the formal tables. -/
namespace MF01.LastGate.CrossLift

structure Jet (R : Type*) where
  val : R
  var : R

instance {R : Type*} [Add R] : Add (Jet R) :=
  ⟨fun a b => ⟨a.val+b.val,a.var+b.var⟩⟩
instance {R : Type*} [Sub R] : Sub (Jet R) :=
  ⟨fun a b => ⟨a.val-b.val,a.var-b.var⟩⟩
instance {R : Type*} [Add R] [Mul R] : Mul (Jet R) :=
  ⟨fun a b => ⟨a.val*b.val,a.var*b.val+a.val*b.var⟩⟩
instance {R : Type*} [OfNat R 2] [OfNat R 0] : OfNat (Jet R) 2 :=
  ⟨⟨2,0⟩⟩

def jet {R : Type*} (a b : ℕ → R) (i : ℕ) : Jet R := ⟨a i,b i⟩

@[ext] structure Four (R : Type*) where
  fst : R
  snd : R
  left : R
  right : R

def out {R : Type*} [Mul R] [Add R] [Sub R] [OfNat R 2] (b m p : ℕ → R) : Four R :=
  let t := read b p
  let q := quad b m t
  ⟨t.first,t.second,q.1,q.2⟩

def vary {R : Type*} [Mul R] [Add R] [Sub R] [OfNat R 2] [OfNat R 0]
    (b m p db dm dp : ℕ → R) : Four R :=
  let v := out (jet b db) (jet m dm) (jet p dp)
  ⟨v.fst.var,v.snd.var,v.left.var,v.right.var⟩

section
variable {R S : Type*} [Mul R] [Add R] [Sub R] [OfNat R 2]
    [Mul S] [Add S] [Sub S] [OfNat S 2]

structure Transfer (L : R → S → Prop) : Prop where
  two : L 2 2
  add : ∀ {a b c d}, L a c → L b d → L (a+b) (c+d)
  sub : ∀ {a b c d}, L a c → L b d → L (a-b) (c-d)
  mul : ∀ {a b c d}, L a c → L b d → L (a*b) (c*d)

lemma Transfer.eval {L : R → S → Prop} (h : Transfer L)
    {b m p : ℕ → R} {u v w : ℕ → S}
    (hb : ∀ i, L (b i) (u i)) (hm : ∀ i, L (m i) (v i)) (hp : ∀ i, L (p i) (w i)) :
    L (out b m p).fst (out u v w).fst ∧ L (out b m p).snd (out u v w).snd ∧
    L (out b m p).left (out u v w).left ∧ L (out b m p).right (out u v w).right := by
  have h4 : L (read b p).t4 (read u w).t4 := hp 12
  have h3 : L (read b p).t3 (read u w).t3 := h.sub (hp 11) (h.mul (hb 7) h4)
  have h2 : L (read b p).t2 (read u w).t2 :=
    h.sub (h.sub (hp 10) (h.mul (hb 6) h4)) (h.mul (hb 7) h3)
  have h1 : L (read b p).t1 (read u w).t1 :=
    h.sub (h.sub (h.sub (hp 9) (h.mul (hb 5) h4)) (h.mul (hb 6) h3)) (h.mul (hb 7) h2)
  have hi (i : ℕ) := h.sub (h.sub (h.sub (h.sub (hp (i+4))
    (h.mul (hb i) h4)) (h.mul (hb (i+1)) h3)) (h.mul (hb (i+2)) h2)) (h.mul (hb (i+3)) h1)
  have hk := h.mul h4 h4
  have hf := h.sub (h.add (h.mul (h.mul h.two h2) h4) (h.mul h3 h3)) (h.mul (hb 6) hk)
  have hg := h.sub (h.add (h.mul (h.mul h.two h1) h4)
    (h.mul (h.mul h.two h2) h3)) (h.mul (hb 5) hk)
  have ha := h.sub (h.add (h.mul (h.mul h.two h1) h3) (h.mul h2 h2)) (h.mul (hb 4) hk)
  have ht := h.sub (h.mul (h.mul h.two h1) h2) (h.mul (hb 3) hk)
  exact ⟨h.sub (h.mul h.two h3) (h.mul (hb 7) h4),h.sub (hi 3) (h.mul (hb 7) (hi 4)),
    h.sub hg (h.mul (hm 5) hf),h.sub (h.sub (h.mul h.two ht) (h.mul (hb 7) ha))
      (h.mul (h.sub (h.mul h.two (hm 3)) (h.mul (hb 7) (hm 4))) hf)⟩
end

end MF01.LastGate.CrossLift
