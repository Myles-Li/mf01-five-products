import NLA.MF01.JetLastZTerms19
import NLA.MF01.JetTriSquareData19

open IsLocalRing
namespace MF01.Hermite19.Jets.Cubic.Last
open JetRadix Tri.Square

def words (xs : Seq) := (List.range 20).flatMap fun i => xs.getD i []
def terms (xs : Tri Seq) := Tri.lift words xs
def f1 := terms system.r19
def f2 := terms system.r21
def f3 := terms system.r25

structure Single (n : ℕ) (f : Terms) (A Z B : List Tag) : Prop where
  ok : (f.all fun t => decide (allowed n 15 t))=true
  lowA : f.filterMap (ruleA n)=A
  lowZ : f.filterMap (ruleLast n)=Z
  lowB : f.filterMap (ruleB n)=B

lemma Single.each {n : ℕ} {f : Terms} {A Z B : List Tag} (h : Single n f A Z B) :
    ∀ t ∈ f, allowed n 15 t := by
  simpa only [List.all_eq_true,decide_eq_true_eq] using h.ok

abbrev Tags := Tri (List Tag)
def Signs (n : ℕ) (f : Tri Terms) (A Z B : Tags) :=
  Single n f.c A.c Z.c B.c ∧ Single n f.x A.x Z.x B.x ∧ Single n f.y A.y Z.y B.y

def read3 {R : Type*} [CommRing R] (z a b v : R) (f : Tri Terms) :=
  read z a b f.c+v*read z a b f.x+v^2*read z a b f.y

def stamp {F : Type*} [Field F] (v : F) (pt : ℕ → F) (x : Tags) :=
  trace pt x.c+v*trace pt x.x+v^2*trace pt x.y

variable {V : ValuationSubring K}
local notation "π" => residue V

lemma stamp_layer {f : Tri Terms} {z a b d v : V} {pt : ℕ → ResidueField V} {x : Tags}
    (h0 : layer d (read z a b f.c) (trace pt x.c))
    (h1 : layer d (read z a b f.x) (trace pt x.x))
    (h2 : layer d (read z a b f.y) (trace pt x.y)) :
    layer d (read3 z a b v f) (stamp (π v) pt x) := by
  unfold stamp
  rw [← map_pow π v 2]
  exact (h0.add (h1.mul v)).add (h2.mul (v^2))

lemma pair_mul {r s x : V} {a b : ResidueField V} (h : pairLayer r s x a b) (v : V) :
    pairLayer r s (v*x) (π v*a) (π v*b) := by
  obtain ⟨u,w,hx,rfl,rfl⟩ := h
  exact ⟨v*u,v*w,by rw [hx];ring,map_mul _ _ _,map_mul _ _ _⟩

lemma stamp_pair {f : Tri Terms} {z a b d e v : V} {p q : ℕ → ResidueField V} {x : Tags}
    (h0 : pairLayer d e (read z a b f.c) (trace p x.c) (trace q x.c))
    (h1 : pairLayer d e (read z a b f.x) (trace p x.x) (trace q x.x))
    (h2 : pairLayer d e (read z a b f.y) (trace p x.y) (trace q x.y)) :
    pairLayer d e (read3 z a b v f) (stamp (π v) p x) (stamp (π v) q x) := by
  unfold stamp
  rw [← map_pow π v 2]
  exact (h0.add (pair_mul h1 v)).add (pair_mul h2 (v^2))

end MF01.Hermite19.Jets.Cubic.Last
