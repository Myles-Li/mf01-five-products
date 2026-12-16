import NLA.MF01.JetCubicChart19
import NLA.MF01.JetScatter19

/-! Three coordinates for the integral coefficient algebra
    V[v] with v³ = 77v + 231. Neither irreducibility nor linear
    independence is needed: every verified identity specializes. -/
open Polynomial
namespace MF01.JetRadix
open Expr Hermite19.Jets.Cubic

structure Tri (α : Type*) where
  c : α
  x : α
  y : α

namespace Tri

variable {α β : Type*} {n : ℕ}

def lift (f : α → β) (p : Tri α) : Tri β := ⟨f p.c,f p.x,f p.y⟩
def join (p q : Tri (Expr n)) : Tri (Expr n) := ⟨add p.c q.c,add p.x q.x,add p.y q.y⟩
def multiple (t : ℕ) (k : ℤ) (p : Tri (Expr n)) := lift (scale t k) p
def pure (v : Expr n) : Tri (Expr n) := ⟨v,leaf _ [],leaf _ []⟩
def part1 (p : Seq) (q : Tri Seq) (n : ℕ) : Tri (Expr n) :=
  lift (fun f => part p f n) q
def atN (p : Tri Seq) (n : ℕ) := lift (fun f => Axial.atDeg f n) p
def take (i : ℕ) (p : Tri Seq) := lift (coeffs i) p

def cross (p q : Tri Seq) (n : ℕ) : Tri (Expr n) :=
  let s0 := part p.c q.c n
  let s1 := add (part p.c q.x n) (part p.x q.c n)
  let s2 := add (add (part p.c q.y n) (part p.x q.x n)) (part p.y q.c n)
  let s3 := add (part p.x q.y n) (part p.y q.x n)
  let s4 := part p.y q.y n
  ⟨add s0 (scale 0 231 s3),add (add s1 (scale 0 77 s3)) (scale 0 231 s4),add s2 (scale 0 77 s4)⟩

variable {R : Type*} [CommRing R] (z a b v : R)

noncomputable def value (p : Tri R[X]) := p.c+C v*p.x+C v^2*p.y
noncomputable def point (p : Tri (Expr n)) :=
  value v (lift (atPoint z a b) p)
noncomputable def total (d : ℕ) (p : Tri Seq) :=
  value v (lift (sum z a b d) p)
noncomputable def finish (d : ℕ) (f : (i : ℕ) → Tri (Expr i)) :=
  ∑ i ∈ Finset.range (d+1), point z a b v (f i)

lemma point_join (p q : Tri (Expr n)) :
    point z a b v (join p q)=point z a b v p+point z a b v q := by
  simp only [point,value,lift,join,atPoint]
  ring

lemma point_pure (p : Expr n) : point z a b v (pure p)=atPoint z a b p := by
  simp only [point,value,lift,pure,atPoint,JetRadix.eval,mul_zero,add_zero]

lemma point_multiple (t : ℕ) (k : ℤ) (p : Tri (Expr n)) :
    point z a b v (multiple t k p)=point z a b v p*(C (k:R)*X^t) := by
  simp only [point,value,lift,multiple,eval_scale]
  ring

variable {strict : Bool} {d : ℕ} {p q : Tri Seq}

def valid3 (strict : Bool) (d : ℕ) (p : Tri Seq) :=
  valid strict d p.c ∧ valid strict d p.x ∧ valid strict d p.y

lemma finish_join (f g : (i : ℕ) → Tri (Expr i)) :
    finish z a b v d (fun n => join (f n) (g n))=finish z a b v d f+finish z a b v d g := by
  simp only [finish,point_join,Finset.sum_add_distrib]

lemma finish_multiple (t : ℕ) (k : ℤ) (f : (i : ℕ) → Tri (Expr i)) :
    finish z a b v d (fun n => multiple t k (f n))=finish z a b v d f*(C (k:R)*X^t) := by
  simp only [finish,point_multiple,Finset.sum_mul]

lemma finish_at (p : Tri Seq) :
    finish z a b v d (atN p)=total z a b v d p := by
  simp only [finish,point,value,lift,atN,Axial.atDeg,atPoint,total,JetRadix.sum,
    JetRadix.apply,Finset.mul_sum,Finset.sum_add_distrib]

lemma finish_part (hk : Kills z a b strict d) (hp : valid3 strict d p) {x : Seq}
    (hx : valid strict d x) :
    finish z a b v d (part1 x p)=sum z a b d x*total z a b v d p := by
  simp only [finish,point,value,lift,part1,total,Finset.sum_add_distrib,← Finset.mul_sum,
    ← sum_prod hk hx hp.1,← sum_prod hk hx hp.2.1,← sum_prod hk hx hp.2.2]
  ring

set_option maxHeartbeats 600000 in
lemma finish_cross (hr : relation v) (hk : Kills z a b strict d)
    (hp : valid3 strict d p) (hq : valid3 strict d q) :
    finish z a b v d (cross p q)=total z a b v d p*total z a b v d q := by
  have hv := congrArg (C (R:=R)) hr
  rw [map_pow,map_add,map_mul,map_ofNat,map_ofNat] at hv
  simp only [finish,point,value,lift,cross,total,atPoint,eval_scale,
    pow_zero,mul_one,Int.cast_ofNat,map_ofNat]
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    ← sum_prod hk hp.1 hq.1,← sum_prod hk hp.1 hq.2.1,← sum_prod hk hp.1 hq.2.2,
    ← sum_prod hk hp.2.1 hq.1,← sum_prod hk hp.2.1 hq.2.1,← sum_prod hk hp.2.1 hq.2.2,
    ← sum_prod hk hp.2.2 hq.1,← sum_prod hk hp.2.2 hq.2.1,← sum_prod hk hp.2.2 hq.2.2]
  linear_combination -(sum z a b d p.x*sum z a b d q.y+sum z a b d p.y*sum z a b d q.x+
    C v*sum z a b d p.y*sum z a b d q.y)*hv

end Tri
end MF01.JetRadix
