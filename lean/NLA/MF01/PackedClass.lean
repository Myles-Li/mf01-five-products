import NLA.MF01.PackedDelta
import NLA.MF01.PackedCertB
import NLA.MF01.PackedCertD
import NLA.MF01.PackedCertR
import NLA.MF01.PackedCertS
import NLA.MF01.PackedCertZ
import NLA.MF01.Series19

/-! The five specialization identities, over any residue extension.
In this file the Point slots y,z,w,a,b denote the coefficients x,y,r,s,b
of the separated-endpoint chart, in this order. -/

namespace MF01.Terms19.Packed

open Expr

variable {K : Type*} [Field K] (x : Point K)

def signed (g : Terms) : Form := g.map fun t => (t.1,(t.2:ℤ))

lemma signed_read (f : Terms) : eval x (signed f) = read x f := by
  induction f with
  | nil => simp [eval,signed,read]
  | cons t ts ih =>
    rw [show signed (t::ts) = (t.1,(t.2:ℤ)) :: signed ts from rfl,eval_cons,ih,read]
    simp [atom]

def erase (i : Mon → ℕ) (f : Terms) := f.filter fun t => i t.1 == 0

lemma erase_read (i : Mon → ℕ) (h : ∀ m, i m ≠ 0 → mon x m = 0) (f : Terms) :
    read x (erase i f) = read x f := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [erase,List.filter_cons]
    split
    · rw [read,read,← ih]
      rfl
    · rename_i hg
      have hh : i t.1 ≠ 0 := by simpa using hg
      rw [read,h _ hh,zero_mul,zero_add]
      exact ih

lemma erase_y (h : x.y = 0) (f : Terms) :
    read x (erase Mon.y f) = read x f :=
  erase_read x Mon.y (fun m hm => by simp [mon,h,zero_pow hm]) f

lemma erase_w (h : x.w = 0) (f : Terms) :
    read x (erase Mon.w f) = read x f :=
  erase_read x Mon.w (fun m hm => by simp [mon,h,zero_pow hm]) f

lemma erase_a (h : x.a = 0) (f : Terms) :
    read x (erase Mon.a f) = read x f :=
  erase_read x Mon.a (fun m hm => by simp [mon,h,zero_pow hm]) f

lemma erase_b (h : x.b = 0) (f : Terms) :
    read x (erase Mon.b f) = read x f :=
  erase_read x Mon.b (fun m hm => by simp [mon,h,zero_pow hm]) f

variable [CharP K 19]

set_option maxRecDepth 8000

omit [CharP K 19] in
lemma target_zero {n : ℕ} {e c : Expr n} {f : Terms}
    (h : matchTest e (plus (data n f) c) = true)
    (hc : applyAt x c = 0) (he : applyAt x e = 0) : read x f = 0 := by
  have hh := sound x h
  rw [he,applyAt,applyAt,hc,add_zero] at hh
  exact hh.symm

lemma slack_zero {n : ℕ} (s : Terms) :
    applyAt x (prod (data 0 [(unit,19)]) (data n s)) = 0 := by
  have hz : (19:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 19
  simp [applyAt,read,hz]

lemma zeroB (h9 : read x CertB.f9 = 0)
    (h17 : read x CertB.f17 = 0)
    (h18 : read x CertB.f18 = 0)
    (h21 : read x CertB.f21 = 0)
    (h25 : read x CertB.f25 = 0) :
    read x CertB.target = 0 := by
  refine target_zero x CertB.checked (slack_zero x _) ?_
  simp only [CertB.lhs,applyAt,h9,h17,h18,h21,h25,zero_mul,add_zero]

lemma zeroR (h9 : read x CertR.f9 = 0)
    (h17 : read x CertR.f17 = 0)
    (h18 : read x CertR.f18 = 0)
    (h21 : read x CertR.f21 = 0)
    (h25 : read x CertR.f25 = 0) :
    read x CertR.target = 0 := by
  refine target_zero x CertR.checked (slack_zero x _) ?_
  simp only [CertR.lhs,applyAt,h9,h17,h18,h21,h25,zero_mul,add_zero]

lemma zeroZ (h17 : read x CertZ.f17 = 0)
    (h21 : read x CertZ.f21 = 0) :
    read x CertZ.target = 0 := by
  refine target_zero x CertZ.checked (slack_zero x _) ?_
  simp only [CertZ.lhs,applyAt,h17,h21,zero_mul,add_zero]

lemma zeroS (h9 : read x CertS.f9 = 0)
    (h17 : read x CertS.f17 = 0)
    (h18 : read x CertS.f18 = 0)
    (h21 : read x CertS.f21 = 0) :
    read x CertS.target = 0 := by
  refine target_zero x CertS.checked (slack_zero x _) ?_
  simp only [CertS.lhs,applyAt,h9,h17,h18,h21,zero_mul,add_zero]

lemma zeroD (h9 : read x CertD.f9 = 0)
    (h17 : read x CertD.f17 = 0)
    (h18 : read x CertD.f18 = 0) :
    read x CertD.target = 0 := by
  refine target_zero x CertD.checked (slack_zero x _) ?_
  simp only [CertD.lhs,applyAt,h9,h17,h18,zero_mul,add_zero]

def disc : Form := [(⟨2,2,0,0,0⟩,1),(⟨0,3,0,0,0⟩,-4),(⟨3,0,1,0,0⟩,-4),
    (⟨0,0,2,0,0⟩,-27),(⟨1,1,1,0,0⟩,18)]

def discr (x : Point K) : K :=
  x.y^2 * x.z^2 - 4*x.z^3 - 4*x.y^3*x.w - 27*x.w^2 + 18*x.y*x.z*x.w

omit [CharP K 19] in
lemma disc_eval : eval x disc = discr x := by
  norm_num [disc,discr,eval,mon,atom]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem disc_check : eqn (signed CertD.target)
    (mul [(⟨2,0,0,0,0⟩,1)] (mul (mul disc disc) (mul disc disc))) = true := by
  decide +kernel

lemma disc_read : read x CertD.target = x.y^2 * (discr x)^4 := by
  have h := eval_eqn x disc_check
  simp only [signed_read,eval_mul,disc_eval] at h
  rw [h]
  rw [show eval x [(⟨2,0,0,0,0⟩,1)] = x.y^2 by norm_num [eval,atom,mon]]
  ring

def reducedDelta := erase Mon.w (erase Mon.y delta)

lemma delta_Z : read x CertZ.target = (read x reducedDelta)^2 := by
  have h := eval_eqn x (show eqn (signed CertZ.target)
    (mul (signed reducedDelta) (signed reducedDelta)) = true by decide +kernel)
  rw [signed_read,eval_mul,signed_read] at h
  rw [h,pow_two]

omit [CharP K 19] in
lemma delta_S : read x CertS.target = x.y^2 * x.a^6 * read x (erase Mon.b delta) := by
  rw [show CertS.target = times [(⟨2,0,0,6,0⟩,1)] (erase Mon.b delta) by decide +kernel,
    read_times]
  norm_num [read,mon]

set_option maxRecDepth 8000

lemma not_zero_cubic (hd : read x delta ≠ 0)
    (hB9 : read x CertB.f9 = 0)
    (hB17 : read x CertB.f17 = 0)
    (hB18 : read x CertB.f18 = 0)
    (hB21 : read x CertB.f21 = 0)
    (hB25 : read x CertB.f25 = 0) : x.y ≠ 0 := by
  intro hy
  have hR9 : read x CertR.f9 = 0 := by
    rw [← show erase Mon.y CertB.f9 = CertR.f9 by decide +kernel,erase_y x hy]
    exact hB9
  have hR17 : read x CertR.f17 = 0 := by
    rw [← show erase Mon.y CertB.f17 = CertR.f17 by decide +kernel,erase_y x hy]
    exact hB17
  have hR18 : read x CertR.f18 = 0 := by
    rw [← show erase Mon.y CertB.f18 = CertR.f18 by decide +kernel,erase_y x hy]
    exact hB18
  have hR21 : read x CertR.f21 = 0 := by
    rw [← show erase Mon.y CertB.f21 = CertR.f21 by decide +kernel,erase_y x hy]
    exact hB21
  have hR25 : read x CertR.f25 = 0 := by
    rw [← show erase Mon.y CertB.f25 = CertR.f25 by decide +kernel,erase_y x hy]
    exact hB25
  have vR := zeroR x hR9 hR17 hR18 hR21 hR25
  norm_num [CertR.target,read,mon] at vR
  have hw : x.w = 0 := vR
  have vZ := zeroZ x
    (by rw [← show erase Mon.w CertR.f17 = CertZ.f17 by decide +kernel,
      erase_w x hw]; exact hR17)
    (by rw [← show erase Mon.w CertR.f21 = CertZ.f21 by decide +kernel,
      erase_w x hw]; exact hR21)
  rw [delta_Z,reducedDelta,erase_w x hw,erase_y x hy] at vZ
  exact pow_ne_zero 2 hd vZ

theorem classify_separated (hd : read x delta ≠ 0)
    (hB9 : read x CertB.f9 = 0)
    (hB17 : read x CertB.f17 = 0)
    (hB18 : read x CertB.f18 = 0)
    (hB21 : read x CertB.f21 = 0)
    (hB25 : read x CertB.f25 = 0) :
    x.y ≠ 0 ∧ x.b = 0 ∧ x.a = 0 ∧ discr x = 0 := by
  have hx := not_zero_cubic x hd hB9 hB17 hB18 hB21 hB25
  have vB := zeroB x hB9 hB17 hB18 hB21 hB25
  norm_num [CertB.target,read,mon] at vB
  have hb : x.b = 0 := vB.resolve_left hx
  have hS9 : read x CertS.f9 = 0 := by
    rw [← show erase Mon.b CertB.f9 = CertS.f9 by decide +kernel,erase_b x hb]
    exact hB9
  have hS17 : read x CertS.f17 = 0 := by
    rw [← show erase Mon.b CertB.f17 = CertS.f17 by decide +kernel,erase_b x hb]
    exact hB17
  have hS18 : read x CertS.f18 = 0 := by
    rw [← show erase Mon.b CertB.f18 = CertS.f18 by decide +kernel,erase_b x hb]
    exact hB18
  have hS21 : read x CertS.f21 = 0 := by
    rw [← show erase Mon.b CertB.f21 = CertS.f21 by decide +kernel,erase_b x hb]
    exact hB21
  have vS := zeroS x hS9 hS17 hS18 hS21
  rw [delta_S,erase_b x hb] at vS
  have ha : x.a = 0 := by
    by_contra hn
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 6 hn)) hd vS
  have vD := zeroD x
    (by rw [← show erase Mon.a CertS.f9 = CertD.f9 by decide +kernel,
      erase_a x ha]; exact hS9)
    (by rw [← show erase Mon.a CertS.f17 = CertD.f17 by decide +kernel,
      erase_a x ha]; exact hS17)
    (by rw [← show erase Mon.a CertS.f18 = CertD.f18 by decide +kernel,
      erase_a x ha]; exact hS18)
  rw [disc_read] at vD
  refine ⟨hx,hb,ha,?_⟩
  by_contra hn
  exact mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 4 hn) vD

end MF01.Terms19.Packed
