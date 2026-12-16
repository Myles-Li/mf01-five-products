import NLA.MF01.PureCompare19
import NLA.MF01.ColCode

/-! Use doubled weights. The four symbols for the outer certificate
    represent x=l², ζ=v, r=w², y=u. In the inner certificate ζ is
    replaced by a twelfth root of U. Lifts of these roots were proved
    without any assumption on the residue field. -/

open Polynomial
namespace MF01.Hermite19.Pure.Series
open Terms19 Terms19.ColPack Terms19.ColPack.Expr

abbrev Seq := (i : ℕ) → Expr (2*i)

def mul {i j n : ℕ} (h : i+j=n) (a : Expr (2*i)) (b : Expr (2*j)) : Expr (2*n) :=
  (show 2*i+2*j=2*n by rw [← Nat.mul_add,h]) ▸ prod a b

def times (f g : Seq) (n : ℕ) : ℕ → Expr (2*n)
  | 0 => data (2*n) []
  | i+1 => if h : i ≤ n then
    plus (mul (Nat.add_sub_of_le h) (f i) (g (n-i))) (times f g n i)
    else data (2*n) []

def part (f g : Seq) : Seq := fun n => times f g n (n+1)
def check (f g v z : Seq) := (List.range 13).all fun i => cert (part f g i) (v i) (z i)
def cut (f : Seq) : Seq := fun i => if i≤3 then f i else data _ []
def inc (f : Seq) (d : Expr 12) : Seq := fun i => if h : 6 ≤ i ∧ i ≤ 10 then
    mul (Nat.add_sub_of_le h.1) (i:=6) d (f (i-6)) else data _ []
def tested (f c w b z : Seq) (d : Expr 12) := (List.range 13).all fun i =>
  cert (plus (part (cut w) c i) (inc f d i)) (b i) (z i)
def scale {n : ℕ} (k : ℕ) (e : Expr n) : Expr n := prod e (data 0 [(unit,k)])
def minus {n : ℕ} (a b : Expr n) := plus a (scale 18 b)

variable {F : Type*} [Field F] (p : Point F) {P Q : F[X]}

lemma eval_plus {n : ℕ} (a b : Expr n) :
    applyAt p (plus a b) = applyAt p a + applyAt p b := rfl
lemma eval_prod {i j : ℕ} (a : Expr i) (b : Expr j) :
    applyAt p (prod a b) = applyAt p a * applyAt p b := rfl
lemma eval_scale {n : ℕ} (k : ℕ) (e : Expr n) :
    applyAt p (scale k e) = applyAt p e * (k:F) := by
  rw [scale,eval_prod,const_value]
lemma eval_nil (n : ℕ) : applyAt p (data n [])=0 := rfl
lemma eval_mul {i j n : ℕ} (h : i+j=n) (a : Expr (2*i)) (b : Expr (2*j)) :
    applyAt p (mul h a b) = applyAt p a * applyAt p b := by
  have re {l m : ℕ} (h : l=m) (e : Expr l) :
      applyAt p (h ▸ e : Expr m) = applyAt p e := by subst m;rfl
  rw [mul,re,eval_prod]

lemma eval_times (f g : Seq) (n k : ℕ) (hk : k ≤ n+1) :
    applyAt p (times f g n k) =
      ∑ i ∈ Finset.range k, applyAt p (f i) * applyAt p (g (n-i)) := by
  induction k with
  | zero => simp [times,eval_nil]
  | succ i ih =>
    rw [times,dif_pos (by omega),eval_plus,eval_mul,ih (by omega),Finset.sum_range_succ,add_comm]

def describes (f : Seq) (P : F[X]) : Prop :=
  ∀ i, i≤12 → applyAt p (f i)=P.coeff i

variable [CharP F 19]

lemma eval_minus {n : ℕ} (a b : Expr n) :
    applyAt p (minus a b) = applyAt p a - applyAt p b := by
  have ht : (19:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 19
  rw [minus,eval_plus,eval_scale,Nat.cast_ofNat]
  linear_combination (applyAt p b)*ht

lemma check_eval {f g v z : Seq} (h : check f g v z=true)
    (hf : describes p f P) (hg : describes p g Q) : describes p v (P*Q) := by
  simp only [check,List.all_eq_true,List.mem_range] at h
  intro i hi
  rw [← cert_sound p (h i (by omega)),part,eval_times _ _ _ _ _ le_rfl,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => P.coeff j*Q.coeff k) i]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [hf j (by omega),hg _ (by omega)]

lemma tested_eval {f c w b z : Seq} {d : Expr 12} (h : tested f c w b z d=true)
    (hf : describes p f P) (hc : describes p c (P^10)) (hw : describes p w (P^9)) :
    ∀ i, i≤12 → applyAt p (b i)=row P (applyAt p d) i := by
  simp only [tested,List.all_eq_true,List.mem_range] at h
  intro i hi
  rw [← cert_sound p (h i (by omega)),eval_plus,part,eval_times _ _ _ _ _ le_rfl,
    row,cross,extra]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hc _ (by omega),cut,inverse]
    split
    · rw [hw j (by omega)]
    rw [eval_nil]
  · unfold inc
    split
    · rw [eval_mul,hf _ (by omega)]
    rw [eval_nil]

structure Arrays where
  h : Seq
  h2 : Seq
  h4 : Seq
  h5 : Seq
  h9 : Seq
  h10 : Seq
  rows : Seq
  d : Expr 12
  z2 : Seq
  z4 : Seq
  z5 : Seq
  z9 : Seq
  z10 : Seq
  zrow : Seq

def Arrays.ok (a : Arrays) :=
  check a.h a.h a.h2 a.z2 && check a.h2 a.h2 a.h4 a.z4 &&
  check a.h4 a.h a.h5 a.z5 && check a.h5 a.h4 a.h9 a.z9 &&
  check a.h5 a.h5 a.h10 a.z10 && tested a.h a.h10 a.h9 a.rows a.zrow a.d

theorem Arrays.sound {a : Arrays} (h : a.ok=true) (hf : describes p a.h P) :
    describes p a.h5 (P^5) ∧ ∀ i, i≤12 → applyAt p (a.rows i)=row P (applyAt p a.d) i := by
  simp only [Arrays.ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h2,h4⟩,h5⟩,h9⟩,h10⟩,hr⟩ := h
  have v2 := check_eval p h2 hf hf
  have v4 := check_eval p h4 v2 v2
  have v5 := check_eval p h5 v4 hf
  have v9 := check_eval p h9 v5 v4
  have v10 := check_eval p h10 v5 v5
  rw [show P*P*(P*P)*P=P^5 by ring] at v5
  rw [show P*P*(P*P)*P*(P*P*(P*P))=P^9 by ring] at v9
  rw [show P*P*(P*P)*P*(P*P*(P*P)*P)=P^10 by ring] at v10
  exact ⟨v5,tested_eval p hr hf v10 v9⟩

end MF01.Hermite19.Pure.Series
