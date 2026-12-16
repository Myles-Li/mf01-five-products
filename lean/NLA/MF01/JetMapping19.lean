import NLA.MF01.JetErrors19

open Polynomial
namespace MF01.JetRadix
variable {R T : Type*} [CommRing R] [CommRing T]

lemma eval_map (f : R →+* T) (z a b : R) (xs : Terms) :
    (JetRadix.eval z a b xs).map f=JetRadix.eval (f z) (f a) (f b) xs := by
  induction xs with
  | nil => simp [JetRadix.eval]
  | cons x xs ih =>
    simp only [JetRadix.eval,Polynomial.map_add,ih,← C_mul_X_pow_eq_monomial,
      Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,JetRadix.val,map_mul f,map_pow f,map_intCast f]

lemma sum_map (f : R →+* T) (z a b : R) (n : ℕ) (xs : Seq) :
    (JetRadix.sum z a b n xs).map f=JetRadix.sum (f z) (f a) (f b) n xs := by
  simp only [JetRadix.sum,Polynomial.map_sum,JetRadix.apply,JetRadix.eval_map]

lemma origin {d : ℕ} {strict : Bool} {xs : Seq} (h : valid strict d xs) :
    JetRadix.sum (0:R) 0 0 d xs = apply 0 0 0 xs 0 := by
  rw [JetRadix.sum,Finset.sum_eq_single_of_mem 0
    (show 0 ∈ Finset.range (d+1) by simp)]
  intro i hi hn
  rw [Finset.mem_range] at hi
  have he := valid_get h (show i ≤ d by omega)
  unfold JetRadix.apply
  generalize xs.getD i []=l at *
  induction l with
  | nil => rfl
  | cons u us ih =>
    rw [JetRadix.eval,ih (fun v hv => he v (by simp [hv])),add_zero]
    have hw := (he u (by simp)).1
    unfold weight at hw
    have hz : val (0:R) 0 0 u.1=0 := by
      unfold val
      by_cases ha : u.1.a=0
      · by_cases hb : u.1.b=0
        · rw [zero_pow (by omega : u.1.z≠0),zero_mul,zero_mul]
        rw [zero_pow hb,mul_zero]
      rw [zero_pow ha,mul_zero,zero_mul]
    rw [hz,zero_mul,map_zero]

lemma out_normal (z a b t : R) {p : System} {d n : ℕ} {f : Seq}
    (ht : t*(p.data.d:R)=1) (h : p.normal d n f) :
    (JetRadix.sum z a b d f*C t).natDegree ≤ n ∧
      (JetRadix.sum z a b d f*C t).coeff 0=1 := by
  obtain ⟨he,hd⟩ := p.normal_eval z a b h
  refine ⟨natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact hd),?_⟩
  rw [coeff_mul_C,he,mul_comm,ht]

def onlyConstants (f : Seq) := f.all fun a => a.all fun t => t.1.t == 0

lemma eval_const (z a b : R) {f : Terms} (h : ∀ t ∈ f, t.1.t=0) :
    JetRadix.eval z a b f=C ((JetRadix.eval z a b f).coeff 0) := by
  induction f with
  | nil => simp [JetRadix.eval]
  | cons u us ih =>
    rw [JetRadix.eval,h u (by simp),monomial_zero_left,coeff_add,coeff_C_zero,map_add]
    exact congrArg (_ + ·) (ih (fun t ht => h t (by simp [ht])))

lemma sum_const (z a b : R) (d : ℕ) {f : Seq} (h : onlyConstants f=true) :
    JetRadix.sum z a b d f=C ((JetRadix.sum z a b d f).coeff 0) := by
  simp only [JetRadix.sum,finsetSum_coeff,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply eval_const
  intro t ht
  simp only [onlyConstants,List.all_eq_true,beq_iff_eq] at h
  apply h _ _ t ht
  by_cases hi : i<f.length
  · simp only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  simp [List.getD,List.getElem?_eq_none (not_lt.mp hi)] at ht

end MF01.JetRadix
