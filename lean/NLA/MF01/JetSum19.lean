import NLA.MF01.JetBlock19

/-! Assembling local weights in an arbitrary quotient. In the even
    charts a pure z^i term of positive degree can survive if multiplied
    by 19. The special support test keeps that factor. -/

open Polynomial
namespace MF01.JetRadix

def admissible (strict : Bool) (n : ℕ) (u : Mon × ℤ) : Prop :=
    weight u.1=n ∧ (strict=true → n≠0 → u.1.a=0 → u.1.b=0 → 19 ∣ u.2)

instance (strict : Bool) (n : ℕ) (u : Mon × ℤ) : Decidable (admissible strict n u) := by
  unfold admissible
  infer_instance

def valid (strict : Bool) (d : ℕ) (f : Seq) : Prop :=
  ∀ i : Fin (d+1), (f.getD i.val []).all (fun u => decide (admissible strict i.val u)) = true

variable {R : Type*} [CommRing R] {z a b : R} {strict : Bool} {d : ℕ}

def Kills (z a b : R) (strict : Bool) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (u : Mon × ℤ), d<n → admissible strict n u →
    val z a b u.1*(u.2:R)=0

lemma valid_get {f : Seq} (hf : valid strict d f) {i : ℕ} (hi : i ≤ d) :
    ∀ u ∈ f.getD i [], admissible strict i u := by
  have hh := hf ⟨i,by omega⟩
  simpa only [List.all_eq_true,decide_eq_true_eq] using hh

lemma pair_ok {u v : Mon × ℤ} {i j : ℕ} (hu : admissible strict i u)
    (hv : admissible strict j v) : admissible strict (i+j) (pair u v) := by
  refine ⟨by rw [weight_pair,hu.1,hv.1],?_⟩
  intro hs hn ha hb
  simp only [pair,Mon.plus] at ha hb ⊢
  by_cases hi : i=0
  · exact dvd_mul_of_dvd_right (hv.2 hs (by omega) (by omega) (by omega)) _
  exact dvd_mul_of_dvd_left (hu.2 hs hi (by omega) (by omega)) _

lemma eval_zero {n : ℕ} {f : Terms} (hk : Kills z a b strict d) (hn : d<n)
    (hf : ∀ u ∈ f, admissible strict n u) : eval z a b f=0 := by
  induction f with
  | nil => rfl
  | cons u f ih =>
    rw [eval,hk n u hn (hf u (by simp)),map_zero,ih (fun v hv => hf v (by simp [hv])),zero_add]

lemma product_zero {i j : ℕ} {f g : Seq} (hk : Kills z a b strict d)
    (hf : valid strict d f) (hg : valid strict d g)
    (hi : i ≤ d) (hj : j ≤ d) (hn : d < i+j) :
    apply z a b f i * apply z a b g j=0 := by
  rw [apply,apply,← eval_times]
  apply eval_zero hk hn
  intro u hu
  obtain ⟨x,hx,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
  exact pair_ok (valid_get hf hi x hx) (valid_get hg hj y hy)

lemma triangular {A : Type*} [CommSemiring A] (f g : ℕ → A) (d : ℕ)
    (h : ∀ i j, i ≤ d → j ≤ d → d < i+j → f i*g j=0) :
    (∑ i ∈ Finset.range (d+1), f i)*(∑ j ∈ Finset.range (d+1), g j) =
      ∑ n ∈ Finset.range (d+1), ∑ i ∈ Finset.range (n+1), f i*g (n-i) := by
  let I := (Finset.range (d+1)) ×ˢ (Finset.range (d+1))
  let J := I.filter fun p => p.1+p.2 ≤ d
  have hh : (∑ p ∈ J, f p.1*g p.2) = ∑ p ∈ I, f p.1*g p.2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    rintro ⟨i,j⟩ hi hj
    simp only [Finset.mem_filter,hi,true_and] at hj
    simp only [I,Finset.mem_product,Finset.mem_range] at hi
    exact h _ _ (by omega) (by omega) (by omega)
  rw [Finset.sum_mul_sum,← Finset.sum_product _ _ (fun p => f p.1*g p.2),← hh,
    ← Finset.sum_sigma _ (fun n => Finset.range (n+1)) (fun p => f p.2*g (p.1-p.2))]
  apply Finset.sum_bij (fun p _ => ⟨p.1+p.2,p.1⟩)
  · rintro ⟨i,j⟩ hi
    simp only [J,I,Finset.mem_filter,Finset.mem_product,Finset.mem_range,
      Finset.mem_sigma] at hi ⊢
    omega
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    have he : i+j=k+l := congrArg Sigma.fst h
    have hi : i=k := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h
    exact Prod.ext hi (show j=l by omega)
  · rintro ⟨n,i⟩ hn
    simp only [Finset.mem_sigma,Finset.mem_range] at hn
    refine ⟨(i,n-i),?_,?_⟩
    · simp only [J,I,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      omega
    · simp only [Nat.add_sub_of_le (show i ≤ n by omega)]
  · rintro ⟨i,j⟩ _
    simp

noncomputable def sum (z a b : R) (d : ℕ) (f : Seq) :=
  ∑ i ∈ Finset.range (d+1), apply z a b f i

theorem sum_prod {f g : Seq} (hk : Kills z a b strict d)
    (hf : valid strict d f) (hg : valid strict d g) :
    sum z a b d f * sum z a b d g =
    ∑ n ∈ Finset.range (d+1), Expr.atPoint z a b (part f g n) := by
  simp only [sum,eval_part]
  exact triangular (apply z a b f) (apply z a b g) d (fun _ _ hi hj hn => product_zero hk hf hg hi hj hn)

lemma sum_cut (z a b : R) (f : Seq) (d i : ℕ) :
    sum z a b d (coeffs i f)=C ((sum z a b d f).coeff i) := by
  simp only [sum,finsetSum_coeff,map_sum,apply_coeffs]

end MF01.JetRadix
