import NLA.MF01.CrossLiftKernel

/-! To certify rank, exhibit a tangent vector for each of the five
    coordinate outputs. Existence is verified over the entire gate
    quotient. Uniqueness at zero uses only triangular recurrences. -/
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] {p : Base F} {a b c d : Five F}

def Rel (p : Base F) (a b : Five F) : Prop :=
  ∃ v n o, Slope p v n o ∧ v.inputs=a ∧ rows5 n o=b

lemma Rel.mix (h : Rel p a b) (k : Rel p c d) (u : F) :
    Rel p (a+u • c) (b+u • d) := by
  obtain ⟨v,n,x,hv,rfl,rfl⟩ := h
  obtain ⟨w,m,y,hw,rfl,rfl⟩ := k
  exact ⟨_,_,_,hv.mix hw u,Move.inputs_mix _ _ _,rows5_mix _ _ _ _ _⟩

lemma Rel.zero (h : Rel p a b) : Rel p 0 0 := by simpa using h.mix h (-1)

lemma Rel.sub (h : Rel p a b) (k : Rel p c d) : Rel p (a-c) (b-d) := by
  simpa [sub_eq_add_neg] using h.mix k (-1)

lemma Rel.sum (x y : Fin 5 → Five F) (h : ∀ i, Rel p (x i) (y i))
    (s : Finset (Fin 5)) (u : Five F) :
    Rel p (∑ i ∈ s, u i • x i) (∑ i ∈ s, u i • y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (h 0).zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm,add_comm (u i • y i)]
    exact ih.mix (h i) _

def Rank (p : Base F) : Prop := ∀ i : Fin 5, ∃ x, Rel p x (Pi.single i 1)

variable [CharP F 13]

lemma Rel.kernel (h : Rel p 0 b) (hp : Good p) : b=0 := by
  obtain ⟨v,n,x,hv,he,rfl⟩ := h
  exact (hv.zero_input hp he).2.2.2.2.2.2.2

theorem Rank.kill (h : Rank p) (hp : Good p) (ha : Rel p a 0) : a=0 := by
  choose x hx using h
  let L : Five F →ₗ[F] Five F :=
    { toFun := fun u => ∑ i, u i • x i
      map_add' := by
        intro u v
        simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,mul_smul] }
  have hr (u : Five F) : Rel p (L u) u := by
    have he : (∑ i, u i • (Pi.single i 1 : Five F))=u := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    have hw := Rel.sum x (fun i => Pi.single i 1) hx Finset.univ u
    rw [he] at hw
    exact hw
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    have he := hr u
    rw [hu] at he
    exact he.kernel hp
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective hi a
  have he := hr u
  rw [hu] at he
  have hz := he.sub ha
  rw [sub_self,sub_zero] at hz
  rw [← hu,hz.kernel hp,map_zero]

end MF01.LastGate.CrossLift
