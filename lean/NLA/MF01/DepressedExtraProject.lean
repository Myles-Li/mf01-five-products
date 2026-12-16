import NLA.MF01.DepressedExtraQuotient

/-! The two physical rows are coefficient 5 and coefficient 3 minus
    c times coefficient 6 after removing the octic. The skew row of
    LastProjection was doubled, so the factor 2 is canceled explicitly. -/
open Polynomial
namespace MF01.LastGate.Depressed.Extra
variable {F : Type*} [Field F]

noncomputable def dropDir (B J : F[X]) (c : F) :=
  (rem8 B J).coeff 3-c*(rem8 B J).coeff 6

noncomputable def crossRow (S B L E : F[X]) (c : F) : Quad F :=
  ⟨dropDir B (B^2-S) c,dropDir B E c,dropDir B (L^2) c⟩

lemma twice_cross (S B L E : F[X]) (c u v : F) (hb : B.coeff 7=0) :
    2*(crossRow S B L E c).atPair u v=
      (LastGate.rows S B L E .skew).atPair u v-2*c*(LastGate.rows S B L E .sixth).atPair u v := by
  simp only [crossRow,dropDir,LastGate.rows,project,Quad.atPair,hb,zero_mul,sub_zero]
  ring

lemma unchanged (S B L E P : F[X]) (c : F)
    (h8 : P.coeff 8=0) (h5 : P.coeff 5=0) (h3 : P.coeff 3=c*P.coeff 6) :
    LastGate.rows S B L (E+P) .fifth=LastGate.rows S B L E .fifth ∧
      crossRow S B L (E+P) c=crossRow S B L E c := by
  simp only [LastGate.rows,project,crossRow,dropDir,rem8,coeff_sub,coeff_add,h8,h5,h3,add_zero]
  constructor
  · trivial
  congr 1
  ring

variable [CharP F 13] {T Y A G P S B L E : F[X]} {θ lam : F}

lemma project_pair (h : Data T Y A G θ lam) (r : FullRows P S B L E)
    (hp : reflect 32 P=A*T+C θ*X^19) (hs : reflect 16 S=Y) :
    ∃ u v : F, (u≠0 ∨ v≠0) ∧ (LastGate.rows S B L (S^2-B*L) .fifth).atPair u v=0 ∧
      (crossRow S B L (S^2-B*L) (T.coeff 3)).atPair u v=0 := by
  obtain ⟨k,hk⟩ := small_P h hp
  have h8 := hk 8 (by decide)
  have h5 := hk 5 (by decide)
  have h3 := hk 3 (by decide)
  have h6 := hk 6 (by decide)
  norm_num [h.u,h.next] at h8 h5 h3 h6
  have hc : P.coeff 3=T.coeff 3*P.coeff 6 := by rw [h3,h6,mul_comm]
  have he : S^2-B*L=E+P := by linear_combination r.quotient
  obtain ⟨hf,hq⟩ := unchanged S B L E P (T.coeff 3) h8 h5 hc
  rw [he,hf,hq]
  obtain ⟨u,v,hn,hr⟩ := r.root
  refine ⟨u,v,hn,eval_rows hr .fifth,?_⟩
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  rw [twice_cross _ _ _ _ _ _ _ (seven_B h r hs),eval_rows hr,eval_rows hr]
  ring

end MF01.LastGate.Depressed.Extra
