import NLA.MF01.CrossLiftDifferentiate

open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F]

noncomputable def Move.mix (v w : Move F) (a : F) : Move F :=
  ⟨v.H+C a*w.H,v.y+a*w.y,v.f+a*w.f,v.g+a*w.g,
    v.A+C a*w.A,v.M+C a*w.M,v.B+C a*w.B⟩

noncomputable def Four.mix (x y : Four F) (a : F) : Four F :=
  ⟨x.fst+a*y.fst,x.snd+a*y.snd,x.left+a*y.left,x.right+a*y.right⟩

lemma Move.mixP (p : Base F) (v w : Move F) (a : F) :
    p.variation (v.mix w a)=p.variation v+C a*p.variation w := by
  simp only [Base.variation,mix,map_add,map_mul]
  ring

lemma Move.mixOut (p : Base F) (v w : Move F) (a : F) :
    (v.mix w a).output p=(v.output p).mix (w.output p) a := by
  have hc (P Q : F[X]) : (P+C a*Q).coeff=fun i => P.coeff i+a*Q.coeff i := by
    funext i
    rw [coeff_add,coeff_C_mul]
  unfold output
  rw [mixP]
  simp only [mix,hc]
  exact Jet.mix _ _ _ _ _ _ _ _ _ _

section
variable {p : Base F} {v w : Move F} {n k : F} {x y : Four F}

lemma mix_deg {m : ℕ} {P Q : F[X]} (a : F) (h : P.natDegree≤m) (k : Q.natDegree≤m) :
    (P+C a*Q).natDegree≤m :=
  natDegree_add_le_of_degree_le h ((natDegree_C_mul_le _ _).trans k)

lemma Slope.mix (h : Slope p v n x) (k' : Slope p w k y) (a : F) :
    Slope p (v.mix w a) (n+a*k) (x.mix y a) := by
  refine ⟨mix_deg a h.degH k'.degH,mix_deg a h.degA k'.degA,mix_deg a h.degB k'.degB,
    ?_,?_,?_,?_,by rw [Move.mixOut,h.out,k'.out]⟩
  · intro i
    simp only [Move.mix,mul_add,mul_left_comm p.H (C a),coeff_add,coeff_C_mul]
    linear_combination h.high i+a*k'.high i
  · intro i hi
    have hs := h.mid i hi
    have ht := k'.mid i hi
    simp only [Move.mix,mul_add,add_mul,mul_left_comm p.H (C a),mul_assoc (C a),
      coeff_add,coeff_C_mul] at hs ht ⊢
    linear_combination hs+a*ht
  · intro i hi
    have hs := h.root i hi
    have ht := k'.root i hi
    simp only [Move.mix,map_add,map_mul,mul_add,add_mul,mul_left_comm p.B (C a),
      mul_left_comm (X^13) (C a),mul_assoc (C a),coeff_add,coeff_C_mul] at hs ht ⊢
    linear_combination hs+a*ht
  simp only [Move.mix,mul_add,mul_left_comm p.B (C a),coeff_add,coeff_C_mul]
  linear_combination h.ninth+a*k'.ninth

end
end MF01.LastGate.CrossLift
