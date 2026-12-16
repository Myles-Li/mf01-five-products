import NLA.MF01.OrbitLiftQuadratic

/-! Compute the alternate sextic by varying the two numerators
    linearly in d. The fifth-power constraint is a unit on this branch. -/
open MF01.ParamCheck
namespace MF01.LastGate.Orbit.Lift
open Relations
variable {F : Type*} [Field F] {x : F}

lemma read_de (x : F) :
    Reads x deR (delta x 1*(val x otherE-val x E)+
      lead x (val x C)*(val x other-val x D)) :=
  ((read_den x).times' (sub_read (lit x radix otherE) (lit x radix E))).plus'
    ((lead_read x).times' (sub_read (lit x radix other) (lit x radix D)))

lemma read_df (x : F) :
    Reads x dfR (delta x 1*(val x otherF-val x F6)-
      (-2*x+2*val x C-4*x^2)*(val x other-val x D)) := by
  have y := read_x x
  have u := lit x radix C
  have a := ((y.scale' (-2)).plus' (u.scale' 2)).plus' ((y.times' y).scale' (-4))
  have h := sub_read ((read_den x).times' (sub_read (lit x radix otherF) (lit x radix F6)))
    (a.times' (sub_read (lit x radix other) (lit x radix D)))
  norm_num only [Int.cast_neg,Int.cast_ofNat] at h
  convert h using 1
  · rfl
  ring

noncomputable def alt (x : F) := ParamCheck.expand x p2

noncomputable def fifth (x : F) (P : Polynomial F) :=
  6*(P^5).coeff 20+7*(P^5).coeff 19+x*(P^5).coeff 18

lemma gap_read (x : F) : Reads x gapR (fifth x (alt x)) := by
  have a := ParamCheck.coeff x radix p2 5
  have he := (((a 20).scale' 6).plus' ((a 19).scale' 7)).plus' ((read_x x).times' (a 18))
  norm_num only [Int.cast_ofNat] at he
  exact he

variable [CharP F 13]

lemma numE_other (hx : val x B=0) :
    numE x (val x C) (val x other) 1=delta x 1*val x otherE := by
  have he := verified hx (read_E x) okE
  have hd := verified hx (read_de x) okE2
  change _=0 at he hd
  unfold numE at he ⊢
  unfold lead at hd
  linear_combination he-hd

lemma numF_other (hx : val x B=0) :
    numF x (val x C) (val x other) 1=delta x 1*val x otherF := by
  have hf := verified hx (read_F x) okF
  have hd := verified hx (read_df x) okF2
  change _=0 at hf hd
  unfold numF at hf ⊢
  linear_combination hf-hd

lemma other_input (hx : val x B=0) (hn : delta x 1≠0) :
    input3 x (val x C) (val x other)=alt x := by
  rw [input3,numE_other hx,numF_other hx,mul_div_cancel_left₀ _ hn,mul_div_cancel_left₀ _ hn]
  simp only [alt,p2,ParamCheck.expand,val,Int.cast_zero,Int.cast_one,zero_add,
    mul_zero,add_zero,mul_one,map_zero,map_one]
  ring

theorem inverse_gap (hx : val x B=0) : fifth x (alt x)*val x invGap=1 := by
  have he := verified hx ((gap_read x).times' (lit x radix invGap)) okGap
  change _=val x [1] at he
  simpa only [val,Int.cast_one,mul_zero,add_zero] using he

end MF01.LastGate.Orbit.Lift
