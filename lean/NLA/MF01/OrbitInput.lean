import NLA.MF01.OrbitInputMeter
import NLA.MF01.DepressedScaled

/-! Interpret each input certificate over an arbitrary field of
    characteristic 13, and use only row 17 to determine the scalar l. -/
open MF01.ParamCheck
namespace MF01.LastGate.Orbit
open Relations
variable {F : Type*} [Field F] {x c d l t : F}

lemma read_x (x : F) : Reads x varR x := by
  have h := lit x radix [0,1]
  simp only [val,Int.cast_zero,Int.cast_one,mul_zero,add_zero,mul_one,zero_add] at h
  exact h

lemma read_one (x : F) : Reads x (raw [1]) 1 := by
  have h := lit x radix [1]
  simp only [val,Int.cast_one,mul_zero,add_zero] at h
  exact h

lemma read_den (x : F) : Reads x denR (delta x 1) := by
  have h := (lit x radix [-6]).plus' ((read_x x).scale' (-2))
  norm_num only [val,Int.cast_ofNat,Int.cast_neg,mul_zero,add_zero] at h
  convert h using 1
  · rfl
  unfold delta
  ring

lemma read_E (x : F) :
    Reads x eR (numE x (val x C) (val x D) 1-delta x 1*val x E) := by
  have y := read_x x
  have z := y.times' y
  have u := lit x radix C
  have v := lit x radix D
  have ha := u.times' (((y.scale' 2).plus' u).plus' ((z.scale' (-2)).plus' (v.scale' 4)))
  have hb := y.times' ((z.scale' 5).plus' (v.scale' (-6)))
  have h := sub_read (ha.plus' hb) ((read_den x).times' (lit x radix E))
  norm_num only [Int.cast_ofNat,Int.cast_neg] at h
  convert h using 1
  · rfl
  unfold numE
  ring

lemma read_F (x : F) :
    Reads x fR (numF x (val x C) (val x D) 1-delta x 1*val x F6) := by
  have y := read_x x
  have z := y.times' y
  have u := lit x radix C
  have v := lit x radix D
  have ha := z.times' ((sub_read z y).plus' ((u.scale' 3).plus' (v.scale' (-4))))
  have hb := u.times' ((v.scale' 2).plus' ((sub_read (y.scale' 6) (read_one x)).times' u))
  have h := sub_read ((ha.plus' hb).plus' ((y.times' v).scale' (-2)))
    ((read_den x).times' (lit x radix F6))
  norm_num only [Int.cast_ofNat,Int.cast_neg] at h
  convert h using 1
  · rfl
  unfold numF
  ring

noncomputable def poly (x : F) := ParamCheck.expand x p

lemma power_read (x : F) (n i : ℕ) :
    Reads x (powerR n i) (((poly x)^n).coeff i) :=
  ParamCheck.coeff x radix p n i

lemma poly_third (x : F) : (poly x).coeff 3=val x C := by
  rw [poly,expand_coeff]
  rfl

variable [CharP F 13]

lemma input_eq (hb : val x B=0) (hc : c=val x C) (hd : d=val x D)
    (hn : delta x 1≠0) : input3 x c d=poly x := by
  subst c d
  have he := verified hb (read_E x) okE
  have hf := verified hb (read_F x) okF
  change _=0 at he hf
  have h1 := (div_eq_iff hn).mpr ((sub_eq_zero.mp he).trans (mul_comm _ _))
  have h2 := (div_eq_iff hn).mpr ((sub_eq_zero.mp hf).trans (mul_comm _ _))
  rw [input3,h1,h2]
  simp only [poly,p,ParamCheck.expand,val,Int.cast_zero,Int.cast_one,zero_add,
    mul_zero,add_zero,mul_one,map_zero,map_one]
  ring

lemma fourth_inverse (hb : val x B=0) :
    val x inv4*((poly x)^7).coeff 4=1 := by
  have he := verified hb ((lit x radix inv4).times' (power_read x 7 4)) ok4
  change _=val x [1] at he
  simpa only [val,Int.cast_one,mul_zero,add_zero] using he

lemma recover_l (hb : val x B=0) (h17 : ((poly x)^7).coeff 17=l*((poly x)^7).coeff 4) :
    l=val x L := by
  have he := verified hb ((lit x radix inv4).times' (power_read x 7 17)) ok17
  rw [h17,mul_left_comm,fourth_inverse hb,mul_one] at he
  exact he

end MF01.LastGate.Orbit
