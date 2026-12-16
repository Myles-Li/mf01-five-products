import NLA.MF01.CrossLiftEvenData

open Polynomial
namespace MF01.LastGate.CrossLift.Cert
open Digits13 Digits13.Form
variable {F : Type*} [Field F] [CharP F 13] {r : F}

noncomputable def y (r : F) := ev r 0 0 Simple.curve
noncomputable def model (r : F) : Base F :=
  ⟨y r,value r fac,interp r d,interp r a,interp r m,interp r b⟩

omit [CharP F 13] in
lemma i_curve (r : F) : image r Simple.curve=C (y r) := by
  rw [Simple.curve,table,i_row]
  rfl

lemma get_a (hr : ev r 0 0 Simple.gate=0) :
    C (2:F)*interp r d*interp r a=1+X^13*interp r invq := by
  have he := reduce r hr ia
  simp only [i_mul,i_num r 2,i_book,i_add,i_one,i_pow,i_x] at he
  exact he

lemma get_even (hr : ev r 0 0 Simple.gate=0) : even (y r)=interp r w := by
  have he := reduce r hr iw
  simp only [iwExpr,i_book,i_add,i_sub,i_mul,i_pow,i_x,i_curve,
    i_num r 6,i_num r 22,i_num r 55,i_num r 99,i_num r 132] at he
  simp only [even,map_mul,map_pow] at he ⊢
  exact he

lemma get_vel (hr : ev r 0 0 Simple.gate=0) : vel (y r)=interp r v := by
  have he := reduce r hr iv
  simp only [ivExpr,i_book,i_add,i_sub,i_mul,i_pow,i_x,i_curve,
    i_num r 12,i_num r 66,i_num r 220,i_num r 495,i_num r 792,i_num r 924] at he
  simp only [vel,map_mul,map_pow,map_ofNat] at he ⊢
  rw [← he]
  ring

lemma get_odd (hr : ev r 0 0 Simple.gate=0) : odd (y r)=interp r t := by
  have he := reduce r hr it
  simp only [i_book,i_add,i_mul,i_pow,i_x,i_curve,i_num r 2,i_num r 3,i_num r 6] at he
  simp only [odd,map_mul,map_pow] at he ⊢
  exact he

lemma get_p (hr : ev r 0 0 Simple.gate=0) : (model r).P=interp r p := by
  have he := reduce r hr ip
  simp only [i_book,i_sub,i_mul,i_pow,i_row] at he
  rw [Base.P,model]
  simp only [get_even hr]
  exact he

lemma get7 (hr : ev r 0 0 Simple.gate=0) : y r^7=value r y7 := by
  have he := reduce r hr iy7
  rw [i_pow,i_curve,← map_pow,i_row] at he
  exact C_injective he

lemma get_q (hr : ev r 0 0 Simple.gate=0) :
    ev r (y r) 0 Simple.qq=value r q0 := by
  have he := reduce r hr iq0
  have hx : image r X₁=C r := by simp [X₁,image]
  simp only [i_add,i_mul,i_pow,hx,i_curve,i_row,
    i_num r 3,i_num r 6,i_num r 9,i_num r 12,← map_mul,← map_pow,← map_add] at he
  rw [← C_injective he]
  simp [Simple.qq,table,row,ev]
  ring

lemma get_f (hr : ev r 0 0 Simple.gate=0) :
    ev r (y r) 0 Simple.u.p.first=
      4*(-2-4*r)^13*value r fac*(y r)^7*ev r (y r) 0 Simple.u.q.first := by
  rw [Form.same _ _ _ Simple.pp_eq,Form.same _ _ _ Simple.qq_eq,get7 hr,get_q hr]
  have he := reduce r hr ifac
  have hx : image r X₁=C r := by simp [X₁,image]
  have hn : image r (-2)=C (-2:F) := by
    change image r (12*2)=_
    rw [i_mul,i_num r 12,i_num r 2,← map_mul]
    exact congrArg C (by linear_combination 2*(zero13 (F:=F)))
  rw [Simple.pp,table,ev_row_zero]
  simp only [Simple.pp,table,i_row,i_sub,i_mul,i_pow,hn,hx,i_num r 4,
    ← map_mul,← map_pow,← map_sub] at he
  exact C_injective he

end MF01.LastGate.CrossLift.Cert
