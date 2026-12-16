import NLA.MF01.DigitPoly13

/-! Quadratic elimination by a Horner recursion. There is no nonzero
leading-coefficient condition. The accumulator starts at the empty list. -/
namespace MF01.Digits13.Form

structure Res where
  weight : Form
  trace : Form
  mixed : Form
  norm : Form

def accum (a b c : Form) : List Form → Res
  | [] => ⟨1,0,0,0⟩
  | u::v =>
    let s := accum a b c v
    ⟨a*s.weight, 2*u*s.weight+s.mixed,
      -b*(u*s.weight+s.mixed)-a*c*s.trace,
      u^2*s.weight+u*s.mixed+c*s.norm⟩

variable {F : Type*} [Field F] [CharP F 13]
variable (x y z : F)

omit [CharP F 13] in
lemma ev_two : ev x y z 2=2 := ev_num x y z 2

omit [CharP F 13] in
lemma ev_stack (u : Form) (v : List Form) :
    ev x y z (stack (u::v))=ev x y z u+z*ev x y z (stack v) := by
  cases v <;> simp [stack]

local notation "f" => ev x y z

theorem accum_spec {a b c : Form} (hq : f a*z^2+f b*z+f c=0) (v : List Form) :
    let s := accum a b c v
    ∃ T : F, f s.norm=f (stack v)*T ∧
      f s.weight*f (stack v)+f a*T=f a*f s.trace ∧
      f s.mixed=f s.weight*z*f (stack v)+(-f b-f a*z)*T := by
  induction v with
  | nil =>
    refine ⟨0,?_,?_,?_⟩ <;> simp [accum,stack]
  | cons u v ih =>
    let s := accum a b c v
    obtain ⟨T,h0,h1,h2⟩ := ih
    change f s.norm=_ at h0
    change f s.weight*_+_=f a*f s.trace at h1
    change f s.mixed=f s.weight*z*_+_ at h2
    refine ⟨f u*f s.weight+(-f b-f a*z)*T,?_,?_,?_⟩
    · change f (u^2*s.weight+u*s.mixed+c*s.norm)=_
      rw [ev_add,ev_add,ev_mul,ev_mul,ev_mul,ev_pow,h0,h2,ev_stack]
      linear_combination f (stack v)*T*hq
    · change f (a*s.weight)*_+_=f a*f (2*u*s.weight+s.mixed)
      simp only [ev_add,ev_mul,ev_two,ev_stack,h2]
      ring
    · change f (-b*(u*s.weight+s.mixed)-a*c*s.trace)=
        f (a*s.weight)*z*f (stack (u::v))+_
      simp only [ev_sub,ev_neg,ev_mul,ev_add,ev_stack,h2]
      linear_combination f c*h1-(f s.weight*f (stack v)+f a*T)*hq

theorem accum_zero {a b c : Form} {v : List Form}
    (hq : f a*z^2+f b*z+f c=0) (hv : f (stack v)=0) :
    f (accum a b c v).norm=0 := by
  obtain ⟨T,h,_⟩ := accum_spec x y z hq v
  rw [h,hv,zero_mul]

end MF01.Digits13.Form
