import NLA.MF01.CrossLiftModel

open Polynomial
namespace MF01.LastGate.CrossLift.Cert
open Digits13 Digits13.Form
variable {F : Type*} [Field F] [CharP F 13] {r : F}

structure Column where
  h : Sheet
  dy : Line
  df : Line
  dg : Line
  da : Sheet
  dm : Sheet
  db : Sheet
  dp : Sheet
  low : Sheet
  top : Sheet
  rem : Sheet

namespace Column
variable (s : Column)

noncomputable def motionAt (r : F) : Move F :=
  ⟨interp r s.h,value r s.dy,value r s.df,value r s.dg,
    interp r s.da,interp r s.dm,interp r s.db⟩

def result := vary (entry b) (entry m) (entry p) (entry s.db) (entry s.dm) (entry s.dp)

def compatible (r : F) (x : Jet Form) (u : Jet F) :=
  ev r 0 0 x.val=u.val ∧ ev r 0 0 x.var=u.var

lemma transfer (r : F) : Transfer (compatible r) := by
  refine ⟨⟨ev_num _ _ _ 2,ev_zero _ _ _⟩,?_,?_,?_⟩
  · intro a b u v h k
    exact ⟨(ev_add _ _ _ _ _).trans (congrArg₂ (·+·) h.1 k.1),
      (ev_add _ _ _ _ _).trans (congrArg₂ (·+·) h.2 k.2)⟩
  · intro a b u v h k
    exact ⟨(ev_sub _ _ _ _ _).trans (congrArg₂ (·-·) h.1 k.1),
      (ev_sub _ _ _ _ _).trans (congrArg₂ (·-·) h.2 k.2)⟩
  intro a b u v h k
  refine ⟨(ev_mul _ _ _ _ _).trans (congrArg₂ (·*·) h.1 k.1),?_⟩
  change ev r 0 0 (a.var*b.val+a.val*b.var)=u.var*v.val+u.val*v.var
  rw [ev_add,ev_mul,ev_mul,h.1,k.1,h.2,k.2]

omit [CharP F 13] in
lemma entries (r : F) (u v : Sheet) :
    ∀ i, compatible r (jet (entry u) (entry v) i)
      (jet (interp r u).coeff (interp r v).coeff i) :=
  fun i => ⟨(interp_coeff _ _ i).symm,(interp_coeff _ _ i).symm⟩

theorem terminal (hr : ev r 0 0 Simple.gate=0)
    (he : (model r).variation (s.motionAt r)=interp r s.dp) :
    (s.motionAt r).output (model r)=
      ⟨ev r 0 0 s.result.fst,ev r 0 0 s.result.snd,
        ev r 0 0 s.result.left,ev r 0 0 s.result.right⟩ := by
  rw [Move.output,get_p hr,he]
  obtain ⟨u,v,w,x⟩ := (transfer r).eval (entries r b s.db) (entries r m s.dm) (entries r p s.dp)
  exact Four.ext u.2.symm v.2.symm w.2.symm x.2.symm

structure Check (r n : F) (o : Four F) : Prop where
  deg : s.h.length≤2 ∧ s.da.length≤13 ∧ s.db.length≤8 ∧ s.low.length≤13 ∧ s.rem.length≤7
  high : X^13*(interp r s.dm-C 2*(interp r d*interp r s.h))=
    C (value r s.dg)*(C 2*(interp r d*interp r a)-1)
  mid : X^13*(C 2*(interp r s.h*interp r a+interp r d*interp r s.da))+
    C (value r s.dg)*interp r p=interp r s.low+X^26*interp r s.top
  root : C 2*(interp r b*interp r s.db)-
    (X^13*interp r s.h+C (value r s.dg)*interp r a)=interp r s.rem+C n*X^7
  gap : (model r).variation (s.motionAt r)=interp r s.dp
  fst : ev r 0 0 s.result.fst=o.fst
  snd : ev r 0 0 s.result.snd=o.snd
  left : ev r 0 0 s.result.left=o.left
  right : ev r 0 0 s.result.right=o.right

lemma slope {n : F} {o : Four F} (hr : ev r 0 0 Simple.gate=0) (h : s.Check r n o) :
    Slope (model r) (s.motionAt r) n o := by
  obtain ⟨hh,ha,hb,hl,hk⟩ := h.deg
  refine ⟨degree _ _ _ hh,degree _ _ _ ha,degree _ _ _ hb,?_,?_,?_,?_,?_⟩
  · intro i
    have he := congrArg (fun U : F[X] => U.coeff (i+13)) h.high
    rw [coeff_X_pow_mul,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_sub,coeff_C_mul,
      coeff_one,if_neg (by omega)] at he
    simp only [model,motionAt]
    linear_combination he
  · intro i hi
    have he := congrArg (fun U : F[X] => U.coeff (i+13)) h.mid
    rw [← get_p hr,Base.P,coeff_add,coeff_X_pow_mul,coeff_C_mul,coeff_C_mul,
      coeff_sub,coeff_C_mul,coeff_add (interp r s.low),coeff_X_pow_mul',if_neg (by omega),
      coeff_eq_zero_of_natDegree_lt ((degree r s.low 12 hl).trans_lt (by omega : 12 < i+13))] at he
    simp only [model,motionAt] at he ⊢
    linear_combination he
  · intro i hi
    have he := congrArg (fun U : F[X] => U.coeff i) h.root
    rw [coeff_sub,coeff_C_mul,coeff_add (interp r s.rem),coeff_C_mul_X_pow,if_neg (by omega),
      coeff_eq_zero_of_natDegree_lt ((degree r s.rem 6 hk).trans_lt (by omega : 6 < i)),
      add_zero,sub_eq_zero] at he
    exact he
  · have he := congrArg (fun U : F[X] => U.coeff 7) h.root
    rw [coeff_sub,coeff_C_mul,coeff_add,coeff_X_pow_mul',if_neg (by decide),zero_add,
      coeff_C_mul,coeff_add,coeff_C_mul_X_pow,if_pos rfl,
      coeff_eq_zero_of_natDegree_lt ((degree r s.rem 6 hk).trans_lt (by decide : 6 < 7)),
      zero_add] at he
    exact he
  rw [terminal _ hr h.gap,h.fst,h.snd,h.left,h.right]

end Column
end MF01.LastGate.CrossLift.Cert
