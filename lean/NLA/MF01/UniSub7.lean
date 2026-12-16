import NLA.MF01.Uni7

namespace MF01.Whole7.Uni
open Terms19 (Mon Point)
abbrev Table := Point Terms

def repeatPow (s : Terms) : ℕ → Expr 0
  | 0 => const 1
  | n+1 => .mul (repeatPow s n) (.leaf 0 s)

def mon (p : Table) (m : Mon) : Expr 0 :=
  .mul (.mul (.mul (.mul (repeatPow p.y m.y) (repeatPow p.z m.z))
    (repeatPow p.w m.w)) (repeatPow p.a m.a)) (repeatPow p.b m.b)

def applyTable (p : Table) : Terms → Expr 0
  | [] => .leaf 0 []
  | t::ts => .add (.mul (mon p t.1) (const t.2)) (applyTable p ts)

def takeDigits (k : ℕ) : ℕ → ℤ → Terms
  | 0,_ => []
  | i+1,v =>
    let q := v % (2^(k*(i+1))) / (2^(k*i))
    (⟨0,i,0,0,0⟩,q)::takeDigits k i v

def verified (p : Table) (f g : Terms) (n k : ℕ) :=
  let e := applyTable p (mod7 f)
  let t := takeDigits k n (e.shiftCode k)
  test k n e t && mod7 t == g

variable {R : Type*} [CommRing R]

def specialize (p : Table) (r : R) : Point R :=
  ⟨eval (pt r) p.y,eval (pt r) p.z,eval (pt r) p.w,eval (pt r) p.a,eval (pt r) p.b⟩

lemma repeat_val (s : Terms) (r : R) (n : ℕ) :
    Expr.atPoint (pt r) (repeatPow s n)=eval (pt r) s ^ n := by
  induction n with
  | zero => simp [repeatPow,const,Expr.atPoint,eval,val]
  | succ n ih => rw [repeatPow,Expr.atPoint,ih,pow_succ];rfl

lemma mon_val (p : Table) (r : R) (m : Mon) :
    Expr.atPoint (pt r) (mon p m)=val (specialize p r) m := by
  simp only [mon,Expr.atPoint,repeat_val,specialize,val]

lemma apply_val (p : Table) (r : R) (f : Terms) :
    Expr.atPoint (pt r) (applyTable p f)=eval (specialize p r) f := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [applyTable,Expr.atPoint,Expr.atPoint,mon_val,ih,eval]
    simp [const,Expr.atPoint,eval,val]

theorem verified_sound {r : R} (h7 : (7:R)=0) {n k : ℕ} (hr : r^n=0)
    {p : Table} {f g : Terms} (h : verified p f g n k=true) :
    eval (specialize p r) f=eval (pt r) g := by
  simp only [verified,Bool.and_eq_true,beq_iff_eq] at h
  rw [eval_mod7 h7 (specialize p r),← apply_val,test_sound hr h.1,eval_mod7 h7,h.2]

end MF01.Whole7.Uni
