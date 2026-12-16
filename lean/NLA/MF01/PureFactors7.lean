import NLA.MF01.PureSplit7

/-! Extract specified monomial factors without dropping any remainder. -/
open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Mon Point)

def divides (p t : Mon) :=
  p.y≤t.y && p.z≤t.z && p.w≤t.w && p.a≤t.a && p.b≤t.b

def remove (p t : Mon) : Mon :=
  ⟨t.y-p.y,t.z-p.z,t.w-p.w,t.a-p.a,t.b-p.b⟩

def quo (p : Mon) (f : Terms) :=
  (f.filter fun t => divides p t.1).map fun t => (remove p t.1,t.2)

def rem (p : Mon) (f : Terms) := f.filter fun t => !(divides p t.1)

variable {R : Type*} [CommRing R]

lemma val_remove (x : Point R) {p t : Mon} (h : divides p t=true) :
    val x p*val x (remove p t)=val x t := by
  simp only [divides,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  have he : p.add (remove p t)=t := by
    simp only [Mon.add,remove,Nat.add_sub_of_le h1,Nat.add_sub_of_le h2,
      Nat.add_sub_of_le h3,Nat.add_sub_of_le h4,Nat.add_sub_of_le h5]
  calc
    _ = val x (p.add (remove p t)) := by simp only [val,Mon.add,pow_add];ring
    _ = _ := by rw [he]

lemma pivot (x : Point R) (p : Mon) (f : Terms) :
    eval x f = val x p * eval x (quo p f) + eval x (rem p f) := by
  induction f with
  | nil => simp [quo,rem,eval]
  | cons t ts ih =>
    rw [eval,ih]
    by_cases h : divides p t.1 = true
    · simp only [quo,rem,List.filter_cons,h,if_true,Bool.not_true,Bool.false_eq_true,
        if_false,List.map_cons,eval,mul_add,← mul_assoc,val_remove x h,add_assoc]
    · simp only [Bool.not_eq_true] at h
      simp only [quo,rem,List.filter_cons,h,Bool.not_false,if_true,Bool.false_eq_true,
        if_false,eval]
      ring

lemma pivot_last (x : Point R) {p : Mon} {f : Terms} (h : rem p f=[]) :
    eval x f = val x p*eval x (quo p f) := by
  rw [pivot x p f,h,eval,add_zero]

def Zrow (f : Terms) : Terms :=
  f.map fun t => (⟨cost W t.1-7,t.1.z,t.1.w,t.1.a,t.1.b⟩,t.2)

def Srow (f : Terms) : Terms :=
  f.map fun t => (⟨t.1.y,t.1.z,t.1.w,t.1.a,cost W t.1-7⟩,t.2)

lemma zrow_val (z a b c h : R) (f : Terms) :
    eval ⟨z,a,b,c,h⟩ (Zrow f) = scaled W 7 z ⟨1,a,b,c,h⟩ f := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [show Zrow (t::ts)=(⟨cost W t.1-7,t.1.z,t.1.w,t.1.a,t.1.b⟩,t.2)::Zrow ts from rfl,
      eval,ih,scaled]
    simp only [val,one_pow];ring

lemma srow_val (s w a b c : R) (f : Terms) :
    eval ⟨w,a,b,c,s⟩ (Srow f) = scaled W 7 s ⟨w,a,b,c,1⟩ f := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [show Srow (t::ts)=(⟨t.1.y,t.1.z,t.1.w,t.1.a,cost W t.1-7⟩,t.2)::Srow ts from rfl,
      eval,ih,scaled]
    simp only [val,one_pow];ring

variable [IsLocalRing R] [CharP (ResidueField R) 7]
local notation "π" => residue R

lemma eval_res {x : Point R} {p : Point ℤ}
    (h : send π x=send (Int.castRingHom (ResidueField R)) p) (f : Terms)
    (r : ℕ) (he : eval p f%7=(r:ℤ)) : π (eval x f)=r := by
  rw [← eval_send,h,eval_send]
  change ((eval p f:ℤ):ResidueField R) = (r:ResidueField R)
  rw [← mod7_cast,he,Int.cast_natCast]

end MF01.Whole7.PureChart
