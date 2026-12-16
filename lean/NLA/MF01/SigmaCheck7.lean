import NLA.MF01.SigmaJet7

/-! Reduce powers using σ^6=7 and Y^6=26. Collect every coefficient
and check its vanishing in the same quotient. -/
namespace MF01.Whole7.SigmaJet

def normal (t : Atom) : Atom :=
  ⟨t.i%6,t.j,t.l%6,t.v*7^(t.i/6)*26^(t.l/6)⟩

def same (p q : Atom) := p.i==q.i && p.j==q.j && p.l==q.l

def gather (p : Atom) : Sum → ℤ
  | [] => 0
  | q::qs => (if same p q then q.v else 0)+gather p qs

def rest (p : Atom) (f : Sum) := f.filter fun t => !(same p t)

def gone (k : Bool) (p : Atom) (v : ℤ) : Bool :=
  v%49==0 || (v%7==0 && !(keep k (p.i+6) p.j))

def verify (k : Bool) : ℕ → Sum → Bool
  | _,[] => true
  | 0,_::_ => false
  | n+1,t::ts => gone k t (t.v+gather t ts) && verify k n (rest t ts)

def minus (p : Atom) : Atom := ⟨p.i,p.j,p.l,-p.v⟩
def check (k : Bool) (f g : Sum) : Bool :=
  verify k 500 ((f ++ g.map minus).map normal)

variable {R : Type*} [CommRing R] {s w y : R} {k : Bool}

lemma reduce_power {x u : R} (h : x^6=u) (n : ℕ) :
    x^n=x^(n%6)*u^(n/6) := by
  rw [← h,← pow_mul,← pow_add,Nat.mod_add_div]

lemma normal_val (hs : s^6=7) (hy : y^6=26) (w : R) (t : Atom) :
    atomVal s w y (normal t)=atomVal s w y t := by
  simp only [atomVal,normal,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [reduce_power hs t.i,reduce_power hy t.l]
  ring

lemma map_val (hs : s^6=7) (hy : y^6=26) (w : R) (f : Sum) :
    total s w y (f.map normal)=total s w y f := by
  induction f with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons,total,normal_val hs hy,ih,total]

lemma gather_val (s w y : R) (p : Atom) (f : Sum) :
    total s w y f = s^p.i*w^p.j*y^p.l*(gather p f:R)+total s w y (rest p f) := by
  induction f with
  | nil => simp [total,rest,gather]
  | cons t ts ih =>
    rw [total,gather,ih,Int.cast_add,mul_add]
    by_cases h : same p t=true
    · simp only [rest,List.filter_cons,h,Bool.not_true,Bool.false_eq_true,if_false,if_true]
      simp only [same,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨hi,hj⟩,hl⟩ := h
      rw [atomVal,hi,hj,hl,add_assoc]
    · simp only [if_neg h,Int.cast_zero,mul_zero,zero_add]
      simp only [Bool.not_eq_true] at h
      simp only [rest,List.filter_cons,h,Bool.not_false,if_true,total]
      ring

lemma gone_val (h : Small k s w) (hs : s^6=7) {p : Atom} {v : ℤ}
    (hv : gone k p v=true) : s^p.i*w^p.j*(v:R)=0 := by
  simp only [gone,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,
    ← Int.dvd_iff_emod_eq_zero] at hv
  rcases hv with ⟨q,rfl⟩|⟨⟨q,rfl⟩,hq⟩
  · have hz : s^12=0 := by
      have hh : keep k 12 0=false := by cases k <;> decide
      simpa using h _ _ hh
    have he : (49:R)=0 := by
      rw [show (49:R)=7^2 by ring,← hs,← pow_mul];exact hz
    rw [Int.cast_mul,Int.cast_ofNat,he,zero_mul,mul_zero]
  · rw [Int.cast_mul,Int.cast_ofNat,← hs,← mul_assoc,mul_right_comm (s^p.i) (w^p.j),← pow_add,h _ _ hq,
      zero_mul]

lemma verify_sound (h : Small k s w) (hs : s^6=7) (y : R)
    {n : ℕ} {f : Sum} (hf : verify k n f=true) : total s w y f=0 := by
  induction n generalizing f with
  | zero => cases f <;> simp_all only [verify,total,Bool.false_eq_true]
  | succ n ih =>
    cases f with
    | nil => rfl
    | cons t ts =>
      simp only [verify,Bool.and_eq_true] at hf
      rw [total,gather_val s w y t,ih hf.2,add_zero,atomVal,← mul_add,
        ← Int.cast_add,mul_right_comm,gone_val h hs hf.1,zero_mul]

lemma check_sound (h : Small k s w) (hs : s^6=7) (hy : y^6=26)
    {f g : Sum} (hc : check k f g=true) : total s w y f=total s w y g := by
  unfold check at hc
  have he := verify_sound h hs y hc
  have hg : total s w y (g.map minus) = -total s w y g := by
    clear hc he
    induction g with
    | nil => simp [total]
    | cons t ts ih =>
      rw [List.map_cons,total,ih,total]
      simp only [atomVal,minus,Int.cast_neg];ring
  rw [map_val hs hy,append,hg,← sub_eq_add_neg,sub_eq_zero] at he
  exact he

end MF01.Whole7.SigmaJet
