import NLA.MF01.DepressedScaledRead

/-! In the two projected rows the three column weights are respectively
    (11,27,43) and (13,29,45). The resultant has weight 112. -/
open Polynomial
namespace MF01.LastGate.Depressed.Extra
variable {F : Type*} [Field F] {P U : F[X]} {w l c c' : F} {n : ℕ}
  {b b' j j' e e' q q' f f' : ℕ → F}

def LowWeight (w : F) (n : ℕ) (f g : ℕ → F) := ∀ i, i≤8 → f i*w^(n-i)=g i

def RowWeight (w : F) (p r : Quad F × Quad F) :=
  p.1.a*w^11=r.1.a ∧ p.1.b*w^27=r.1.b ∧ p.1.c*w^43=r.1.c ∧
  p.2.a*w^13=r.2.a ∧ p.2.b*w^29=r.2.b ∧ p.2.c*w^45=r.2.c

lemma LowWeight.rem (h : LowWeight w n f f') (hn : 8≤n)
    (hb : Weighs w 8 b b') (i : ℕ) (hi : i≤8) :
    (f i-f 8*b i)*w^(n-i)=f' i-f' 8*b' i := by
  rw [sub_mul,h i hi,weighted_mul (h 8 (by decide)) (hb i hi) (by omega : n-i=n-8+(8-i))]

lemma LowWeight.cross (h : LowWeight w n f f') (hn : 8≤n)
    (hb : Weighs w 8 b b') (hc : c*w^3=c') :
    (f 3-f 8*b 3-c*(f 6-f 8*b 6))*w^(n-3)=f' 3-f' 8*b' 3-c'*(f' 6-f' 8*b' 6) := by
  rw [sub_mul,h.rem hn hb 3 (by decide),
    weighted_mul hc (h.rem hn hb 6 (by decide)) (by omega : n-3=3+(n-6))]

lemma select_weight (hb : Weighs w 8 b b') (hc : c*w^3=c') (hj : LowWeight w 16 j j')
    (he : LowWeight w 32 e e') (hq : LowWeight w 48 q q') :
    RowWeight w (select c b j e q) (select c' b' j' e' q') :=
  ⟨hj.rem (by decide) hb 5 (by decide),he.rem (by decide) hb 5 (by decide),
    hq.rem (by decide) hb 5 (by decide),hj.cross (by decide) hb hc,
    he.cross (by decide) hb hc,hq.cross (by decide) hb hc⟩

lemma finite_weight (hc : Coupled P U w 1) (hw : w≠0) :
    RowWeight w (finiteRows P (l/w^13)) (finiteRows U l) := by
  have hs := s_weight (l:=l) hc hw
  have hb := b_weight hc
  have hl := l_weight (l:=l) hc hw
  have h3 : P.coeff 3*w^3=U.coeff 3 := by simpa only [pow_one] using hc.one 1 3
  apply select_weight hb h3
  · intro i hi
    rw [sub_mul,hb.conv hb i hi hi,hs i (by omega)]
  · intro i hi
    rw [sub_mul,hs.conv hs i (by omega) (by omega),hb.conv hl i hi (by omega)]
  intro i hi
  exact hl.conv hl i (by omega) (by omega)

lemma RowWeight.scale {p r : Quad F × Quad F} (h : RowWeight w p r) :
    resultant2 p.1 p.2*w^112=resultant2 r.1 r.2 := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  rw [resultant2,resultant2,← ha,← hb,← hc,← hd,← he,← hf]
  ring

theorem scale_R (hc : Coupled P U w 1) (hw : w≠0) :
    R P (l/w^13)*w^112=R U l :=
  (finite_weight hc hw).scale

end MF01.LastGate.Depressed.Extra
