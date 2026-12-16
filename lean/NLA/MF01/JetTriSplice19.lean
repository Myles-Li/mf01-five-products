import NLA.MF01.JetTriRows19

open Polynomial
namespace MF01.JetRadix.Tri

def matches3 (d e : ℤ) (x y : Tri Seq) :=
  matches0 d e x.c y.c ∧ matches0 d e x.x y.x ∧ matches0 d e x.y y.y

def constant3 (x : Tri Seq) :=
  onlyConstants x.c=true ∧ onlyConstants x.x=true ∧ onlyConstants x.y=true

variable {R S : Type*} [CommRing R] [CommRing S]
variable {d e : ℕ} {x y : Tri Seq} {z a q b t : R}

lemma add_splice {A B D P Q S : R[X]} (k : R[X])
    (h : Splice (C t) A B D) (g : Splice (C t) P Q S) :
    Splice (C t) (A+k*P) (B+k*Q) (D+k*S) := by
  constructor
  · linear_combination h.1+k*g.1
  rw [show B+k*Q-(D+k*S)=(B-D)+k*(Q-S) by ring]
  exact dvd_add h.2 (dvd_mul_of_dvd_right g.2 _)

lemma splice_total (v : R) {D E : ℤ} {u w : R}
    (hu : u*(D:R)=1) (hw : w*(E:R)=1)
    (hx : valid3 true d x) (hy : valid3 false e y) (h : matches3 D E x y)
    (hz : t*z*19=0) (ha : t*a=0) (hq : t∣q) (hb : t∣b) :
    Splice (C t) (total z a 0 v d x*C u) (total q b 0 v e y*C w) (total 0 0 0 v d x*C u) := by
  have g := add_splice (C v^2)
    (add_splice (C v)
      (splice_sum hu hw hx.1 hy.1 h.1 hz ha hq hb)
      (splice_sum hu hw hx.2.1 hy.2.1 h.2.1 hz ha hq hb))
    (splice_sum hu hw hx.2.2 hy.2.2 h.2.2 hz ha hq hb)
  simpa only [total,value,lift,add_mul,mul_assoc] using g

variable (z a b v : R)

lemma total_const (h : constant3 x) :
    total z a b v d x=C ((total z a b v d x).coeff 0) := by
  simp only [total,value,lift,← map_pow,coeff_add,coeff_C_mul]
  rw [sum_const _ _ _ _ h.1,sum_const _ _ _ _ h.2.1,sum_const _ _ _ _ h.2.2]
  simp only [coeff_C_zero,map_add,map_mul,map_pow]

lemma total_map (d : ℕ) (f : R →+* S) (x : Tri Seq) :
    (total z a b v d x).map f=total (f z) (f a) (f b) (f v) d x := by
  simp only [total,value,lift,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    JetRadix.sum_map,map_C]

lemma out_norm {u : R} {k n : ℕ} {D : ℤ}
    (hu : u*(D:R)=1) (h : System.norm d n k x D) :
    (total z a b v d x*C u).natDegree≤n ∧ (total z a b v d x*C u).coeff k=1 := by
  obtain ⟨hd,he⟩ := System.total_norm z a b v h
  refine ⟨natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact hd),?_⟩
  rw [coeff_mul_C,he,mul_comm,hu]

lemma relation_map (f : R →+* S) (h : Hermite19.Jets.Cubic.relation v) :
    Hermite19.Jets.Cubic.relation (f v) := by
  rw [Hermite19.Jets.Cubic.relation,← map_pow,h,map_add,map_mul,map_ofNat,map_ofNat]

end MF01.JetRadix.Tri
