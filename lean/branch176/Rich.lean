import Uni
import Mathlib.Tactic.LinearCombination
namespace MF01.Fibre.Uni
variable {F : Type*} [Field F] [CharP F 13] {s u v : F} {a b c d : ℕ}
lemma U.reduced (h : U s a b u) {m q r : ℕ} (hm : U s 300000 m 0)
    (hq : ok q=true) (hr : ok r=true) (ht : congrTest a b m q r=true) :
    U s 300000 r u := by
  rw [h.modulo hm hq hr ht]
  exact read s r hr

lemma U.eqMod (h : U s a b u) (k : U s c d v) {m q : ℕ}
    (hm : U s 300000 m 0) (hq : ok q=true)
    (ht : test (a+300000*300000+12*c) (b+q*m+12*d)=true) : u=v := by
  have he := (h.add ((read s q hq).mul hm)).same k ht
  simpa only [mul_zero,add_zero] using he

omit [CharP F 13] in
lemma rows {u v a b c d e f i j k l m n x y z : F}
    (h0 : a*u^2+b*u*v+c*v^2=0) (h1 : d*u^2+e*u*v+f*v^2=0)
    (h2 : i*u^2+j*u*v+k*v^2=0)
    (hx : x*a+y*d+z*i=l) (hy : x*b+y*e+z*j=m) (hz : x*c+y*f+z*k=n) :
    l*u^2+m*u*v+n*v^2=0 := by
  rw [← hx,← hy,← hz]
  linear_combination x*h0+y*h1+z*h2
end MF01.Fibre.Uni
