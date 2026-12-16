import NLA.MF01.First7
import NLA.MF01.Table7A
import NLA.MF01.Table7B
import NLA.MF01.Table7C
import NLA.MF01.Table7D

open Polynomial
namespace MF01.Sat7
open Terms19 Terms19.Pack7

variable {K : Type*} [Field K] [CharP K 7] {S B L E : K[X]}

def pt (a c d : K) : Point K := ⟨1,a,c,d,0⟩

lemma seven : (7:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 7

lemma inputA (b c d : K) :
    reflect 32 (header 1 1 b c d) = rev (pt b c d) tabA.p := by
  have hj :
    1^7*(d+5*((1:K)^4-1*1^3+b*1^2-c*1+d)) = 6*d+5*b+2*c := by
    linear_combination -c*(seven (K:=K))
  rw [reversed,front,hj]
  norm_num [tabA,tabA_p,rev,Pack7.read,mon,pt,map_ofNat]
  ring

lemma inputB (a c d : K) :
    reflect 32 (header 1 a (3*a^2) c d) = rev (pt a c d) tabB.p := by
  have hj :
    1^7*(d+5*((1:K)^4-a*1^3+(3*a^2)*1^2-c*1+d)) = 6*d+5+2*a+a^2+2*c := by
    linear_combination (-a+2*a^2-c)*(seven (K:=K))
  rw [reversed,front,hj]
  norm_num [tabB,tabB_p,rev,Pack7.read,mon,pt,map_ofNat]
  ring

omit [CharP K 7] in
lemma inputC (b c d : K) :
    reflect 32 (header 0 0 b c d) = rev (pt b c d) tabC.p := by
  rw [reversed,front]
  norm_num [tabC,tabC_p,rev,Pack7.read,mon,pt,map_ofNat]
  ring

omit [CharP K 7] in
lemma inputD (c d : K) :
    reflect 32 (header 0 1 3 c d) = rev (pt (0:K) c d) tabD.p := by
  rw [reversed,front]
  norm_num [tabD,tabD_p,rev,Pack7.read,mon,pt,map_ofNat]
  ring

end MF01.Sat7
