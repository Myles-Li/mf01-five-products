import NLA.MF01.Input7
import NLA.MF01.Sat7First
import NLA.MF01.Sat7Factor
import NLA.MF01.Sat7Simple
import NLA.MF01.Sat7Links

/-! Exhaust the unit-distance residue chart, without assuming that the
residue field is the prime field. -/
open Polynomial
namespace MF01.Sat7
open Terms19 Terms19.Pack7

variable {K : Type*} [Field K] [CharP K 7] {S B L E : K[X]}

lemma classA {b c d : K} (h : Six (header 1 1 b c d) S B L E) :
    b=0 ∧ c=0 ∧ d=0 := by
  let x := pt b c d
  obtain ⟨_,h1,h2,h3,h4,h5⟩ := tabA.rows x h (inputA b c d) tabAtop
    tabA_sqS tabA_sqB tabA_division
  have hg : Pack7.read x fgF0=0 := by
    have hx : Pack7.read x normAL=Pack7.read x fgF0 := by
      simp [x,pt,normAL,fgF0,Pack7.read,mon]
    have hy : Pack7.read x fa0goal=Pack7.read x fgF0 := by
      simp [x,pt,fa0goal,fgF0,Pack7.read,mon]
    have he := normA_eq x
    rw [hx,show Pack7.read x normAT = 0 from h3] at he
    rcases mul_eq_zero.mp he with he|he
    · exact he
    · rw [← hy]; exact fa0sat x he h1 h2 h4 h5
  have hb : b=0 := by
    have he := fg0sat x hg h1 h4
    simpa [x,pt,fg0goal,Pack7.read,mon] using he
  have hc : c=0 := by
    have he := fg1sat x hg h1 h4
    simpa [x,pt,fg1goal,Pack7.read,mon] using he
  exact ⟨hb,hc,by simpa [x,pt,fgF0,Pack7.read,mon,hb,hc] using hg⟩

lemma last_roots (a c d : K)
    (ha : Pack7.read (pt a c d) fd0goal=0)
    (hc : Pack7.read (pt a c d) fd1goal=0) :
    (a=5 ∨ a^2+3*a+6=0) ∧ c+a^2-a+2=0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7 := seven (K:=K)
  let f := frobenius K 7
  have hf (x : K) : f x = x^7 := frobenius_def 7 x
  have e0 : f (a^6+3*a^5+4*a^3+5*a^2+a+4) = 0 := by
    rw [← ha]
    simp only [map_add,map_pow,map_mul,map_ofNat,hf a]
    norm_num [pt,fd0goal,Pack7.read,mon];ring
  have e1 : f (c^2+2*a^2*c+5*a*c+a^4+4*c+5*a^3+5*a^2+3*a+4)=0 := by
    rw [← hc]
    simp only [map_add,map_pow,map_mul,map_ofNat,hf a,hf c]
    norm_num [pt,fd1goal,Pack7.read,mon];ring
  have e2 := (map_eq_zero_iff f f.injective).mp e0
  have e3 := (map_eq_zero_iff f f.injective).mp e1
  have r : ((a-5)*(a^2+3*a+6))^2=0 := by
    linear_combination e2 + (-a^5-2*a^4-4*a^3+28*a^2+77*a+128)*h7
  have s : (c+a^2-a+2)^2=0 := by
    linear_combination e3 + (-a*c-a^3-a)*h7
  rw [sq_eq_zero_iff,mul_eq_zero,sub_eq_zero] at r
  exact ⟨r,eq_zero_of_pow_eq_zero s⟩

lemma classB {a c d : K} (h : Six (header 1 a (3*a^2) c d) S B L E) :
    (a=5 ∨ a^2+3*a+6=0) ∧ c+a^2-a+2=0 ∧ 1-a+3*a^2-c+d=0 := by
  let x := pt a c d
  obtain ⟨_,h1,h2,h3,h4,h5⟩ := tabB.rows x h (inputB a c d) tabBtop
    tabB_sqS tabB_sqB tabB_division
  have h0 : Pack7.read x fbF0=0 := by
    have he := facB_eq x
    rw [show Pack7.read x facBT=0 from h1] at he
    rcases mul_eq_zero.mp he with he|he
    · have hh := fc0sat x he h3 h4
      simp [x,pt,fc0goal,Pack7.read,mon] at hh
    · exact he
  have hg : Pack7.read x normBL=0 := by
    have he := normB_eq x
    have hr : Pack7.read x normBR=Pack7.read x normBL := by
      simp [x,pt,normBR,normBL,Pack7.read,mon]
    rw [hr,show Pack7.read x normBT=0 from fb0sat x h0 h2 h3 h4 h5] at he
    exact (mul_eq_zero.mp he).elim id id
  have q0 := spec0_eq x hg h0
  have q2 := spec2_eq x hg h3
  have q3 := spec3_eq x hg h4
  obtain ⟨ha,hc⟩ := last_roots a c d (fd0sat x q0 q2 q3) (fd1sat x q0 q2 q3)
  refine ⟨ha,hc,?_⟩
  norm_num [x,pt,normBL,Pack7.read,mon] at hg
  linear_combination hg - (a+c)*(seven (K:=K))

end MF01.Sat7
