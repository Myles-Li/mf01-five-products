import NLA.MF01.CrossLiftWeight

/-! Read the two linear conditions and the four positive coefficients
    from entries 7 to 12, before forming the terminal quadratics. -/
open Polynomial
namespace MF01.LastGate.CrossLift

@[ext] structure Packet (R : Type*) where
  t4 : R
  t3 : R
  t2 : R
  t1 : R
  first : R
  second : R

section
variable {R : Type*} [Mul R] [Sub R] [OfNat R 2]

def read (b p : ℕ → R) : Packet R :=
  let a := p 12
  let c := p 11-b 7*a
  let d := p 10-b 6*a-b 7*c
  let e := p 9-b 5*a-b 6*c-b 7*d
  let f := p 8-b 4*a-b 5*c-b 6*d-b 7*e
  let g := p 7-b 3*a-b 4*c-b 5*d-b 6*e
  ⟨a,c,d,e,2*c-b 7*a,g-b 7*f⟩

def comb (α β : R) (p q : Packet R) : Packet R :=
  ⟨α*p.t4-β*q.t4,α*p.t3-β*q.t3,α*p.t2-β*q.t2,α*p.t1-β*q.t1,
    α*p.first-β*q.first,α*p.second-β*q.second⟩

end

variable {F : Type*} [Field F] {P B T J : F[X]}

lemma read_comb (α β : F) (b p q : ℕ → F) :
    read b (fun i => α*p i-β*q i)=comb α β (read b p) (read b q) := by
  ext <;> simp only [read,comb] <;> ring

noncomputable def actual (T : F[X]) : Packet F :=
  ⟨T.coeff 4,T.coeff 3,T.coeff 2,T.coeff 1,0,0⟩

namespace Tests
variable (h : Tests B P T J)
include h

lemma window (i : ℕ) (hi : 7 ≤ i) (hi' : i ≤ 12) :
    P.coeff i=T.coeff 1*B.coeff (i-1)+T.coeff 2*B.coeff (i-2)+
       T.coeff 3*B.coeff (i-3)+T.coeff 4*B.coeff (i-4)+J.coeff i := by
  rw [coeff_dvd_sub h.low (by omega : i < 13),coeff_add,mul_comm B,Centered.coeff_conv]
  have hs := Finset.sum_subset (s₁:=Finset.range 5) (s₂:=Finset.range (i+1))
    (f:=fun j => T.coeff j*B.coeff (i-j)) (Finset.range_mono (by omega : 5 ≤ i+1))
    (by
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [coeff_eq_zero_of_natDegree_lt (h.degT.trans_lt (by omega : 4 < j)),zero_mul])
  rw [← hs]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h.zero,zero_mul,zero_add]

lemma packet (hb : B.natDegree≤8) (ht : B.coeff 8=1) : read B.coeff P.coeff=actual T := by
  have hB (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (hb.trans_lt hi)
  have hJ (i : ℕ) (hi : 8 < i) := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt hi)
  ext <;> simp only [read,actual,h.window 7 (by decide) (by decide),
    h.window 8 (by decide) (by decide),h.window 9 (by decide) (by decide),
    h.window 10 (by decide) (by decide),h.window 11 (by decide) (by decide),
    h.window 12 (by decide) (by decide),h.skewJ] <;>
    norm_num [hB 9 (by decide),hB 10 (by decide),hB 11 (by decide),ht,hJ 9 (by decide),
      hJ 10 (by decide),hJ 11 (by decide),hJ 12 (by decide)] <;>
    first | ring1 | linear_combination h.skewT

end Tests
end MF01.LastGate.CrossLift
