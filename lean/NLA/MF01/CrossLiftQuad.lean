import NLA.MF01.CrossLiftRead

open Polynomial
namespace MF01.LastGate.CrossLift

section
variable {R : Type*} [Mul R] [Sub R] [Add R] [OfNat R 2]

def quad (b m : ℕ → R) (p : Packet R) : R × R :=
  let a := p.t4*p.t4
  let f := 2*p.t2*p.t4+p.t3*p.t3-b 6*a
  let g := 2*p.t1*p.t4+2*p.t2*p.t3-b 5*a
  let h := 2*p.t1*p.t3+p.t2*p.t2-b 4*a
  let k := 2*p.t1*p.t2-b 3*a
  (g-m 5*f,2*k-b 7*h-(2*m 3-b 7*m 4)*f)

def det (p q : Packet R) := p.first*q.second-p.second*q.first

def one (p q : Packet R) := comb q.first p.first p q
def two (p q : Packet R) := comb q.second p.second p q

end

variable {F : Type*} [Field F] {P B T J D : F[X]}

lemma quad_actual (b : F[X]) (h0 : T.coeff 0=0) (ht : T.natDegree≤4)
    (hd : D.natDegree≤3)
    (hh : ∀ i : Row, project b (T^2) i=project b (D^2) i*project b (T^2) .sixth) :
    quad b.coeff (D^2).coeff (actual T)=(0,0) := by
  have hm : (D^2).natDegree≤6 := by rw [natDegree_pow];omega
  have h5 := hh .fifth
  have h3 := hh .skew
  have hn (i : ℕ) (hi : 4 < i) := coeff_eq_zero_of_natDegree_lt (ht.trans_lt hi)
  simp only [project,low_rem hm] at h3 h5
  simp only [rem8,coeff_sub,coeff_C_mul] at h3 h5
  simp only [sq T,Centered.coeff_conv] at h3 h5
  norm_num [Finset.sum_range_succ,h0,hn 5 (by decide),hn 6 (by decide),
    hn 7 (by decide),hn 8 (by decide)] at h3 h5
  simp only [quad,actual,Prod.mk.injEq]
  exact ⟨by linear_combination h5,by linear_combination h3⟩

namespace Packet
def scale (a : F) (p : Packet F) : Packet F :=
  ⟨a*p.t4,a*p.t3,a*p.t2,a*p.t1,a*p.first,a*p.second⟩

lemma quad_scale {b m : ℕ → F} {p : Packet F} (a : F) (h : quad b m p=(0,0)) :
    quad b m (scale a p)=(0,0) := by
  simp only [quad,scale,Prod.mk.injEq] at h ⊢
  exact ⟨by linear_combination a^2*h.1,by linear_combination a^2*h.2⟩

lemma quad_cancel {b m : ℕ → F} {p : Packet F} {a : F} (ha : a≠0)
    (h : quad b m (scale a p)=(0,0)) : quad b m p=(0,0) := by
  have he : scale a⁻¹ (scale a p)=p := by ext <;> simp [scale,ha]
  rw [← he]
  exact quad_scale _ h

lemma row {b m : ℕ → F} {α β u v : F} {p q : Packet F}
    (hn : α≠0 ∨ β≠0) (he : α*u=β*v) (h : quad b m (comb α β p q)=(0,0)) :
    quad b m (comb v u p q)=(0,0) := by
  rcases hn with ha|hb
  · apply quad_cancel ha
    rw [show scale α (comb v u p q)=scale v (comb α β p q) by
      ext <;> simp only [scale,comb] <;> simp only [mul_sub,← mul_assoc,he,mul_comm v β,mul_comm v α]]
    exact quad_scale _ h
  apply quad_cancel hb
  rw [show scale β (comb v u p q)=scale u (comb α β p q) by
    ext <;> simp only [scale,comb] <;> simp only [mul_sub,← mul_assoc,← he,mul_comm u α,mul_comm u β]]
  exact quad_scale _ h

end Packet
end MF01.LastGate.CrossLift
