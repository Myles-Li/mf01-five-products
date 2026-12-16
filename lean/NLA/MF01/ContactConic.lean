import NLA.MF01.ContactQuarterFront

/-! Three homogeneous coordinates can be normalized together. The
extra factor d in the first coordinate breaks their conic into two
lines after reduction, including both boundary points. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter
variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V

theorem conic {u v d : V} (hn : u≠0 ∨ v≠0) (hd : d≠0) (h0 : π d=0) :
    ∃ k a b c : V, k≠0 ∧ d*u^2=k*a ∧ u*v=k*b ∧ v^2=k*c ∧
      (π a≠0 ∨ π b≠0 ∨ π c≠0) ∧ π a*π c=0 := by
  classical
  let M : Finset V := {d*u^2,u*v,v^2}
  obtain ⟨k,hk,hm⟩ := least M ⟨v^2,by simp [M]⟩
  obtain ⟨a,ha⟩ := hm (d*u^2) (by simp [M])
  obtain ⟨b,hb⟩ := hm (u*v) (by simp [M])
  obtain ⟨c,hc⟩ := hm (v^2) (by simp [M])
  have hk' : k≠0 := by
    intro h
    rw [h,zero_mul] at ha hc
    rcases hn with h1|h1
    · exact mul_ne_zero hd (pow_ne_zero 2 h1) ha
    exact pow_ne_zero 2 h1 hc
  have good (x y : V) (ht : x=k*y) (he : k=x) : π y≠0 := by
    have hy : y=1 := mul_left_cancel₀ hk' (ht.symm.trans (he.symm.trans (mul_one k).symm))
    rw [hy,map_one];exact one_ne_zero
  refine ⟨k,a,b,c,hk',ha,hb,hc,?_,?_⟩
  · simp only [M,Finset.mem_insert,Finset.mem_singleton] at hk
    exact hk.imp (good _ _ ha) (Or.imp (good _ _ hb) (good _ _ hc))
  have he : a*c=d*b^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hk')
    rw [show k^2*(a*c)=k*a*(k*c) by ring,← ha,← hc,
      show k^2*(d*b^2)=d*(k*b)^2 by ring,← hb]
    ring
  rw [← map_mul,he,map_mul,h0,zero_mul]

variable {R F : Type*} [CommRing R] [CommRing F]

lemma project_scale (B A : R[X]) (d : R) (i : Row) :
    project B (C d*A) i=d*project B A i := by
  cases i <;> simp only [project,rem8,coeff_sub,coeff_C_mul] <;> ring

lemma project_map (B A : R[X]) (f : R →+* F) (i : Row) :
    f (project B A i)=project (B.map f) (A.map f) i := by
  cases i <;> simp only [project,rem8,coeff_sub,coeff_C_mul,coeff_map,map_mul,map_sub,map_ofNat]

def Relation (B J E Q : F[X]) : Prop :=
  ∃ a b c : F, (a≠0 ∨ b≠0 ∨ c≠0) ∧ a*c=0 ∧
    ∀ i, a*project B J i-2*b*project B E i+c*project B Q i=0

lemma relation {S B L E J : V[X]} {u v d : V}
    (hn : u≠0 ∨ v≠0) (hr : LastRoot S B L E u v)
    (hd : d≠0) (h0 : π d=0) (hj : B^2-S=C d*J) :
    Relation (B.map π) (J.map π) (E.map π) ((L.map π)^2) := by
  obtain ⟨k,a,b,c,hk,ha,hb,hc,hn',he⟩ := conic hn hd h0
  refine ⟨π a,π b,π c,hn',he,fun i => ?_⟩
  have h := eval_rows hr i
  rw [rows,Quad.atPair,hj] at h
  dsimp only at h
  rw [project_scale] at h
  have hx : a*project B J i-2*b*project B E i+c*project B (L^2) i=0 := by
    apply mul_left_cancel₀ hk
    rw [mul_add,mul_sub,← mul_assoc,← ha,← mul_assoc k c,← hc,
      show k*(2*b*project B E i)=2*(k*b)*project B E i by ring,← hb]
    linear_combination h
  apply_fun π at hx
  rwa [map_add,map_sub,map_mul,map_mul,map_mul,map_mul,map_ofNat,project_map,
    project_map,project_map,Polynomial.map_pow,map_zero] at hx

end MF01.LastGate.ContactLift.Quarter
