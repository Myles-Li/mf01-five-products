import NLA.MF01.EndsTripleActual

/-! If the middle projection is smaller by q, replace the first
homogeneous coordinate by q times itself. No denominator appears in
the valuation ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends
open Quarter
section
variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V

lemma deeper {S B L E J Z : V[X]} {u v d q k : V}
    (hn : u≠0 ∨ v≠0) (hr : LastRoot S B L E u v)
    (hd : d≠0) (hj : B^2-S=C d*J) (hk : d=q^2*k) (hk0 : π k=0)
    (hz : ∀ i, project B E i=q*project B Z i) :
    Relation (B.map π) (J.map π) (Z.map π) ((L.map π)^2) := by
  have hq : q≠0 := fun h => hd (by rw [hk,h,zero_pow (by decide : 2≠0),zero_mul])
  have hk' : k≠0 := fun h => hd (by rw [hk,h,mul_zero])
  obtain ⟨w,a,b,c,hw,ha,hb,hc,hn',he⟩ := conic (hn.imp_left (mul_ne_zero hq)) hk' hk0
  refine ⟨π a,π b,π c,hn',he,fun i => ?_⟩
  have h := eval_rows hr i
  rw [rows,Quad.atPair,hj] at h
  dsimp only at h
  rw [project_scale,hz,hk] at h
  have hx : a*project B J i-2*b*project B Z i+c*project B (L^2) i=0 := by
    apply mul_left_cancel₀ hw
    rw [mul_add,mul_sub,← mul_assoc,← ha,← mul_assoc w c,← hc,
      show w*(2*b*project B Z i)=2*(w*b)*project B Z i by ring,← hb]
    linear_combination h
  apply_fun π at hx
  rwa [map_add,map_sub,map_mul,map_mul,map_mul,map_mul,map_ofNat,project_map,
    project_map,project_map,Polynomial.map_pow,map_zero] at hx

end

namespace Triple
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]

local notation "π" => residue V

def Later (c : IntegralUnit V 12 14) (b : V) (J E : V[X]) : Prop :=
  ∀ (q k : V) (Z : V[X]), b=q^2*k → π k=0 →
    (∀ i, project c.B E i=q*project c.B Z i) →
    axis c.reduce.B (Z.map π) → project c.reduce.B (Z.map π) .fifth≠0 →
    axis c.reduce.B (J.map π) ∧ ¬(X-1)^2∣J.map π

theorem later (c : IntegralUnit V 12 14) {b d : V} {L E J : V[X]}
    (hb : b≠0) (hd : d≠0) (hj : c.B^2-c.S=C b*J)
    (hl : c.L=C d*L) (he : c.E=C d*E)
    (ho : c.reduce.B=oct (ResidueField V))
    (hn : J.map π≠0) (hdeg : (J.map π).natDegree≤6) (hx : X^3∣J.map π)
    (hq : ¬axis c.reduce.B ((L.map π)^2)) :
    Later c b J E := by
  intro q k Z hk hk0 hz ha hp
  obtain ⟨x,y,hxy,hr⟩ := c.prog.full.root
  rw [hl,he] at hr
  have h := deeper (hxy.imp_right (mul_ne_zero hd)) (change_root hr) hb hj hk hk0 hz
  have h' := force_axis h ha hp hq
  exact ⟨h',fun hy => miss ho hn hdeg hx hy h'⟩

lemma zero_case {F : Type*} [Field F] [CharP F 13]
    {S B A L E : F[X]} (hb : B=oct F) (h : Tail S B A L E)
    (hx : X^6∣A) (hy : (X-1)^4∣A+C 0) (hn : A≠0) :
    ∃ z : F, z≠0 ∧ A=C z*X^6*(X-1)^5*(X+4) := by
  have he := remainder hb h hx hy
  rw [map_zero,zero_mul,rem8,sub_eq_zero] at he
  have hq := X_pow_dvd_iff.mp (quotient hb h hx hy) 0 (by decide)
  rw [map_zero,zero_mul,sub_zero,coeff_add,h.zeroL,zero_add,coeff_C_zero] at hq
  rw [hq,map_zero,zero_mul] at he
  obtain ⟨h1,h2,h3⟩ := read_l hb h hx hy
  rw [mul_zero] at h1 h2
  have hl : L=C (L.coeff 4)*X^4+C (4*L.coeff 4)*X^3 := by
    ext i
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    by_cases hi : 4 < i
    · rw [if_neg (by omega),if_neg (by omega),zero_add]
      exact coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt hi)
    interval_cases i <;> simp [h.zeroL,h1,h2,h3]
  have ha : A=C (L.coeff 4)*X^6*(X-1)^5*(X+4) := by
    rw [h.equation,he,hb,oct]
    conv_lhs => lhs;rhs;rw [hl]
    rw [map_mul,map_ofNat]
    ring
  exact ⟨_,fun hz => hn (by rw [ha,hz,map_zero,zero_mul,zero_mul,zero_mul]),ha⟩

def Refined (c : IntegralUnit V 12 14) : Prop :=
  ∃ (d b u : V) (A J L E : V[X]), d≠0 ∧ b≠0 ∧ π b=0 ∧
    c.θ=d*u ∧ c.S^2-c.P=C d*A ∧ c.B^2-c.S=C b*J ∧
    c.L=C d*L ∧ c.E=C d*E ∧ A.map π≠0 ∧ J.map π≠0 ∧
    X^6∣A.map π ∧ (X-1)^4∣A.map π+C (π u) ∧
    X^3∣J.map π ∧ (J.map π).natDegree≤6 ∧
    Tail c.reduce.S c.reduce.B (A.map π) (L.map π) (E.map π) ∧
    rem8 c.reduce.B (E.map π)=C (π u)*(X^3*v (ResidueField V)) ∧
    ¬axis c.reduce.B ((L.map π)^2) ∧
    (π u=0 ∨ (axis c.reduce.B (J.map π) ∧ ¬(X-1)^2∣J.map π)) ∧
    Later c b J E ∧
    (π u=0 → ∃ z : ResidueField V, z≠0 ∧ A.map π=C z*X^6*(X-1)^5*(X+4))

theorem refine_actual {c : IntegralUnit V 12 14} {t : ResidueField V}
    (h : Earliest c t) (ht : 1+t=0) (hr : Constraints c) : Refined c := by
  have ho : c.reduce.B=oct (ResidueField V) := by
    rw [h.octic,Quarter.oct,oct,show t= -1 by linear_combination ht,map_neg,map_one];ring
  obtain ⟨d,b,u,A,J,L,E,hd,hb,h0,hu,hg,hj,hl,he,hn,hJ,hx,hy,hjx,hdeg,hT,hr,hq,hc⟩ := hr
  refine ⟨d,b,u,A,J,L,E,hd,hb,h0,hu,hg,hj,hl,he,hn,hJ,hx,hy,hjx,hdeg,hT,hr,hq,hc,
    later c hb hd hj hl he ho hJ hdeg hjx hq,?_⟩
  intro hzero
  rw [hzero] at hy
  exact zero_case ho hT hx hy hn

end Triple
end MF01.LastGate.ContactLift.Ends
