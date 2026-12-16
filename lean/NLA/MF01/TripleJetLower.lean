import NLA.MF01.TriplePlacement

/-! The fourth Taylor coefficient is constrained even if the
coordinate of t vanishes after simultaneous scaling. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
namespace Jet
variable {R : Type*} [CommRing R]

def lower (x : Jet R) (s : R) : ℕ → R
  | 0 => x.l^4*(3*x.e^2+s^10*x.u)
  | 1 => x.l^3*(6*x.d*x.e+s^5*x.v)
  | 2 => x.l^2*x.w
  | 3 => x.l*x.j
  | 4 => x.k
  | _ => 0

lemma lower_eq (x : Jet R) (s : R) (i : ℕ) (hi : i<5) :
    x.err s i*(s^3*x.l)^(10-i) = s^30*x.l^6*x.lower s i := by
  interval_cases i <;> simp only [err,lower,Nat.reduceSub] <;> ring

end Jet

lemma fourth {F : Type*} [Field F] {J D : F[X]}
    (h1 : X^3∣J) (h2 : J.natDegree≤6) (h3 : (X-1)^5∣J-X^6*D) :
    (taylor 1 D).coeff 4+3*(taylor 1 D).coeff 3+
      3*(taylor 1 D).coeff 2+(taylor 1 D).coeff 1=0 := by
  obtain ⟨Z,hZ⟩ := h1
  have hn : Z.natDegree<4 := by
    by_cases hz : Z=0
    · rw [hz,natDegree_zero];decide
    rw [hZ,natDegree_mul (pow_ne_zero _ X_ne_zero) hz,natDegree_X_pow] at h2
    omega
  rw [hZ,show X^3*Z-X^6*D=X^3*(Z-X^3*D) by ring] at h3
  have he : IsCoprime ((X-1:F[X])^5) (X^3) := coprime01.symm.pow
  have h4 := X_pow_dvd_iff.mp (Local.shift.mp (he.dvd_of_dvd_mul_left h3)) 4 (by decide)
  rw [map_sub,taylor_mul,taylor_pow,taylor_X,map_one,coeff_sub,
    coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]),
    show (X+1:F[X])^3=X^3+C 3*X^2+C 3*X+1 by rw [map_ofNat];ring,
    add_mul,add_mul,add_mul,coeff_add,coeff_add,coeff_add,mul_assoc (C 3),mul_assoc (C 3),
    coeff_C_mul,coeff_C_mul,one_mul,coeff_X_pow_mul _ 3 1,coeff_X_pow_mul _ 2 2,
    coeff_X_mul] at h4
  linear_combination -h4

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r} {h : Layer z}
local notation "π" => residue V


namespace Placed
variable {x : Jet V} {s : V} (m : Placed z x s)
include m

lemma live_l : x.l≠0 := by
  intro he;exact z.live (by rw [m.t,he,mul_zero])

lemma lower_eq (i : ℕ) (hi : i<5) :
    f.b*atOne r.D i=s^30*x.l^6*x.lower s i := by
  rw [z.read_step,m.err,m.t,Jet.lower_eq _ _ _ hi]

lemma factor :
    ∃ n : V, f.b=s^30*x.l^6*n ∧ ∀ i<5, n*atOne r.D i=x.lower s i := by
  obtain ⟨i,hi,hu⟩ := range_one r.not_four
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  have hb : f.b=s^30*x.l^6*(x.lower s i*v) := by
    rw [← mul_assoc,← m.lower_eq i (by omega),mul_assoc,hv,mul_one]
  refine ⟨_,hb,?_⟩
  intro j hj
  have he := m.lower_eq j hj
  rw [hb,mul_assoc] at he
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 30 m.nz) (pow_ne_zero 6 m.live_l)) he

lemma fourth_eq :
    π x.k + 3*π x.l*π x.j + 3*(π x.l)^2*π x.w +
      6*(π x.l)^3*π x.d*π x.e = 0 := by
  obtain ⟨n,_,hn⟩ := m.factor
  have he := fourth f.leftJ f.boundJ r.low
  have hv : ∀ i, (taylor 1 (r.D.map π)).coeff i=π (atOne r.D i) := by
    intro i
    rw [← map_one π,← map_taylor,coeff_map,atOne]
  simp only [hv] at he
  have eqs (i : ℕ) (hi : i<5) : π n*π (atOne r.D i)=π (x.lower s i) := by
    rw [← map_mul,hn i hi]
  have hh : π (x.lower s 4)+3*π (x.lower s 3)+3*π (x.lower s 2)+π (x.lower s 1)=0 := by
    rw [← eqs 4 (by decide),← eqs 3 (by decide),← eqs 2 (by decide),← eqs 1 (by decide)]
    linear_combination π n*he
  simp only [Jet.lower,map_mul,map_add,map_pow,map_ofNat,m.small,zero_pow (by decide : (5:ℕ)≠0),
    zero_mul,add_zero] at hh
  linear_combination hh

end Placed
end MF01.LastGate.ContactLift.Ends.Triple
