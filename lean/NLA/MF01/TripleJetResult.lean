import NLA.MF01.TripleJetLift

/-! Return to physical units and discard all auxiliary coordinates
of the weighted calculation. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple

noncomputable def patternK (F : Type*) [Field F] : F[X] :=
  C 7*(X-1)^4+C 11*(X-1)^3+C 12*(X-1)^2+C 6*(X-1)+C 12

lemma patternK_read {F : Type*} [Field F] (i : ℕ) (hi : i<5) :
    (taylor 1 (patternK F)).coeff i=(![12,6,12,11,7] : Fin 5 → F) ⟨i,hi⟩ := by
  simp only [patternK,map_add,taylor_pow,map_sub,taylor_X,taylor_one,map_one,add_sub_cancel_right,
    taylor_mul,taylor_C,coeff_add,coeff_C_mul]
  interval_cases i <;> simp [coeff_X_pow,coeff_X,coeff_C]

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r} {h : Layer z}
local notation "π" => residue V


variable [CharP (ResidueField V) 13] {hh : Terminal z h} {x : Jet V} {s : V}

lemma Located.image (m : Located hh x s) {y : V} (hy : x.l*y=1)
    {u : ℕ → V} (hu : x.QuotData s u) :
    (liftFive y (x.rem s u)).map π=C (z.e^4)*patternK (ResidueField V) := by
  suffices he : taylor 1 ((liftFive y (x.rem s u)).map π)=
      taylor 1 (C (z.e^4)*patternK (ResidueField V)) by
    have ht := congrArg (taylor (-1:ResidueField V)) he
    rwa [taylor_taylor,taylor_taylor,neg_add_cancel,taylor_zero,taylor_zero] at ht
  rw [taylor_mul,taylor_C]
  ext i
  by_cases hi : i<5
  · have hr : π (x.rem s u i)=
        (π x.l)^i*z.e^4*((![12,6,12,11,7] : Fin 5 → ResidueField V) ⟨i,hi⟩) := by
      rw [hu.remainder π m.small i hi,(m.toPlaced.system hh).read i hi,← m.toPlaced.E];rfl
    rw [coeff_C_mul,patternK_read i hi,← map_one π,← map_taylor,coeff_map,← atOne,read_five,
      if_pos hi,map_mul,map_pow,hr,← mul_assoc,← mul_assoc,← mul_pow,← map_mul,
      mul_comm y,hy,map_one,one_pow,one_mul]
  have hv : (patternK (ResidueField V)).natDegree≤4 := by unfold patternK;compute_degree
  have hi' : 4 < i := by omega
  have hn : ((liftFive y (x.rem s u)).map π).natDegree < i :=
    natDegree_map_le.trans_lt ((lift_degree _ _).trans_lt hi')
  rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];exact hn),
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];exact hv.trans_lt hi'),mul_zero]

lemma Located.normalized_column (m : Located hh x s) :
    ∃ n : V, f.b=z.t^10*n ∧ π n≠0 ∧
      C (π n)*f.J.map π=C (z.e^2)*patternJ (ResidueField V) := by
  obtain ⟨n,hn⟩ := m.ten
  obtain ⟨p,hp,_,he⟩ := m.column
  have hpn : p=x.l^4*n := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 30 m.nz) (pow_ne_zero 6 m.toPlaced.live_l))
    rw [← hp,hn,m.t];ring
  have hn0 : π n≠0 := by
    obtain ⟨a,ha⟩ := hh.ratio
    rw [hn,mul_assoc] at ha
    have ht : 1=n*a := mul_left_cancel₀ (pow_ne_zero 10 z.live) (by rw [mul_one];exact ha)
    intro hz
    have hx := congrArg π ht
    rw [map_one,map_mul,hz,zero_mul] at hx
    exact one_ne_zero hx
  refine ⟨n,hn,hn0,?_⟩
  rw [hpn,map_mul,map_pow,map_mul,map_mul,mul_assoc,mul_assoc] at he
  exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 4 m.unit)) he

structure Record (z : Chart r) (n v : V) (K : V[X]) : Prop where
  nonzero : z.e≠0
  upper : f.d=z.t^15*v
  upper_unit : π v≠0
  high : C (π v)*f.A.map π=C (z.e^3)*X^6*(X-1)^5*(X+4)
  lower : f.b=z.t^10*n
  lower_unit : π n≠0
  column : C (π n)*f.J.map π=C (z.e^2)*patternJ (ResidueField V)
  remainder : r.U∣C v*r.T-C (z.t^5)*K
  image : K.map π=C (z.e^4)*patternK (ResidueField V)

theorem Located.record (m : Located hh x s) : ∃ n v K, Record z n v K := by
  obtain ⟨n,hn,hn0,hJ⟩ := m.normalized_column
  obtain ⟨v,hv,hv0,hA,_,_⟩ := hh.leading
  obtain ⟨y,hy⟩ := ((residue_ne_zero_iff_isUnit _).mp m.unit).exists_right_inv
  obtain ⟨u,hu⟩ := x.quotient s
  refine ⟨n,v,liftFive y (x.rem s u),hh.data.nonzero,hv,hv0,hA,hn,hn0,hJ,?_,m.image hy hu⟩
  rw [m.scaled_division hy hu v hv,add_sub_cancel_right]
  exact dvd_mul_right _ _

def Recorded (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Block f) (r : Roots g) (z : Chart r) (n v : V) (K : V[X]),
    Record z n v K

theorem record (H : Residual c) : Recorded c := by
  obtain ⟨f,g,r,z,h,hh⟩ := H
  obtain ⟨x,s,m⟩ := locate hh
  exact ⟨f,g,r,z,m.record⟩

end MF01.LastGate.ContactLift.Ends.Triple
