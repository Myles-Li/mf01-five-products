import NLA.MF01.JetDirection19

/-! First three rows in the repeated chart. The linearization is
    injective over the residue field. -/

open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets
open JetDifference JetRadix

variable {R : Type*} [CommRing R]

structure Approx (I : Ideal R) (z a b : R) (m s q : R[X]) : Prop where
  degM : m.natDegree ≤ 4
  degS : s.natDegree ≤ 16
  degQ : q.natDegree ≤ 8
  topM : m.coeff 0=1
  linM : m.coeff 1=2
  topS : s.coeff 0=1
  topQ : q.coeff 0=1
  square : ∀ i, i≤18 → (s^2-original z a b m).coeff i ∈ I
  quarter : ∀ i, i≤9 → (q^2-s).coeff i ∈ I

lemma map_original {T : Type*} [CommRing T] (f : R →+* T) (z a b : R) (m : R[X]) :
    (original z a b m).map f=original (f z) (f a) (f b) (m.map f) := by
  simp only [original,fixedPoly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_one,map_C,map_X,map_neg f,map_pow f,map_mul f,map_ofNat f,map_intCast f,
    Polynomial.map_sum]

lemma original_zero (m : R[X]) : original 0 0 0 m=m := by
  simp [original,fixedPoly]

variable [IsLocalRing R] {I : Ideal R} {z a b : R} {m s q m' s' q' : R[X]}
local notation "π" => residue R

structure Repeated (I : Ideal R) (z a b : R) (D : (ResidueField R)[X]) : Prop where
  two : (2:ResidueField R)≠0
  small : ∀ x∈ I, π x=0
  rz : π z=0
  ra : π a=0
  rb : π b=0
  degree : D.natDegree=1
  unit : D.coeff 0=1

variable {D : (ResidueField R)[X]}

lemma Approx.specialize (h : Approx I z a b m s q) (w : Repeated I z a b D)
    (hm : m.map π=D^4) : s.map π=D^2 ∧ q.map π=D := by
  have zero (p : R[X]) (hp : p.coeff 0=1) : (p.map π).coeff 0=1 := by rw [coeff_map,hp,map_one]
  have dd : (D^2).natDegree ≤ 16 := by rw [natDegree_pow,w.degree];decide
  have hd : (D^2).coeff 0=1 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero D,w.unit,one_pow]
  have hs : s.map π=D^2 := by
    apply unique_root w.two (natDegree_map_le.trans h.degS) dd (zero s h.topS) hd
    intro i hi
    have hh := w.small _ (h.square i (by omega))
    rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,map_original,
      w.rz,w.ra,w.rb,original_zero,hm,coeff_sub,sub_eq_zero] at hh
    rw [hh,← pow_mul]
  refine ⟨hs,?_⟩
  apply unique_root w.two (natDegree_map_le.trans h.degQ) (w.degree.le.trans (by decide))
    (zero q h.topQ) w.unit
  intro i hi
  have hh := w.small _ (h.quarter i (by omega))
  rwa [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,hs,coeff_sub,sub_eq_zero] at hh

lemma linear_input {d : R} {v : (ResidueField R)[X]}
    (h : FirstP d m m' v) (hd : π d=0) (hz : π z=0) :
    FirstP d (original z a b m) (original z a b m') v := by
  unfold original
  have hu := (h.mul_left ((1+C (-(2*z))*X)^19) hd).add
    (FirstP.const d (fixedPoly z a+C b*X^13))
  simpa only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,
    map_C,map_neg π,map_mul π,hz,mul_zero,neg_zero,map_zero,zero_mul,add_zero,one_pow,one_mul] using hu

variable [PreValuationRing R] [NoZeroDivisors R]

theorem Repeated.unique (w : Repeated I z a b D)
    (h : Approx I z a b m s q) (g : Approx I z a b m' s' q')
    (hm : m.map π=D^4) (hm' : m'.map π=D^4) :
    agrees I m m' ∧ agrees I s s' ∧ agrees I q q' := by
  obtain ⟨hs,hq⟩ := h.specialize w hm
  obtain ⟨hs',hq'⟩ := g.specialize w hm'
  apply three I h.degM h.degS h.degQ g.degM g.degS g.degQ (hm.trans hm'.symm)
    (hs.trans hs'.symm) (hq.trans hq'.symm)
  intro d u v r hI nd rd hu hv hr
  apply injective_first w.two w.degree w.unit (hu.degree nd h.degM g.degM)
    (hv.degree nd h.degS g.degS) (hr.degree nd h.degQ g.degQ)
    (hu.rigid nd (h.topM.trans g.topM.symm)) (hu.rigid nd (h.linM.trans g.linM.symm))
  · intro i hi
    have hh := (hv.square rd).sub (linear_input (a:=a) (b:=b) hu rd w.rz)
    rw [hs'] at hh
    exact (hh i).zero_mod hI (I.sub_mem (h.square i hi) (g.square i hi))
  intro i hi
  have hh := (hr.square rd).sub hv
  rw [hq'] at hh
  exact (hh i).zero_mod hI (I.sub_mem (h.quarter i hi) (g.quarter i hi))

end MF01.Hermite19.Jets
