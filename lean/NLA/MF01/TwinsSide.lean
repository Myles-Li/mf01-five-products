import NLA.MF01.TwinsRecover

/-! The coefficients of the scaled roots, both exactly in the
valuation ring and in the residue field. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom

structure Side {F : Type*} [Field F] (k : ℕ) (P U : F[X]) (H j : F) : Prop where
  degP : P.natDegree≤8
  topP : P.coeff 8=1
  degU : U.natDegree≤4
  topU : U.coeff 4=1
  step : (U^2-P).natDegree≤3
  third : (U^2-P).coeff 3=j
  sixth : (P^2).coeff 6=H
  vanish : ∀ i, 7≤ i → i<k → (P^2).coeff i=0

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

lemma step_degree {P U Q W D : V[X]} {t b : V}
    (ht : t≠0) (hp : Fits t 8 P Q) (hu : Fits t 4 U W)
    (he : U^2-P=C b*D) (hd : D.natDegree<4) :
    (W^2-Q).natDegree≤3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hh := congrArg (fun p : V[X] => p.coeff i) he
  rw [coeff_sub,hp.coeff,hu.sq_coeff,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (hd.trans_le hi),mul_zero] at hh
  apply mul_right_cancel₀ (pow_ne_zero (8-i) ht)
  rw [coeff_sub,sub_mul,zero_mul];exact hh

lemma side_of {P U Q W A D : V[X]} {t : V} {k : ℕ} {H j l : ResidueField V}
    (hk : 7<k) (hp : Fits t 8 P Q) (hu : Fits t 4 U W) (hd : (W^2-Q).natDegree≤3)
    (hf : Compare t 16 6 k (Q^2) A) (hg : Compare t 8 3 8 (W^2-Q) D)
    (ha : A.map π=C H*(X^6*(1+C l*X))) (he : D.map π=C j*X^3) :
    Side k (Q.map π) (W.map π) H j ∧
    ∃ v, (Q^2).coeff 7=t*v ∧ π v=H*l := by
  have hs : (Q.map π^2).coeff 6=H := by
    rw [← Polynomial.map_pow,hf.middle,ha,coeff_C_mul,coeff_X_pow_mul _ 6 0]
    simp
  have hj : (W.map π^2-Q.map π).coeff 3=j := by
    rw [← Polynomial.map_pow,← Polynomial.map_sub,hg.middle,he,coeff_C_mul_X_pow,if_pos rfl]
  refine ⟨⟨natDegree_map_le.trans hp.degree,by rw [coeff_map,hp.top,map_one],
    natDegree_map_le.trans hu.degree,by rw [coeff_map,hu.top,map_one],?_,hj,hs,?_⟩,
    A.coeff 7,?_,?_⟩
  · rw [← Polynomial.map_pow,← Polynomial.map_sub]
    exact natDegree_map_le.trans hd
  · intro i hi hi'
    rw [← Polynomial.map_pow]
    exact hf.vanish _ (by omega) hi'
  · rw [hf.late _ (by decide) hk,show 7-6=(1:ℕ) by decide,pow_one]
  rw [← coeff_map,ha,coeff_C_mul,coeff_X_pow_mul _ 6 1,coeff_add,coeff_mul_X,
    coeff_C_zero,coeff_one,if_neg (by decide : (1:ℕ)≠0),zero_add]

variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Blocks f} {r : Roots g}

namespace Chart
variable (z : Chart r)
lemma stepL : (z.U^2-z.P).natDegree≤3 :=
  step_degree z.live z.fitP z.fitU r.lower.sqP r.lower.degT

lemma stepR : (z.W^2-z.Q).natDegree≤3 := by
  have he := congrArg (taylor (1:V)) r.lower.sqQ
  rw [map_sub,taylor_pow,taylor_mul,taylor_C] at he
  exact step_degree z.live z.fitQ z.fitW he (by rw [natDegree_taylor];exact r.lower.degD)

lemma exactL (i : ℕ) (hl : 8≤ i) (hr : i<12) : (z.P^2).coeff i=0 :=
  z.highL.zero i (by omega) hr ((natDegree_C_mul_le _ _).trans_lt (r.upper.degT.trans_le hl))

lemma exactR (i : ℕ) (hl : 8≤ i) (hr : i<14) : (z.Q^2).coeff i=0 :=
  z.highR.zero i (by omega) hr (by rw [natDegree_taylor]
                                   exact (natDegree_C_mul_le _ _).trans_lt (r.upper.degD.trans_le hl))

end Chart
end MF01.LastGate.ContactLift.Ends.Twins
