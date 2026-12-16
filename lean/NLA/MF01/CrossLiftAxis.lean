import NLA.MF01.CrossLiftBracket

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

lemma choose_level {a : V} {P : V[X]} (ha : a≠0) (hp : P.natDegree≤12) :
    ∃ (s t : V) (Y : V[X]), s≠0 ∧ a=s*t ∧ P=C s*Y ∧
      (π t≠0 ∨ Y.map π≠0) := by
  by_cases hd : C a∣P
  · obtain ⟨Y,hY⟩ := hd
    exact ⟨a,1,Y,ha,(mul_one a).symm,hY,.inl (by rw [map_one];exact one_ne_zero)⟩
  obtain ⟨s,t,Y,hs,ht,-,hY,hn⟩ := offending ha hp hd
  exact ⟨s,t,Y,hs,ht,hY,.inr hn⟩

variable [CharP (ResidueField V) 13]
structure Axis (r : LocalData V 13 13) (D : (ResidueField V)[X])
    (H U K R F I T J : V[X]) (γ η e lam : V) : Prop extends Split r D H U K R γ where
  c0 : D.coeff 0=0
  an : D.coeff 2≠0
  bn : D.coeff 1≠0
  parts : K=I+X^13*T
  ideg : I.natDegree≤12
  fdeg : F.natDegree≤12
  fid : F=r.S^2-r.P-C (r.z^26)*r.Q+C 13*I
  en : η≠0
  level : 13=η*e
  scaled : C γ*U=C η*J
  active : π e≠0 ∨ J.map π≠0
  ls : π lam=0
  zero : (F-C lam*r.Q).coeff 2=0

variable {r : LocalData V 13 13} {D : (ResidueField V)[X]}

lemma Chart.axis (h : Chart r D) (ha : D.coeff 2≠0) (hb : D.coeff 1≠0) :
    ∃ H U K R F I T J γ η e lam, Axis r D H U K R F I T J γ η e lam := by
  obtain ⟨H,U,K,R,γ,hh⟩ := h.split
  let I := K %ₘ X^13
  let T := K /ₘ X^13
  have hi : K=I+X^13*T := (modByMonic_add_div K (X^13)).symm
  have hd : I.natDegree≤12 := by
    have he := natDegree_modByMonic_lt K (monic_X.pow 13)
      (by intro hn;apply_fun natDegree at hn;rw [natDegree_X_pow,natDegree_one] at hn;contradiction)
    rw [natDegree_X_pow] at he
    exact Nat.le_of_lt_succ he
  let F := r.S^2-r.P-C (r.z^26)*r.Q+C 13*I
  have hf : F.natDegree≤12 :=
    natDegree_add_le_of_degree_le ((natDegree_sub_le _ _).trans (max_le r.prog.degG
      ((natDegree_C_mul_le _ _).trans ((Balanced.degree_Q r).le.trans (by decide)))))
      ((natDegree_C_mul_le _ _).trans hd)
  have hz : F.map π=0 := by
    unfold F
    rw [r.prog.quotient,Polynomial.map_add,
      Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_mul,h.face.quotient.1,h.face.quotient.2,h.square,map_C,map_C,
      map_ofNat,zero13,map_zero,map_pow π]
    ring
  have h2 : π (r.Q.coeff 2)≠0 := by
    rw [← coeff_map,h.square,sq,Band.conv]
    norm_num [Finset.sum_range_succ,h.constant_zero,hb]
  obtain ⟨u,hu⟩ := ((residue_ne_zero_iff_isUnit _).mp h2).exists_left_inv
  obtain ⟨η,e,J,he,hl,hj,hn⟩ := choose_level (by norm_num : (13:V)≠0)
    ((natDegree_C_mul_le γ U).trans hh.degree)
  refine ⟨_,_,_,_,F,I,T,J,_,η,e,F.coeff 2*u,hh,h.constant_zero,ha,hb,hi,hd,hf,rfl,
    he,hl,hj,hn,?_,?_⟩
  · rw [map_mul,← coeff_map,hz,coeff_zero,zero_mul]
  rw [coeff_sub,coeff_C_mul,mul_assoc,hu,mul_one,sub_self]

end MF01.LastGate.CrossLift
