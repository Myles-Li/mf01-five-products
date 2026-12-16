import NLA.MF01.TwinsEighthScale

/-! A two-row test at a moving left center and the fixed right endpoint.
Constants are absent, including the unknown normalized endpoint difference. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]
variable {B J : R[X]} {l : R}

noncomputable def firstProbe (F : R[X]) := F.coeff 5+3*F.coeff 6

noncomputable def movingProbe (α l : R) (F : R[X]) :=
  (1-α)^2*(taylor 1 F).coeff 3-2*(1-α)*(taylor 1 F).coeff 2-
    (taylor α F).coeff 1+(taylor 1 F).coeff 1+4*(1-α)^2*(l+1+α)*F.coeff 4

noncomputable def probe5 (α : R) := 10*(1-α)^2-20*(1-α)-5*α^4+5
noncomputable def probe6 (α : R) := 20*(1-α)^2-30*(1-α)-6*α^5+6

lemma probe_identity (α : R) (hd : J.natDegree≤6) (hb : B.coeff 7=4*l) :
    firstProbe J=project B J .fifth+3*project B J .sixth ∧
    movingProbe α l J=probe5 α*project B J .fifth+probe6 α*project B J .sixth-
      (1-α)^2*project B J .skew := by
  have hh : rem8 B J=J := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),
      map_zero,zero_mul,sub_zero]
  simp only [firstProbe,movingProbe,project,hh,hb,true_and]
  have he : J=pack 7 J.coeff := by
    ext i
    rw [coeff_pack]
    split
    · rfl
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  rw [congrArg (taylor 1) he,congrArg (taylor α) he]
  simp only [pack,Finset.sum_range_succ,Finset.sum_range_zero,map_add,map_zero,taylor_mul,
    taylor_C,taylor_pow,taylor_X,coeff_add,coeff_C_mul,coeff_X_add_C_pow,probe5,probe6]
  norm_num [Nat.choose]
  ring

variable {Z Q : R[X]} {α : R}

lemma Common.probe (h : Common (project B J) (project B Z) (project B Q) 1 1)
    (α : R) (hb : B.coeff 7=4*l) (hj : J.natDegree≤6) (hz : Z.natDegree≤6) (hq : Q.natDegree≤6) :
    ∃ u v, (u≠0 ∨ v≠0) ∧
      (⟨firstProbe J,firstProbe Z,firstProbe Q⟩ : Quad R).atPair u v=0 ∧
      (⟨movingProbe α l J,movingProbe α l Z,movingProbe α l Q⟩ : Quad R).atPair u v=0 := by
  obtain ⟨u,v,hu,he⟩ := h
  obtain ⟨a,b⟩ := probe_identity α hj hb
  obtain ⟨c,d⟩ := probe_identity α hz hb
  obtain ⟨e,f⟩ := probe_identity α hq hb
  refine ⟨u,v,hu,?_,?_⟩
  · simp only [Quad.atPair,a,c,e];linear_combination he .fifth+3*he .sixth
  simp only [Quad.atPair,b,d,f]
  linear_combination probe5 α*he .fifth+probe6 α*he .sixth-(1-α)^2*he .skew

end MF01.LastGate.ContactLift.Ends.Twins
