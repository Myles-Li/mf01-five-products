import NLA.MF01.OrdinaryExclude

open Polynomial IsLocalRing
namespace MF01.Hermite19

variable {V : ValuationSubring K}

lemma integral_program [CharP (ResidueField V) 19] {P : V[X]} {S B L E : K[X]}
    (h : Six (P.map V.toSubring.subtype) S B L E) :
    ∃ s b l e, Six P s b l e := by
  have hi : CoeffIn V.toSubring (P.map V.toSubring.subtype) := by
    intro n
    rw [coeff_map]
    exact (P.coeff n).property
  obtain ⟨a,s,b,l,e,hh,ha,_,_,_,_⟩ :=
    h.lift hi (by norm_num) (inverse_two_mem V (inferInstance : CharP (ResidueField V) 19)
      (by decide))
  have he : a = P := Polynomial.map_injective _ Subtype.val_injective ha
  subst a
  exact ⟨s,b,l,e,hh⟩

lemma unit_translate {q g : K} {M R S B L E : K[X]} (hq : 2*q=1)
    (h : Six ((X+C q)^9*(X-C q)^19*M+
      (C (g*q^13*3985034625)*X^19+C (19*g*q^5)*R)) S B L E) :
    ∃ s b l e, Six (X^9*(X-1)^19*taylor (-q) M +
      C (g*q^5)*(C (q^8*3985034625)*((X-C q)^19+C (q^19)) + C 19*taylor (-q) R)) s b l e := by
  have ht := (h.translate (-q)).shift (g*q^13*3985034625*q^19)
  refine ⟨taylor (-q) S,taylor (-q) B,taylor (-q) L-C (L.eval (-q)),
    taylor (-q) E+taylor (-q) B*C (L.eval (-q))-C (g*q^13*3985034625*q^19),?_⟩
  convert ht using 1
  · rfl
  have he : (X-C q)-C q=X-1 := by
    have hq' := congrArg (C : K →+* K[X]) hq
    rw [map_mul,map_ofNat,map_one] at hq'
    linear_combination -hq'
  simp only [map_add,map_sub,taylor_mul,taylor_pow,taylor_C,taylor_X,map_neg,
    ← sub_eq_add_neg,sub_add_cancel,he,map_mul C,map_pow C]
  ring

lemma unit_program [CharP (ResidueField V) 19] {q g : V} {m r : V[X]}
    {s b l e : K[X]} (hq : 2*q=1)
    (h : Six ((X+C (q:K))^9*(X-C (q:K))^19*m.map V.toSubring.subtype+
      (C ((g:K)*(q:K)^13*3985034625)*X^19+
      C (19*(g:K)*(q:K)^5)*r.map V.toSubring.subtype)) s b l e) :
    ∃ S B L E : V[X], Six (X^9*(X-1)^19*taylor (-q) m +
      C (g*q^5)*endpoint q r) S B L E := by
  have hq' := congrArg V.toSubring.subtype hq
  rw [map_mul,map_ofNat,map_one] at hq'
  obtain ⟨S,B,L,E,h0⟩ := unit_translate (q:=(q:K)) hq' h
  apply integral_program (S:=S) (B:=B) (L:=L) (E:=E)
  simp only [endpoint,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_sub,Polynomial.map_C,Polynomial.map_one,map_taylor,
    map_neg V.toSubring.subtype,map_mul V.toSubring.subtype,map_pow V.toSubring.subtype,
    map_ofNat V.toSubring.subtype]
  exact h0

def SpecialProgram (V : ValuationSubring K) : Prop :=
  ∃ (q g : V) (r m S B L E : V[X]), 2*q=1 ∧
    (∀ i, r.coeff i = (rest.getD i 0 : V)*q^(27-i)) ∧
    m.Monic ∧ m.natDegree = 4 ∧ m.map (residue V) = X^3*(X-1) ∧
    g ≠ 0 ∧ residue V g = 0 ∧
    Six (X^9*(X-1)^19*m+C g*endpoint q r) S B L E

lemma special_program [CharP (ResidueField V) 19]
    {M S B L E : ℝ[X]} {g t w : ℝ} (hm : M.Monic) (hd : M.natDegree = 4) (hg : g ≠ 0)
    (h : Rows ((X+1)^9*(X-1)^19*M+C g*H-C t) S B L E w)
    {k : V} {v : V} {u : Fin 4 → V}
    (hv : (v:K)*(k:K)^13 = emb g)
    (hu : ∀ i, (u i:K)*(k:K)^(i.val+1)=emb (M.coeff (3-i.val))) :
    SpecialProgram V := by
  have h2 := two_unit V
  obtain ⟨q,hq⟩ := isUnit_iff_exists_inv.mp h2
  let g0 := v*k^13
  let y : Fin 4 → V := fun i => u i*(k*q)^(i.val+1)
  have hy (i : Fin 4) : (y i:K) = emb (M.coeff (3-i.val))*(q:K)^(i.val+1) := by
    change (u i:K)*((k:K)*(q:K))^(i.val+1) = _
    rw [mul_pow,← mul_assoc,hu]
  have hg0 : (g0:K) = emb g := by
    change (v:K)*V.toSubring.subtype (k^13) = _
    rw [map_pow];exact hv
  have hg' : g0*q^5 ≠ 0 := by
    have hv' : g0 ≠ 0 := by
      intro he
      have hz := (_root_.map_ne_zero emb).mpr hg
      exact hz (by rw [← hg0,he];rfl)
    have hq' : q ≠ 0 := by intro he;rw [he,mul_zero] at hq;exact zero_ne_one hq
    exact mul_ne_zero hv' (pow_ne_zero 5 hq')
  obtain ⟨m,hmap,hmm,hmd,_⟩ := lift_M M hm hd q y hy
  obtain ⟨r,hr,hrc⟩ := lift_rest q
  obtain ⟨s,b,l,e,hs⟩ := normal_six hd h (q:K)
  rw [← hmap,← hr,← hg0] at hs
  obtain ⟨S',B',L',E',h0⟩ := unit_program (g:=g0) hq hs
  have htm : (taylor (-q) m).Monic := by rw [Monic,leadingCoeff_taylor];exact hmm
  have htd : (taylor (-q) m).natDegree = 4 := by rw [natDegree_taylor,hmd]
  obtain ⟨hg'',hm'⟩ := only_special (residue V) h2 htm htd hg'
    (endpoint_residue (residue V) hq r) h0
  exact ⟨q,g0*q^5,r,taylor (-q) m,S',B',L',E',hq,hrc,htm,htd,hm',hg',hg'',h0⟩

end MF01.Hermite19
