import NLA.MF01.LastAffine
import NLA.MF01.IntegralRows
import NLA.MF01.ValuationTransfer

/-! Keep a primitive pair in a valuation ring. Its image under any
unital specialization to a nonzero ring is a genuine common root. -/
open Polynomial
namespace MF01
variable {R T : Type*} [CommRing R] [CommRing T]

structure PrimitiveRows (P S B L E : R[X]) : Prop extends Six P S B L E where
  primitive : ∃ u v : R, (u=1 ∨ v=1) ∧ LastRoot S B L E u v

lemma PrimitiveRows.map {P S B L E : R[X]} (h : PrimitiveRows P S B L E)
    (φ : R →+* T) :
    PrimitiveRows (P.map φ) (S.map φ) (B.map φ) (L.map φ) (E.map φ) := by
  obtain ⟨u,v,hn,he⟩ := h.primitive
  refine ⟨h.toSix.map φ,φ u,φ v,?_,he.map φ⟩
  rcases hn with rfl|rfl
  · exact .inl (map_one _)
  · exact .inr (map_one _)

lemma PrimitiveRows.full [Nontrivial R] {P S B L E : R[X]}
    (h : PrimitiveRows P S B L E) : FullRows P S B L E := by
  obtain ⟨u,v,hn,he⟩ := h.primitive
  refine ⟨h.toSix,u,v,?_,he⟩
  rcases hn with rfl|rfl
  · exact .inl one_ne_zero
  · exact .inr one_ne_zero

variable {K : Type*} [Field K] (V : ValuationSubring K)

lemma normalize_pair {u v : K} (h : u≠0 ∨ v≠0) :
    ∃ (t : K) (a b : V), (a=1 ∨ b=1) ∧ V.subtype a=t*u ∧ V.subtype b=t*v := by
  by_cases hu : u=0
  · have hv := h.resolve_left (not_not.mpr hu)
    exact ⟨v⁻¹,0,1,.inr rfl,by rw [map_zero,hu,mul_zero],by rw [map_one,inv_mul_cancel₀ hv]⟩
  by_cases hv : v=0
  · exact ⟨u⁻¹,1,0,.inl rfl,by rw [map_one,inv_mul_cancel₀ hu],by rw [map_zero,hv,mul_zero]⟩
  rcases V.mem_or_inv_mem (v/u) with ha|ha
  · refine ⟨u⁻¹,1,⟨v/u,ha⟩,.inl rfl,by rw [map_one,inv_mul_cancel₀ hu],?_⟩
    exact div_eq_inv_mul v u
  rw [inv_div] at ha
  refine ⟨v⁻¹,⟨u/v,ha⟩,1,.inr rfl,?_,by rw [map_one,inv_mul_cancel₀ hv]⟩
  exact div_eq_inv_mul u v

lemma FullRows.integral {P : V[X]} {S B L E : K[X]} (h : FullRows (P.map V.subtype) S B L E)
    (h2 : IsUnit (2:V)) :
    ∃ s b l e : V[X], PrimitiveRows P s b l e ∧ s.map V.subtype=S ∧
      b.map V.subtype=B ∧ l.map V.subtype=L ∧ e.map V.subtype=E := by
  have hp : CoeffIn V.toSubring (P.map V.subtype) := by
    intro i
    rw [coeff_map]
    exact (P.coeff i).property
  obtain ⟨x,hx⟩ := h2.exists_right_inv
  have hx' := congrArg V.subtype hx
  rw [map_mul,map_ofNat,map_one] at hx'
  have hn : (2:K)≠0 := left_ne_zero_of_mul_eq_one hx'
  have hi : (2:K)⁻¹ ∈ V.toSubring := by
    rw [inv_eq_of_mul_eq_one_right hx']
    exact x.property
  obtain ⟨p,s,b,l,e,h6,ep,es,eb,el,ee⟩ := h.toSix.lift hp hn hi
  have he : p=P := Polynomial.map_injective V.subtype Subtype.val_injective ep
  subst p
  refine ⟨s,b,l,e,⟨h6,?_⟩,es,eb,el,ee⟩
  obtain ⟨u,v,huv,hr⟩ := h.root
  obtain ⟨t,a,d,had,ha,hd⟩ := normalize_pair V huv
  refine ⟨a,d,had,LastRoot.reflect_map V.subtype Subtype.val_injective ?_⟩
  rw [ha,hd]
  rw [← es,← eb,← el,← ee] at hr
  exact hr.scale t

end MF01
