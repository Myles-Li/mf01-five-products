import NLA.MF01.PureBinomial19

/-! From the original mixed-characteristic collision to precisely two
    low-degree systems in an arbitrary field of characteristic 19. -/

open Polynomial IsLocalRing
namespace MF01.Hermite19.Pure

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]
variable {s : Scale R F} {z a : R} {m r : R[X]} {f : ℕ → F}

def entry (x y r q : F) (f : ℕ → F) (i : ℕ) :=
  if i≤4 then block x y r q i else (initial.getD (i-5) 0:F)*f (i-5)

noncomputable def window (x y r q : F) (f : ℕ → F) :=
  ∑ i ∈ Finset.range 13, monomial i (entry x y r q f i)

lemma window_coeff (x y r q : F) (f : ℕ → F) {i : ℕ} (hi : i<13) :
    (window x y r q f).coeff i=entry x y r q f i := by
  rw [window,finsetSum_coeff]
  simp only [coeff_monomial,Finset.sum_ite_eq',Finset.mem_range,if_pos hi]

lemma window_degree (x y r q : F) (f : ℕ → F) : (window x y r q f).natDegree < 19 := by
  apply lt_of_le_of_lt _ (by decide : 12<19)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [Finset.mem_range] at hi
  exact (natDegree_monomial_le _).trans (by omega)

namespace Data
variable (d : Data s z a m)

noncomputable def H (f : ℕ → F) :=
  window (s.π d.x) (s.π d.y) (s.π d.r) (s.π d.q) f

lemma head (f : ℕ → F) (i : ℕ) (hi : i ≤ 4) : (d.H f).coeff i=d.base i := by
  rw [H,window_coeff _ _ _ _ _ (by omega),entry,if_pos hi,base]

include d in
lemma high_fixed (n : ℕ) (hn : n≤12) :
    s.L (13+n) (a*((fixed (13+n):R)*z^(13+n-5))) 0 := by
  obtain ⟨w,hw⟩ := s.ub.exists_right_inv
  let c : R := (fixed (13+n):R)
  refine ⟨s.t^(12-n)*d.U*z^(1+n)*w*c,?_,?_⟩
  · rw [Scale.factor,if_neg (by omega),show 13+n-13=n by omega]
    calc
      _ = a*z^7*z^(1+n)*c := by rw [show 13+n-5=7+(1+n) by omega,pow_add];dsimp [c];ring
      _ = s.t^(n+(12-n))*d.U*z^(1+n)*(s.β*w)*c := by rw [d.hu,Nat.add_sub_of_le hn,hw,mul_one]
      _ = _ := by rw [pow_add];ring
  · simp only [map_mul,map_pow,d.rz,zero_pow (by omega : 1+n ≠ 0),mul_zero,zero_mul]

lemma high (e : Arc s z a f)
    (hr : ∀ i, i≤25 → r.coeff (32-i)=(fixed i:R)*z^(i-5))
    (n : ℕ) (hn : n≤12) :
    s.L (13+n) ((translated z a s.β m r).coeff (19-n))
      ((if n=0 then 1 else 0) - extra (d.H f) (s.π d.D) n) := by
  have hp := d.product e (13+n) (by omega)
  rw [show 32-(13+n)=19-n by omega,base,block_zero _ _ _ _ (by omega : 4 < 13+n),zero_add] at hp
  have hf := d.high_fixed n hn
  have hr' := hr (13+n) (by omega)
  rw [show 32-(13+n)=19-n by omega] at hr'
  rw [translated,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,hr']
  have hh := hp.add ((e.beta n hn).add hf)
  convert hh using 1
  rw [add_zero,extra]
  by_cases h6 : 6 ≤ n
  · rw [if_pos (show 19 ≤ 13+n by omega),show 13+n-19=n-6 by omega]
    by_cases h10 : n≤10
    · rw [if_pos (show 6 ≤ n ∧ n ≤ 10 from ⟨h6,h10⟩),d.head f _ (by omega),base]
      ring
    rw [if_neg (show ¬(6 ≤ n ∧ n ≤ 10) by omega),block_zero _ _ _ _ (by omega)]
    ring
  rw [if_neg (show ¬(6 ≤ n ∧ n ≤ 10) by omega),if_neg (show ¬19 ≤ 13+n by omega)]
  ring

variable [CharP F 19]

lemma low_fixed (e : Arc s z a f) (n : ℕ) (hn : n<13) :
    s.L n (a*((fixed n:R)*z^(n-5)))
      (if n ≤ 4 then 0 else (initial.getD (n-5) 0:F)*f (n-5)) := by
  by_cases hl : n≤4
  · rw [if_pos hl,fixed,show n-4=0 by omega,raw,Int.cast_zero,zero_mul,mul_zero]
    exact s.zero n
  rw [if_neg hl]
  have he : 5+(n-5)=n := by omega
  have hc : (fixed n:F)=(initial.getD (n-5) 0:F) := by
    have hh := fixed_mod (F:=F) (n-5) (by omega)
    rwa [he] at hh
  have hf := (e.fixed (n-5) (by omega)).smul (fixed n:R)
  rw [he,map_intCast,hc,mul_left_comm] at hf
  exact hf

lemma low (e : Arc s z a f)
    (hr : ∀ i, i≤25 → r.coeff (32-i)=(fixed i:R)*z^(i-5))
    (n : ℕ) (hn : n<13) :
    s.L n ((translated z a s.β m r).coeff (32-n)) ((d.H f).coeff n) := by
  have hp := d.product e n (by omega)
  rw [if_neg (show ¬19 ≤ n by omega),add_zero] at hp
  have hb : s.L n ((C s.β * (X+C (-z))^19).coeff (32-n)) 0 := by
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      (show ((X+C (-z))^19).natDegree < 32-n by rw [natDegree_pow,natDegree_X_add_C];omega),
      mul_zero]
    exact s.zero n
  have hf := low_fixed e n hn
  rw [← hr n (by omega),← coeff_C_mul] at hf
  have hh := hp.add (hb.add hf)
  rw [translated,coeff_add,coeff_add]
  rw [zero_add] at hh
  rw [H,window_coeff _ _ _ _ _ hn,entry]
  rw [base] at hh
  by_cases hl : n≤4
  · rw [if_pos hl]
    rw [if_pos hl,add_zero] at hh
    exact hh
  rw [if_neg hl]
  rw [if_neg hl,block_zero _ _ _ _ (by omega),zero_add] at hh
  exact hh

lemma front (e : Arc s z a f)
    (hr : ∀ i, i≤25 → r.coeff (32-i)=(fixed i:R)*z^(i-5)) :
    Front s (translated z a s.β m r) (d.H f) (s.π d.D) := by
  refine ⟨?_,window_degree _ _ _ _ _,d.low e hr,d.high e hr⟩
  rw [d.head _ 0 (by decide)]
  rfl

end Data

def Outer (F : Type*) [Field F] : Prop :=
  ∃ x y r q A v : F, (x≠0 ∨ y≠0 ∨ r≠0 ∨ q≠0 ∨ A≠0) ∧
    Equations (window x y r q (fun i => A*v^i)) 0

def Inner (F : Type*) [Field F] : Prop :=
  ∃ x y r q U D : F, (x≠0 ∨ y≠0 ∨ r≠0 ∨ q≠0 ∨ U≠0 ∨ D≠0) ∧
    Equations (window x y r q (fun i => if i=7 then U else 0)) D

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]

theorem alternatives (c : CollisionInput V) (hp : c.m.map (residue V)=X^4) :
    Outer (ResidueField V) ∨ Inner (ResidueField V) := by
  obtain ⟨s,hπ,hβ,⟨d⟩⟩ := choose c hp
  obtain ⟨S,B,L,E,h⟩ := shift c
  rw [← hβ] at h
  have eq (f : ℕ → ResidueField V) (ha : Arc s c.z c.a f) :
      Equations (d.H f) (s.π d.D) :=
    (d.front ha (translate_rest c.fixed)).equations
      V.toSubring.subtype V.toSubring.subtype_injective h
  rcases cases s.t c.z with ⟨v,hv⟩|⟨v,hv,hr⟩
  · obtain ⟨e,hd,hu⟩ := d.outer v hv
    have he := eq _ e
    rw [hd] at he
    refine .inl ⟨_,_,_,_,_,_,?_,he⟩
    have hn := d.nonzero
    rw [hu,hd] at hn
    by_contra! hf
    simp [hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2] at hn
  · obtain ⟨e,ha⟩ := d.inner v hv (hπ.symm ▸ hr)
    refine .inr ⟨_,_,_,_,_,_,?_,eq _ e⟩
    have hn := d.nonzero
    simpa only [ha,ne_eq,not_true_eq_false,false_or] using hn

end MF01.Hermite19.Pure
