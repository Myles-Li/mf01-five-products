import NLA.MF01.ContactRegular

/-! A nonconstant normalized gap is forced at every square. The two
endpoint divisibilities apply without assumptions on the outside roots. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
variable {F K : Type*} [Field F] [CharP F 13] [Field K] {V : ValuationSubring K}
variable {S D A B : F[X]} {u : F}
local notation "π" => residue V

lemma wr_const {f : F[X]} {n : ℕ} (hm : f.Monic) (hu : u≠0)
    (h : f^n∣wr S (C u)) : f^n∣derivative S := by
  apply cancel_scalar (mul_ne_zero hu two_unit13) (hm.pow n)
  rw [wr,derivative_C,mul_zero,sub_zero,mul_comm] at h
  rw [map_mul,map_ofNat,mul_assoc]
  exact h

lemma too_many {i j : ℕ} (hs : S.natDegree≤16) (ht : S.coeff 16=1)
    (hl : X^i∣derivative S) (hr : (X-1)^j∣derivative S)
    (hn : 16 ≤ i + j) : False := by
  have hz : derivative S≠0 := by
    intro h
    have he := coeff_derivative S 15
    rw [h,coeff_zero,ht,one_mul] at he
    norm_num at he
    exact (by decide : ¬13∣16) ((CharP.cast_eq_zero_iff F 13 16).mp (by exact_mod_cast he.symm))
  have hd := natDegree_le_of_dvd (coprime01.pow.mul_dvd hl hr) hz
  have he := natDegree_derivative_le S
  rw [(monic_X.pow i).natDegree_mul ((show (X-1:F[X]).Monic by
    simpa using monic_X_sub_C (1:F)).pow j),natDegree_X_pow,deg_right] at hd
  omega

lemma Jet.nonconstant (h : Jet S B A u)
    (hs : S.natDegree≤16) (ht : S.coeff 16=1) (he : S=T F*D) (x : F) :
    A≠C x := by
  intro hx
  subst A
  have hl : X^6∣S := by rw [he,T];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hr : (X-1)^7∣S := by rw [he,T];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  by_cases hz : x=0
  · have hn : u≠0 := h.nonzero.resolve_right (by simp [hz])
    have hy := h.right
    rw [hz,map_zero,zero_add] at hy
    exact too_many hs ht (diff_dvd (n:=5) hl)
      (wr_const (by simpa using monic_X_sub_C (1:F)) hn hy) (by decide)
  exact too_many hs ht (wr_const monic_X hz h.left) (diff_dvd (n:=6) hr) (by decide)

structure Active (S B D A : F[X]) (u : F) : Prop extends Jet S B A u where
  variable_gap : ∀ x, A≠C x
  left_full : ¬X∣D → X^6∣A
  right_full : ¬X-1∣D → (X-1)^7∣A+C u

theorem active [CharP (ResidueField V) 13] (c : IntegralUnit V 12 14)
    {D : (ResidueField V)[X]} (hs : c.reduce.S=T (ResidueField V)*D) :
    ∃ A u, Active c.reduce.S c.reduce.B D A u := by
  obtain ⟨d,u,A,hd,ht,hg,h⟩ := jet c
  refine ⟨_,_,h,h.nonconstant c.reduce.prog.degS c.reduce.prog.topS hs,?_,?_⟩
  · intro hn
    have hx : (X^6:V[X])≠1 := by
      intro he
      simpa using congrArg (eval 0) he
    have hh : (X^6)^2∣c.S^2-C d*A := by rw [← hg,sub_sub_cancel,← pow_mul];exact c.left
    have hl : c.S.map π=(X^6:V[X]).map π*((X-1)^7*D) := by
      rw [Polynomial.map_pow,Polynomial.map_X,← mul_assoc];exact hs
    have hc : IsCoprime ((X^6:V[X]).map π) ((X-1)^7*D) := by
      rw [Polynomial.map_pow,Polynomial.map_X]
      exact coprime01.pow.mul_right (irreducible_X.coprime_iff_not_dvd.mpr hn).pow_left
    simpa only [Polynomial.map_pow,Polynomial.map_X] using regular hd (monic_X.pow 6) hx hh hl hc
  intro hn
  have hy : ((X-1)^7:V[X])≠1 := by
    intro he
    simpa using congrArg (eval 1) he
  have hh : ((X-1)^7)^2∣c.S^2-C d*(A+C u) := by
    rw [mul_add,← sub_sub,← hg,sub_sub_cancel,← map_mul,← ht,← pow_mul]
    exact c.right
  have hr : c.S.map π=((X-1)^7:V[X]).map π*(X^6*D) := by
    rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,
      ← mul_assoc,mul_comm _ (X^6)];exact hs
  have hc : IsCoprime (((X-1)^7:V[X]).map π) (X^6*D) := by
    rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one]
    have hi : Irreducible (X-1:(ResidueField V)[X]) := by
      simpa using irreducible_X_sub_C (1:ResidueField V)
    exact coprime01.symm.pow.mul_right (hi.coprime_iff_not_dvd.mpr hn).pow_left
  have hm : (X-1:V[X]).Monic := by simpa using monic_X_sub_C (1:V)
  simpa only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,
    Polynomial.map_add,Polynomial.map_C] using regular hd (hm.pow 7) hy hh hr hc

end MF01.LastGate.ContactLift
