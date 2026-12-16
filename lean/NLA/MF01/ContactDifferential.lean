import NLA.MF01.ContactSquare

/-! Differentiate the two exact contact congruences before dividing by
the common scalar. The resulting first-order constraints are linear
in the normalized gap and the normalized difference of values. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
variable {R F K : Type*} [CommRing R] [IsDomain R] [Field F] [Field K]
variable {V : ValuationSubring K}
local notation "π" => residue V

noncomputable def wr (S A : R[X]) := 2*derivative S*A-S*derivative A

lemma divide_wr {S A f : R[X]} {d : R} {n : ℕ} (hd : d≠0) (hf : f.Monic)
    (h : f^(n+1)∣S^2-C d*A) : f^n∣wr S A := by
  have hh : C d*wr S A=
      S*derivative (S^2-C d*A)-2*derivative S*(S^2-C d*A) := by
    rw [wr,derivative_sub,derivative_C_mul,sq,derivative_mul]
    ring
  apply cancel_scalar hd (hf.pow n)
  rw [hh]
  exact dvd_sub (dvd_mul_of_dvd_right (diff_dvd h) _)
    (dvd_mul_of_dvd_right ((pow_dvd_pow f (Nat.le_succ n)).trans h) _)

omit [IsDomain R] in
lemma map_wr (φ : R →+* F) (S A : R[X]) :
    (wr S A).map φ=wr (S.map φ) (A.map φ) := by
  simp only [wr,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_ofNat,derivative_map]

structure Jet (S B A : F[X]) (u : F) : Prop where
  nonzero : u≠0 ∨ A≠0
  degree : A.natDegree≤12
  left : X^11∣wr S A
  right : (X-1)^13∣wr S (A+C u)
  equations : ∃ L E : F[X], Tail S B A L E

theorem jet (c : IntegralUnit V 12 14) :
    ∃ (d u : V) (A : V[X]), d≠0 ∧ c.θ=d*u ∧ c.S^2-c.P=C d*A ∧
      Jet c.reduce.S c.reduce.B (A.map π) (π u) := by
  obtain ⟨d,u,A,Z,hd,ht,hg,hz,hn⟩ := scaled (c.S^2-c.P) 0 c.ne
  have hn' : π u≠0 ∨ A.map π≠0 := by
    have hZ : Z=0 := (mul_eq_zero.mp hz.symm).resolve_left (C_ne_zero.mpr hd)
    simpa [hZ] using hn
  have hdeg := c.prog.degG
  rw [hg,natDegree_C_mul hd] at hdeg
  have he : c.S^2-C d*A=c.P := by rw [← hg,sub_sub_cancel]
  have hl := divide_wr (n:=11) (A:=A) (S:=c.S) hd monic_X (by rw [he];exact c.left)
  have hr := divide_wr (n:=13) (A:=A+C u) (S:=c.S) hd
    (show (X-1:V[X]).Monic by simpa using monic_X_sub_C (1:V)) (by
      rw [mul_add,← sub_sub,he,← map_mul,← ht];exact c.right)
  refine ⟨d,u,A,hd,ht,hg,hn',natDegree_map_le.trans hdeg,?_,?_,scaled_tail c hd hg⟩
  · simpa only [IntegralUnit.reduce,Polynomial.map_pow,Polynomial.map_X,map_wr] using Polynomial.map_dvd π hl
  simpa only [IntegralUnit.reduce,Polynomial.map_pow,Polynomial.map_X,map_wr,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_add,Polynomial.map_C] using Polynomial.map_dvd π hr

end MF01.LastGate.ContactLift
