import NLA.MF01.TwinsBaseProduct

/-! Use the skew row to remove the cubic coefficient in an
adapted quadratic basis, keeping the constant of the quotient. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


variable {l m h : R} {I : R[X]}

lemma trim {n : ℕ} {F : R[X]} (hd : F.natDegree≤n+1) (ht : F.coeff (n+1)=0) :
    F.natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i=n+1
  · rwa [he]
  exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))

lemma expand_quartic (m : R) (hd : I.natDegree≤4) (hh : I.coeff 4=h)
    (hl : I.coeff 3=2*l*h) :
    ∃ b c d : R, I=C h*quadBase l m^2+C b*quadBase l m+C c*X+C d := by
  let F := I-C h*quadBase l m^2
  have hn : F.natDegree≤4 := by
    unfold F
    exact (natDegree_sub_le _ _).trans (max_le hd (by unfold quadBase;compute_degree))
  have hv : F.natDegree≤2 := by
    apply trim (trim hn (by unfold F;rw [coeff_sub,coeff_C_mul,hh,(quad_square l m).1];ring))
    unfold F;rw [coeff_sub,coeff_C_mul,hl,(quad_square l m).2];ring
  let b := F.coeff 2
  let G := F-C b*quadBase l m
  have hg : G.natDegree≤1 := by
    apply trim (n:=1)
    · unfold G
      exact (natDegree_sub_le _ _).trans (max_le hv (by unfold quadBase;compute_degree))
    unfold G b;rw [coeff_sub,coeff_C_mul,(quad_top l m).1,mul_one,sub_self]
  have he : G=C (G.coeff 1)*X+C (G.coeff 0) := by
    ext i
    by_cases hi : 1 < i
    · rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by compute_degree) hi)]
    interval_cases i <;> simp [coeff_C]
  refine ⟨b,G.coeff 1,G.coeff 0,?_⟩
  rw [add_assoc,← he]
  unfold G F;ring

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}

lemma Chart.Layer.head (a : Chart.Layer z I Z w) :
    I.coeff 4=z.h ∧ 2*I.coeff 3=c.B.coeff 7*z.h := by
  have hh : z.h=I.coeff 4 := by
    rw [Chart.h,a.quotient,coeff_add,(leading_pair c.prog.degB a.cap).1,
      c.prog.topB,one_mul,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (a.degree.trans_lt (by decide : 6<12)),mul_zero,add_zero]
  have he (i : ℕ) (hi : i≠0) : c.L.coeff i=z.t^10*I.coeff i := by
    have hu := congrArg (fun P : V[X] => P.coeff i) a.complete.1
    rwa [coeff_add,coeff_C,if_neg hi,add_zero,coeff_C_mul] at hu
  refine ⟨hh.symm,?_⟩
  rw [hh]
  apply mul_left_cancel₀ (pow_ne_zero 10 z.live)
  rw [mul_left_comm,mul_left_comm (z.t^10) (c.B.coeff 7),
    ← he 3 (by decide),← he 4 (by decide),c.prog.skewL]

lemma Chart.Layer.expand [CharP (ResidueField V) 13] (a : Chart.Layer z I Z w)
    {l m : V} {T : V[X]} (p : Basis z.t c.B l m T) :
    ∃ b e d : V, I=C z.h*quadBase l m^2+C b*quadBase l m+C e*X+C d := by
  apply expand_quartic m a.cap a.head.1
  apply mul_left_cancel₀ (unit_two V (by decide : 2<13)).ne_zero
  rw [a.head.2,p.exact7];ring

end MF01.LastGate.ContactLift.Ends.Twins
