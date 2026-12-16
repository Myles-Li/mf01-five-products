import NLA.MF01.LiftShapesRows

/-! Center the actual Frobenius sextic, including the collision z=0.
    Subtract γh^13 from the translated output before taking the gap. -/
open Polynomial
namespace MF01.LastGate.LiftShapes
variable {F : Type*} [Field F] [CharP F 13]
  {z γ : F} {M S B L E : F[X]}

def NoScaled (F : Type*) [Field F] := ∀ b c d l t : F, ¬scaledTests b c d l t
def NoTheta (F : Type*) [Field F] :=
  ∀ (U W A G : F[X]) (θ l : F), Depressed.Data U W A G θ l → θ=0

theorem noTheta (hn : NoScaled F) : NoTheta F := by
  intro U W A G θ l h
  by_contra ht
  exact hn _ _ _ _ _ (h.scaled ht).2.2

noncomputable def shift (M : F[X]) := 2*M.coeff 5
noncomputable def rev (M : F[X]) := reflect 6 (taylor (shift M) M)
noncomputable def output (z γ : F) (M : F[X]) :=
  taylor (shift M) (Balanced.frob z γ M)+C (-(γ*(shift M)^13))
noncomputable def gap (z γ : F) (M S : F[X]) :=
  reflect 12 ((taylor (shift M) S)^2-output z γ M)
noncomputable def factor (z : F) (M : F[X]) := Depressed.pair (shift M+z) (2*z)
noncomputable def lam (z : F) (M : F[X]) := Depressed.half (shift M+z) (2*z)

lemma centered (hm : M.Monic) (hd : M.natDegree=6) : Centered (rev M) := by
  have ht := hm.coeff_natDegree
  rw [hd] at ht
  constructor
  · rw [rev,coeff_reflect,revAt_le (by decide : 0≤6),Nat.sub_zero,
      Six.top_translate _ hd.le,ht]
  · rw [rev,coeff_reflect,revAt_le (by decide : 1≤6),show 6-1=5 by decide,
      Six.next_translate _ (n:=5) hd.le,shift]
    norm_num [ht]
    linear_combination M.coeff 5*(zero13 (F:=F))
  exact natDegree_reflect_le.trans (max_le le_rfl (by rw [natDegree_taylor,hd]))

lemma shifted (z γ : F) (M : F[X]) :
    output z γ M=(X+C (shift M+z))^13*(X+C (shift M+z-2*z))^13*
      taylor (shift M) M+C γ*X^13 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [output,Balanced.frob,← Balanced.block13,block,map_add,taylor_mul,taylor_mul,
    taylor_mul,taylor_pow,taylor_pow,taylor_pow,map_add,map_sub,taylor_X,
    taylor_C,taylor_C,add_pow_char (X : F[X]) (C (shift M)) 13,← map_pow,map_neg,map_mul,
    show shift M+z-2*z=shift M-z by ring,map_add,map_sub,add_assoc X,add_sub_assoc X,
    mul_add,← add_assoc,add_neg_cancel_right]

lemma rev_output (z γ : F) (hd : M.natDegree=6) :
    reflect 32 (output z γ M)=factor z M*rev M+C γ*X^19 := by
  have hw (c : F) : ((X+C c)^13).natDegree≤13 := by
    rw [natDegree_pow,natDegree_X_add_C,mul_one]
  have hm : (taylor (shift M) M).natDegree≤6 := by rw [natDegree_taylor,hd]
  have h1 := hw (shift M+z)
  have h2 := hw (shift M+z-2*z)
  rw [shifted,reflect_add,reflect_C_mul_X_pow,revAt_le (by decide : 13≤32),
    reflect_mul _ _ (natDegree_mul_le_of_le h1 h2) hm,
    reflect_mul _ _ h1 h2,Depressed.rev_linear_power,Depressed.rev_linear_power]
  rfl

theorem data (hm : M.Monic) (hd : M.natDegree=6)
    (r : FullRows (Balanced.frob z γ M) S B L E) :
    Depressed.Data (rev M) (reflect 16 (taylor (shift M) S))
      (factor z M) (gap z γ M S) γ (lam z M) := by
  have h := (r.translate (shift M)).shift (-(γ*(shift M)^13))
  exact entry h (centered hm hd) (rev_output z γ hd)

theorem gamma_zero (hn : NoTheta F) (r : Balanced.FrobRows z γ M) : γ=0 := by
  obtain ⟨S,B,L,E,h⟩ := r.rows
  exact hn _ _ _ _ _ _ (data r.monic r.degree h)

end MF01.LastGate.LiftShapes
