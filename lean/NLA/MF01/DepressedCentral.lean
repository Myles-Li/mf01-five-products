import NLA.MF01.DepressedModel

/-! Translate the sextic and move the scalar θ h^13 into the remainder.
    Both choices of constant are recorded. -/
open Polynomial
namespace MF01.LastGate.Depressed
variable {F : Type*} [Field F] {a b : ℕ}

noncomputable def center (r : Core F a b) := 2*r.top.coeff 1
noncomputable def M (r : Core F a b) := taylor (center r) (reflect 6 r.top)
noncomputable def U (r : Core F a b) := reflect 6 (M r)
noncomputable def W (r : Core F a b) := reflect 16 (taylor (center r) r.S)
noncomputable def A (r : Core F a b) := pair (center r) r.d
noncomputable def lam (r : Core F a b) := half (center r) r.d
noncomputable def shift (r : Core F a b) := r.θ*(center r)^13
noncomputable def rawP (r : Core F a b) := taylor (center r) (universal r.d r.θ r.D)
noncomputable def P (r : Core F a b) := rawP r+C (-(shift r))
noncomputable def rawG (r : Core F a b) :=
  reflect 12 (taylor (center r) (r.S^2-universal r.d r.θ r.D))
noncomputable def G (r : Core F a b) := reflect 12 ((taylor (center r) r.S)^2-P r)
noncomputable def L (r : Core F a b) := taylor (center r) r.L-C (r.L.eval (center r))
noncomputable def rawE (r : Core F a b) :=
  taylor (center r) r.E+taylor (center r) r.B*C (r.L.eval (center r))
noncomputable def E (r : Core F a b) := rawE r-C (-(shift r))

variable (r : Core F a b)

lemma raw_rows :
    FullRows (rawP r) (taylor (center r) r.S) (taylor (center r) r.B) (L r) (rawE r) :=
  r.prog.translate (center r)

lemma rows :
    FullRows (P r) (taylor (center r) r.S) (taylor (center r) r.B) (L r) (E r) :=
  (raw_rows r).shift (-(shift r))

lemma gap_change : G r=rawG r+C (shift r)*X^12 := by
  rw [G,P,rawG,map_sub,taylor_pow,rawP,map_neg,sub_add_eq_sub_sub,sub_neg_eq_add,
    reflect_add,reflect_C]

lemma gap_same {i : ℕ} (hi : i<12) : (G r).coeff i=(rawG r).coeff i := by
  rw [gap_change,coeff_add,coeff_C_mul_X_pow,if_neg hi.ne,add_zero]

lemma gap_const : (G r).coeff 0=r.gap.coeff 0 := by
  rw [gap_same r (by decide : 0<12),rawG,Core.gap,coeff_reflect,coeff_reflect,
    revAt_le (by decide : 0≤12),Nat.sub_zero,Six.top_translate _ r.prog.degG]

lemma d_split (hu : r.top.natDegree≤6) : r.D=X^3*reflect 6 r.top := by
  have he := rev_pad 3 hu
  rw [Core.top,show 6+3=9 by decide,reflect_reflect,mul_comm] at he
  exact he

lemma deg_pre (hu : r.top.natDegree≤6) : (reflect 6 r.top).natDegree≤6 :=
  natDegree_reflect_le.trans (max_le le_rfl hu)

lemma deg_M (hu : r.top.natDegree≤6) : (M r).natDegree≤6 := by
  rw [M,natDegree_taylor]
  exact deg_pre r hu

lemma deg_U (hu : r.top.natDegree≤6) : (U r).natDegree≤6 :=
  natDegree_reflect_le.trans (max_le le_rfl (deg_M r hu))

lemma start_U (hu : r.top.natDegree≤6) : (U r).coeff 0=1 := by
  rw [U,M,coeff_reflect,revAt_le (by decide : 0≤6),Nat.sub_zero,
    Six.top_translate _ (deg_pre r hu),coeff_reflect,revAt_le (by decide : 6≤6),
    Nat.sub_self,r.top_const]

variable [CharP F 13]

lemma next_U (hu : r.top.natDegree≤6) : (U r).coeff 1=0 := by
  rw [U,M,coeff_reflect,revAt_le (by decide : 1≤6),show 6-1=5 by decide,
    Six.next_translate _ (n:=5) (deg_pre r hu),coeff_reflect,coeff_reflect,
    revAt_le (by decide : 5≤6),revAt_le (by decide : 5+1≤6),center]
  norm_num [r.top_const]
  linear_combination r.top.coeff 1*(zero13 (F:=F))

lemma next_G : (G r).coeff 1=0 := by
  have h := r.gap_next
  rw [Core.gap,coeff_reflect,coeff_reflect,revAt_le (by decide : 0≤12),
    revAt_le (by decide : 1≤12)] at h
  rw [gap_same r (by decide : 1<12),rawG,coeff_reflect,
    revAt_le (by decide : 1≤12),show 12-1=11 by decide,
    Six.next_translate _ (n:=11) r.prog.degG,center]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,Nat.reduceAdd] at h ⊢
  linear_combination h+2*r.top.coeff 1*(r.S^2-universal r.d r.θ r.D).coeff 12*
    (zero13 (F:=F))

lemma translated (hu : r.top.natDegree≤6) :
    P r=(X+C (center r))^13*(X+C (center r-r.d))^13*M r+C r.θ*X^13 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have he : universal r.d r.θ r.D=X^13*(X-C r.d)^13*reflect 6 r.top+C r.θ*X^13 := by
    rw [universal,d_split r hu]
    ring
  rw [P,rawP,he,map_add,taylor_mul,taylor_mul,taylor_mul,taylor_pow,taylor_pow,
    taylor_X,map_sub,taylor_X,taylor_C,taylor_C,add_sub_assoc,
    ← map_sub,add_pow_char _ _ 13,← map_pow,shift,M,map_neg,map_mul]
  ring

end MF01.LastGate.Depressed
