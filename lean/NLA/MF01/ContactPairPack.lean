import NLA.MF01.ContactFactors
import NLA.MF01.ContactModPair

/-! Integral factors in the original variable and their small
multipliers in the low correction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Pair
open Local
variable {R : Type*} [CommRing R]

noncomputable def qx (a w : R) := Local.block 6 a (a^2*w)
noncomputable def qy (b v : R) := taylor (-1) (Local.block 7 b (b^2*v))
noncomputable def rx (a w : R) := root7 a (a^2*w)
noncomputable def ry (b v : R) := taylor (-1) (root8 b (b^2*v))
noncomputable def ax (a : R) := (X+C (4*a))
noncomputable def ay (b v : R) :=
  taylor (-1) (X*(X^2+C (4*b)*X+C (4*(b^2*v))))

lemma qx_eq (a w : R) :
    qx a w=X^13*ax a+C (4*(a^2*w))*X^12 := by
  rw [qx,Local.block,ax]
  ring
lemma qy_eq (b v : R) : qy b v=(X-1)^13*ay b v := by
  rw [qy,Local.block,ay,taylor_mul,taylor_pow,taylor_mul,taylor_X,map_neg,map_one]
  ring

lemma deg_ax (a : R) : (ax a).natDegree≤1 := by unfold ax;compute_degree
lemma deg_ay (b v : R) : (ay b v).natDegree≤3 := by
  rw [ay,natDegree_taylor]
  compute_degree

lemma block_monic (a b : R) (n : ℕ) : (Local.block n a b).Monic := by
  apply (monic_X.pow (2*n)).mul
  apply monic_of_natDegree_le_of_coeff_eq_one 2
  · compute_degree
  simp [coeff_add,coeff_X_pow]

lemma monic_qx (a w : R) : (qx a w).Monic := block_monic _ _ _
lemma monic_qy (b v : R) : (qy b v).Monic := by
  rw [qy,Monic,leadingCoeff_taylor]
  exact block_monic _ _ _
lemma monic_rx (a w : R) : (rx a w).Monic := monic7 _ _
lemma monic_ry (b v : R) : (ry b v).Monic := by
  rw [ry,Monic,leadingCoeff_taylor]
  exact monic8 _ _

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V
variable {a w b v d : V}

lemma ax0 (ha : π a=0) : (ax a).map π=X := by simp [ax,ha]

lemma ay0 (hb : π b=0) (v : V) : (ay b v).map π=(X-1)^3 := by
  simp [ay,taylor_mul,taylor_X,taylor_pow,taylor_C,hb]
  ring

lemma qx0 (ha : π a=0) (w : V) : (qx a w).map π=X^14 := by
  rw [qx_eq,Polynomial.map_add,Polynomial.map_mul,ax0 ha]
  simp [ha];ring

lemma qy0 (hb : π b=0) (v : V) : (qy b v).map π=(X-1)^16 := by
  rw [qy_eq,Polynomial.map_mul,Polynomial.map_pow,ay0 hb,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_one,← pow_add]

lemma rx0 (ha : π a=0) (w : V) : (rx a w).map π=X^7 :=
  image7 π ha (by simp [ha])

lemma ry0 (hb : π b=0) (v : V) : (ry b v).map π=(X-1)^8 := by
  rw [ry,map_taylor,image8 π hb (by simp [hb]),taylor_pow,taylor_X,map_neg,map_neg,
    map_one,map_one,← sub_eq_add_neg]

lemma product_ne {Q : V[X]} {m n : ℕ} (hm : Q.Monic)
    (he : Q.map π=X^m*(X-1)^n) (hp : 0<m+n) :
    Q.natDegree=m+n ∧ Q≠1 := by
  have hn : Q.natDegree=m+n := by
    rw [← hm.natDegree_map π,he,(monic_X.pow m).natDegree_mul
      ((show (X-1:(ResidueField V)[X]).Monic by simpa using monic_X_sub_C (1:ResidueField V)).pow n),natDegree_X_pow,deg_right]
  exact ⟨hn,fun h => by rw [h,natDegree_one] at hn;omega⟩

end MF01.LastGate.ContactLift.Pair
