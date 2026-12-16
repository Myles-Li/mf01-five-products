import NLA.MF01.PureRows19

/-! Translation to the left endpoint, with the integral part evaluated by
    the binomial theorem. -/

open Polynomial IsLocalRing
namespace MF01.Hermite19.Pure

def raw (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => raw k i + (↑((i+k).choose k) * rest.getD (i+k) 0) * (-1)^i

def fixed (j : ℕ) := raw (32-j) (j-4)

def initial : List ℤ := [12,3,7,13,4,17,13,14]

set_option maxHeartbeats 800000 in
lemma fixed_mod {F : Type*} [Field F] [CharP F 19] (i : ℕ) (hi : i≤7) :
    (fixed (5+i) : F) = (initial.getD i 0 : F) := by
  apply (CharP.intCast_eq_intCast F 19).mpr
  have hc : ∀ j : Fin 8, fixed (5+j.val) % (19:ℤ) = initial.getD j.val 0 % (19:ℤ) := by
    decide +kernel
  exact hc ⟨i,by omega⟩

variable {R : Type*} [CommRing R]

lemma raw_cast (k j : ℕ) :
    (raw k j : R) = ∑ i ∈ Finset.range j,
      (↑((i+k).choose k) * (rest.getD (i+k) 0:R)) * (-1)^i := by
  induction j with
  | zero => simp [raw]
  | succ i ih =>
    rw [raw,Int.cast_add,ih,Finset.sum_range_succ]
    push_cast
    rfl

lemma translate_rest {r : R[X]} {z : R}
    (hr : ∀ i, r.coeff i = (rest.getD i 0 : R)*z^(27-i)) :
    ∀ j, j≤25 → (taylor (-z) r).coeff (32-j) = (fixed j:R)*z^(j-5) := by
  have hd : r.natDegree ≤ 27 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hr,List.getD,List.getElem?_eq_none (show rest.length ≤ i by
      rw [show rest.length = 28 by decide]; omega)]
    simp
  intro j hj
  by_cases hl : j≤4
  · rw [coeff_eq_zero_of_natDegree_lt (show (taylor (-z) r).natDegree < 32-j by
      rw [natDegree_taylor];omega),fixed,show j-4=0 by omega,raw,Int.cast_zero,zero_mul]
  let k := 32-j
  let q := hasseDeriv k r
  have hq : q.natDegree+1 ≤ j-4 := by
    have h := natDegree_hasseDeriv_le r k
    change q.natDegree ≤ r.natDegree-k at h
    dsimp [k] at *
    omega
  rw [taylor_coeff,eval_eq_sum_range,fixed,raw_cast,Finset.sum_mul]
  change (∑ i ∈ Finset.range (q.natDegree+1), q.coeff i * (-z)^i) = _
  have hh : (∑ i ∈ Finset.range (q.natDegree+1), q.coeff i * (-z)^i) =
      ∑ i ∈ Finset.range (j-4), q.coeff i * (-z)^i := by
    apply Finset.sum_subset (Finset.range_mono hq)
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  rw [hh]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  dsimp only [q,k]
  rw [hasseDeriv_coeff,hr,show j-5=27-(i+(32-j))+i by omega,pow_add,
    show -z=(-1)*z by ring,mul_pow]
  ring

variable {V : ValuationSubring K} (d : CollisionInput V)

noncomputable def translated (z a β : R) (m r : R[X]) :=
  X^9*((X+C (-(2*z)))^19*m) + (C β * (X+C (-z))^19 + C a*r)

lemma shift : ∃ S B L E : V[X],
    Six (translated d.z d.a (d.b*3985034625) (taylor (-d.z) d.m) (taylor (-d.z) d.r))
      S B L E := by
  let v := V.toSubring.subtype
  let z := -d.z
  refine ⟨taylor z d.S,taylor z d.B,taylor z d.L - C (d.L.eval z),
    taylor z d.E + taylor z d.B * C (d.L.eval z),?_⟩
  apply Six.of_injective v V.toSubring.subtype_injective
  have hg := (d.rows.map v).translate (v z)
  simp only [translated,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_sub,map_X,map_C,map_taylor,← eval₂_at_apply v z,← eval_map v (v z)]
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_sub,map_X,map_C,map_add (taylor _),map_sub (taylor _),taylor_mul,
    taylor_C,taylor_X,taylor_pow] at hg
  convert hg using 1
  · rfl
  simp only [z,map_neg,map_mul,map_ofNat]
  rw [show (X+ -C (v d.z)+C (v d.z)) = X by ring]
  ring

lemma quartic {m : V[X]} {z : V} (hz : residue V z=0) (he : m.map (residue V)=X^4)
    (hm : m.Monic) (hd : m.natDegree=4) :
    (taylor (-z) m).Monic ∧ (taylor (-z) m).natDegree = 4 ∧
    (∀ i, 1 ≤ i → i ≤ 4 → residue V ((taylor (-z) m).coeff (4-i))=0) := by
  have hh : (taylor (-z) m).Monic := by
    rw [Monic,leadingCoeff_taylor]
    exact hm
  refine ⟨hh,by rwa [natDegree_taylor],?_⟩
  intro i hi hi'
  rw [← coeff_map,map_taylor,map_neg,hz,neg_zero,taylor_zero,he,coeff_X_pow,if_neg (by omega)]
end MF01.Hermite19.Pure
