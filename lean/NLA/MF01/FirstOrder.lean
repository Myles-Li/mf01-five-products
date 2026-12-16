import NLA.MF01.Six

/-! First-order obstruction over a domain with arbitrary residue map.
Neither a uniformizer nor a discrete valuation is assumed. -/

open Polynomial
namespace MF01

variable {R F : Type*} [CommRing R] [CommRing F]

/-- Deterministic long division for divisibility. The quotient may be recovered
even when the scalar d is not a unit. -/
lemma high_dvd {n : ℕ} {A B : R[X]} {d : R}
    (ha : A.natDegree ≤ n) (hu : IsUnit (A.coeff n))
    (h : ∀ i, d ∣ (A*B).coeff (n+i) ∨ d ∣ B.coeff i) : C d ∣ B := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  induction hn : B.natDegree-i using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases hi : B.natDegree < i
    · rw [coeff_eq_zero_of_natDegree_lt hi]
      exact dvd_zero _
    rcases h i with hp|hp
    · rw [coeff_mul] at hp
      let J := Finset.antidiagonal (n+i)
      let f (v : ℕ × ℕ) := A.coeff v.1 * B.coeff v.2
      have hm : (n,i) ∈ J := Finset.mem_antidiagonal.mpr rfl
      have hs : d ∣ ∑ v ∈ J.erase (n,i), f v := by
        apply Finset.dvd_sum
        rintro ⟨a,b⟩ hab
        obtain ⟨hne,hm'⟩ := Finset.mem_erase.mp hab
        have he : a + b = n+i := Finset.mem_antidiagonal.mp hm'
        have hh : ¬ (a=n ∧ b=i) := fun he => hne (Prod.ext he.1 he.2)
        change d ∣ A.coeff a * B.coeff b
        by_cases hgt : n < a
        · rw [coeff_eq_zero_of_natDegree_lt (ha.trans_lt hgt),zero_mul]
          exact dvd_zero _
        by_cases hb : B.natDegree < b
        · rw [coeff_eq_zero_of_natDegree_lt hb,mul_zero]
          exact dvd_zero _
        exact dvd_mul_of_dvd_right (ih (B.natDegree-b) (by omega) b rfl) _
      change d ∣ ∑ v ∈ J, f v at hp
      rw [← Finset.sum_erase_add _ _ hm] at hp
      have ht : d ∣ A.coeff n * B.coeff i := (dvd_add_right hs).mp hp
      obtain ⟨u,he⟩ := hu.exists_left_inv
      have hm' := dvd_mul_of_dvd_right ht u
      rwa [← mul_assoc,he,one_mul] at hm'
    · exact hp

structure TailSpace (B L E : R[X]) : Prop where
  degL : L.natDegree ≤ 4
  zeroL : L.coeff 0 = 0
  skewL : 2*L.coeff 3 = B.coeff 7 * L.coeff 4
  degE : E.natDegree ≤ 8
  skewE : E.coeff 7 = B.coeff 7 * E.coeff 8

variable {P S B L E T W : R[X]} {d : R}

lemma TailSpace.map (h : TailSpace B L E) (π : R →+* F) :
    TailSpace (B.map π) (L.map π) (E.map π) := by
  refine ⟨natDegree_map_le.trans h.degL,by rw [coeff_map,h.zeroL,map_zero],?_,
    natDegree_map_le.trans h.degE,?_⟩
  · rw [coeff_map,coeff_map,coeff_map,← map_mul,← h.skewL,map_mul,map_ofNat]
  · rw [coeff_map,coeff_map,coeff_map,h.skewE,map_mul]

lemma Six.square_divisible (h : Six P S B L E) (hu : IsUnit (2:R))
    (ht : T.natDegree ≤ 16) (htop : T.coeff 16 = 1) (hw : T^2-P = C d * W) :
    C d ∣ S-T := by
  apply high_dvd (n:=16) (A:=S+T) (natDegree_add_le_of_degree_le h.degS ht)
  · rw [coeff_add,h.topS,htop,one_add_one_eq_two]
    exact hu
  intro i
  left
  rw [show (S+T)*(S-T) = S^2-P-(T^2-P) by ring,coeff_sub,hw,
    coeff_eq_zero_of_natDegree_lt (show (S^2-P).natDegree < 16+i from h.degG.trans_lt (by omega)),
    coeff_C_mul,zero_sub]
  exact dvd_neg.mpr (dvd_mul_right _ _)

lemma Six.tail_divisible (h : Six P S B L E) (hg : C d ∣ S^2-P) :
    C d ∣ L ∧ C d ∣ E := by
  rw [h.quotient] at hg
  have hl : C d ∣ L := by
    apply high_dvd (n:=8) (A:=B) h.degB (by rw [h.topB];exact isUnit_one)
    intro i
    by_cases hi : i=0
    · exact .inr (by rw [hi,h.zeroL]; exact dvd_zero _)
    left
    have he := (C_dvd_iff_dvd_coeff _ _).mp hg (8+i)
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (show E.natDegree < 8+i from
      h.degE.trans_lt (by omega)),add_zero] at he
    exact he
  exact ⟨hl,(dvd_add_right (dvd_mul_of_dvd_right hl B)).mp hg⟩

/-- The low-degree residual after reduction lies in a fixed linear space
modulo S. This is exactly the space tested by the five linear rows. -/
def FirstOrder (S B W : F[X]) : Prop :=
  ∃ Q L E : F[X], W = S*Q + B*L + E ∧ TailSpace B L E

variable [IsDomain R]

lemma TailSpace.cancel (h : TailSpace B (C d*L) (C d*E)) (hd : d ≠ 0) :
    TailSpace B L E := by
  have hl := h.degL
  have he := h.degE
  have h0 := h.zeroL
  have h3 := h.skewL
  have h7 := h.skewE
  rw [natDegree_C_mul hd] at hl he
  rw [coeff_C_mul] at h0
  rw [coeff_C_mul,coeff_C_mul,mul_left_comm,mul_left_comm (B.coeff 7)] at h3
  rw [coeff_C_mul,coeff_C_mul,mul_left_comm (B.coeff 7)] at h7
  exact ⟨hl,(mul_eq_zero.mp h0).resolve_left hd,mul_left_cancel₀ hd h3,he,
      mul_left_cancel₀ hd h7⟩

theorem Six.first_order (h : Six P S B L E) (hu : IsUnit (2:R))
    (ht : T.natDegree ≤ 16) (htop : T.coeff 16 = 1)
    (hd : d ≠ 0) (hw : T^2-P = C d * W) (π : R →+* F) (hπ : π d = 0) :
    S.map π = T.map π ∧ FirstOrder (T.map π) (B.map π) (W.map π) := by
  obtain ⟨q,hq⟩ := h.square_divisible hu ht htop hw
  have hs : S.map π = T.map π := by
    apply sub_eq_zero.mp
    rw [← Polynomial.map_sub,hq,Polynomial.map_mul,Polynomial.map_C,hπ,map_zero,zero_mul]
  have hg : S^2-P = C d * ((S+T)*q+W) := by
    calc
      _ = (S+T)*(S-T)+(T^2-P) := by ring
      _ = _ := by rw [hq,hw]; ring
  obtain ⟨⟨l,hl⟩,⟨e,he⟩⟩ := h.tail_divisible (d:=d) (by rw [hg];exact dvd_mul_right _ _)
  have tail : TailSpace B (C d*l) (C d*e) := by
    rw [← hl,← he]
    exact ⟨h.degL,h.zeroL,h.skewL,h.degE,h.skewE⟩
  have hw' : W = (S+T)*(-q)+B*l+e := by
    apply mul_left_cancel₀ (show C d ≠ 0 from C_ne_zero.mpr hd)
    rw [h.quotient,hl,he] at hg
    calc
      _ = C d*((S+T)*q+W) - C d*(S+T)*q := by ring
      _ = _ := by rw [← hg]; ring
  refine ⟨hs,(-q).map π+(-q).map π,l.map π,e.map π,?_,(tail.cancel hd).map π⟩
  rw [hw',Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_add,hs]
  ring

end MF01
