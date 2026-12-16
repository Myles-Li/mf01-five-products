import NLA.MF01.PureArc19

/-! Vanishing of middle binomial coefficients at the two scales, and
    the remaining term of the product with the quartic. -/
open Polynomial
namespace MF01.Hermite19.Pure

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]
variable {s : Scale R F} {z a : R} {m : R[X]} {f : ℕ → F}

lemma Arc.mid (e : Arc s z a f) (c : R) (i : ℕ) (hi : 1 ≤ i) (hi' : i≤18) :
    ∃ u, (c*z)^i * (↑((19:ℕ).choose (19-i)):R) = s.t^i*u ∧ (i<18 → s.π u=0) := by
  have hd : ∀ j : Fin 19, 1 ≤ j.val → 19 ∣ (19:ℕ).choose (19-j.val) := by decide +kernel
  obtain ⟨k,hk⟩ := hd ⟨i,by omega⟩ hi
  change (19:ℕ).choose (19-i)=19*k at hk
  obtain ⟨u,hu,hπ⟩ := e.middle i hi'
  refine ⟨u*c^i*k,?_,fun h => by rw [map_mul,map_mul,hπ h,zero_mul,zero_mul]⟩
  rw [hk,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  calc
    _ = (19*z^i)*c^i*k := by ring
    _ = _ := by rw [hu];ring

lemma Arc.beta (e : Arc s z a f) (n : ℕ) (hn : n≤12) :
    s.L (13+n) (s.β * ((X+C (-z))^19).coeff (19-n)) (if n=0 then 1 else 0) := by
  by_cases h : n=0
  · subst n
    refine ⟨1,?_,map_one _⟩
    rw [coeff_X_add_C_pow]
    simp [Scale.factor]
  obtain ⟨u,hu,hπ⟩ := e.mid (-1) n (by omega) (by omega)
  rw [neg_one_mul] at hu
  refine ⟨u,?_,by rw [if_neg h];exact hπ (by omega)⟩
  rw [coeff_X_add_C_pow,show 19-(19-n)=n by omega,hu,Scale.factor,if_neg (by omega),
    show 13+n-13=n by omega]
  ring

def block (x y r q : F) : ℕ → F
  | 0 => 1
  | 1 => x
  | 2 => y
  | 3 => r
  | 4 => q
  | _ => 0

lemma block_zero (x y r q : F) {i : ℕ} (hi : 4 < i) : block x y r q i=0 := by
  obtain ⟨k,rfl⟩ : ∃ k, i=k+5 := ⟨i-5,by omega⟩
  rfl

namespace Data
variable (d : Data s z a m)

def base := block (s.π d.x) (s.π d.y) (s.π d.r) (s.π d.q)

lemma quart (i : ℕ) : s.L i ((reflect 4 m).coeff i) (d.base i) := by
  rw [coeff_reflect,base]
  by_cases hi : i ≤ 4
  · rw [revAt_le hi]
    have hk : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · rw [show 4-0=4 from rfl,d.top,block]
      exact s.one
    · exact ⟨d.x,by simpa [Scale.factor] using d.first,rfl⟩
    · exact ⟨d.y,d.second,rfl⟩
    · exact ⟨d.r,d.third,rfl⟩
    · exact ⟨d.q,d.last,rfl⟩
  rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by rw [d.degree];omega),
    block_zero _ _ _ _ (by omega)]
  exact s.zero i

lemma binomial (e : Arc s z a f) (i : ℕ) :
    s.L i ((reflect 19 ((X+C (-(2*z)))^19)).coeff i)
      (if i=0 then 1 else if i=19 then -s.π d.D else 0) := by
  rw [coeff_reflect]
  by_cases hi : 19 < i
  · rw [revAt_eq_self_of_lt hi,coeff_eq_zero_of_natDegree_lt
      (by rw [natDegree_pow,natDegree_X_add_C];omega),if_neg (by omega),if_neg (by omega)]
    exact s.zero _
  rw [revAt_le (by omega),coeff_X_add_C_pow,show 19-(19-i)=i by omega]
  by_cases h0 : i=0
  · subst i
    simpa using s.one
  rw [if_neg h0]
  by_cases h19 : i=19
  · subst i
    rw [if_pos rfl]
    refine ⟨-d.D,?_,map_neg _ _⟩
    rw [show 19-19=0 from rfl,Nat.choose_zero_right,Nat.cast_one,mul_one,
      show (-(2*z))^19 = -((2*z)^19) by ring,d.hd,mul_neg]
    rfl
  rw [if_neg h19]
  obtain ⟨u,hu,hπ⟩ := e.mid (-2) i (by omega) (by omega)
  rw [neg_mul] at hu
  by_cases hl : i<13
  · exact ⟨u,by rw [Scale.factor,if_pos hl,hu],hπ (by omega)⟩
  obtain ⟨w,hw⟩ := s.ub.exists_right_inv
  refine ⟨s.t^13*w*u,?_,by simp [s.rt]⟩
  rw [Scale.factor,if_neg hl,hu]
  calc
    _ = s.t^(i-13+13)*(s.β*w)*u := by rw [Nat.sub_add_cancel (by omega),hw,mul_one]
    _ = _ := by rw [pow_add];ring

lemma product (e : Arc s z a f) (n : ℕ) (hn : n≤25) :
    s.L n ((X^9*((X+C (-(2*z)))^19*m)).coeff (32-n))
      (d.base n + if 19 ≤ n then -s.π d.D * d.base (n-19) else 0) := by
  let g := (X+C (-(2*z)))^19
  have hg : g.natDegree ≤ 19 := by dsimp [g];rw [natDegree_pow,natDegree_X_add_C]
  have hx : reflect 9 (X^9:R[X])=1 := by rw [← reflect_one 9,reflect_reflect]
  have hr : (reflect 32 (X^9*(g*m))).coeff n = (X^9*(g*m)).coeff (32-n) := by
    rw [coeff_reflect,revAt_le (by omega)]
  rw [← hr,show 32=9+(19+4:ℕ) from rfl,
    reflect_mul _ _ (natDegree_X_pow 9).le (natDegree_mul_le_of_le hg d.degree.le),
    hx,one_mul,reflect_mul _ _ hg d.degree.le,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (reflect 19 g).coeff i * (reflect 4 m).coeff j) n]
  let v (i : ℕ) := (if i=0 then d.base (n-i) else 0) +
    (if i=19 then -s.π d.D*d.base (n-i) else 0)
  have hv : ∑ i ∈ Finset.range (n+1), v i =
      d.base n + if 19 ≤ n then -s.π d.D * d.base (n-19) else 0 := by
    simp only [v,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range,Nat.lt_succ_iff,
      Nat.zero_le,if_true,Nat.sub_zero]
  rw [← hv]
  apply Scale.L.sum
  intro i hi
  rw [Finset.mem_range] at hi
  have hh := (d.binomial e i).product (d.quart (n-i)) n (by omega) hn
  change s.L n (_ * _) (v i)
  convert hh using 1
  by_cases h0 : i=0
  · subst i
    simp [v,Scale.twist,show ¬(n < 13 ∧ 13 ≤ n) by omega]
  by_cases h19 : i=19
  · subst i
    simp [v,Scale.twist]
  simp [v,Scale.twist,h0,h19]

end Data
end MF01.Hermite19.Pure
