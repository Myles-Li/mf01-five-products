import NLA.MF01.SigmaActual7

/-! Work modulo d times the maximal ideal. This kills the entire
omitted tail while keeping the coefficient of d visible. -/
open IsLocalRing
namespace MF01.Whole7.SigmaJet

variable {R : Type*} [CommRing R] [IsLocalRing R]
local notation "π" => residue R

def below (d : R) : Ideal R := Ideal.span ({d} : Set R) * maximalIdeal R

lemma below_iff {x d : R} :
    x∈below d ↔ ∃ v, π v=0 ∧ d*v=x := by
  simp only [below,Ideal.mem_span_singleton_mul,residue_eq_zero_iff]

lemma below_mul {d x : R} (h : π x=0) : d*x∈below d :=
  below_iff.mpr ⟨x,h,rfl⟩

lemma below_scale {x d e : R} (he : d∣e) (h : x∈below e) : x∈below d := by
  obtain ⟨v,hv,rfl⟩ := below_iff.mp h
  obtain ⟨r,rfl⟩ := he
  rw [mul_assoc]
  exact below_mul (by rw [map_mul,hv,mul_zero])

lemma below_dvd {x y d : R} (h : x∈below d) (hy : x∣y) : y∈below d := by
  obtain ⟨z,rfl⟩ := hy
  exact (below d).mul_mem_right z h

lemma below_power {x : R} (hx : π x=0) {n m : ℕ} (h : n<m) :
    x^m∈below (x^n) := by
  refine below_iff.mpr ⟨x^(m-n),?_,?_⟩
  · rw [map_pow,hx,zero_pow (by omega : m-n≠0)]
  · rw [← pow_add,Nat.add_sub_of_le h.le]

lemma visible [IsDomain R] {x d : R} (hd : d≠0) (h : d*x∈below d) : π x=0 := by
  obtain ⟨v,hv,he⟩ := below_iff.mp h
  rwa [← mul_left_cancel₀ hd he]

def Adequate (k : Bool) (s w d : R) : Prop :=
  ∀ i j, keep k i j=false → s^i*w^j ∈ below d

lemma Adequate.small {k : Bool} {s w d : R} (h : Adequate k s w d) :
    Small k (Ideal.Quotient.mk (below d) s) (Ideal.Quotient.mk (below d) w) := by
  intro i j hij
  rw [← map_pow,← map_pow,← map_mul,Ideal.Quotient.eq_zero_iff_mem]
  exact h i j hij

lemma adequate_first {s w : R} (hw : π w=0) (hd : w^14∣s) :
    Adequate false s w (w^44) := by
  intro i j h
  have h' : 44<14*i+j := by simp [keep] at h;omega
  apply below_dvd (below_power hw h')
  rw [pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hd _) (dvd_refl _)

lemma adequate_between {s w t : R} (hw : π w=0) (he : s=w^2*t) (hd : t∣w^12) :
    Adequate false s w (w^20*t^2) := by
  intro i j h
  simp [keep] at h
  obtain ⟨v,hv⟩ := hd
  rcases i with _|_|i
  · rw [pow_zero,one_mul]
    apply below_scale (e:=w^44) _ (below_power hw (by omega))
    refine ⟨v^2,?_⟩
    rw [mul_assoc,← mul_pow,← hv,← pow_mul,← pow_add]
  · rw [pow_one,he]
    apply below_dvd (x:=w^2*t*w^31)
    · refine below_iff.mpr ⟨v*w,by simp [hw],?_⟩
      calc
        _ = w^21*t*(t*v) := by ring
        _ = _ := by rw [← hv];ring
    · exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by omega))
  · rw [he,mul_pow,← pow_mul,mul_right_comm,← pow_add]
    have hi : 20<2*(i+2)+j := by omega
    refine below_iff.mpr ⟨w^(2*(i+2)+j-20)*t^i,?_,?_⟩
    · rw [map_mul,map_pow,hw,zero_pow (by omega : 2*(i+2)+j-20≠0),zero_mul]
    · rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.add_sub_of_le hi.le,add_comm 2 i]

lemma adequate_last {s w : R} (hs : π s=0) (hw : π w=0) (hd : s∣w^2) :
    Adequate false s w (s^10) := by
  intro i j h
  simp [keep] at h
  have he : j=2*(j/2)+j%2 := by omega
  have hk : s^(i+j/2)∣s^i*w^(2*(j/2)) := by
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd hd _)
  rw [he,pow_add,← mul_assoc]
  by_cases hi : 10 < i+j/2
  · exact (below _).mul_mem_right _ (below_dvd (below_power hs hi) hk)
  · rw [show i+j/2=10 by omega] at hk
    exact below_scale hk (below_mul (by rw [map_pow,hw,zero_pow (by omega : j%2≠0)]))

lemma adequate_three [PreValuationRing R] {s w d : R} (hs : π s=0) (hw : π w=0)
    (h1 : d∣w^46) (h2 : d∣s*w^4) (h3 : d∣s^9) : Adequate true s w d := by
  intro i j h
  simp [keep] at h
  cases i with
  | zero =>
    rw [pow_zero,one_mul]
    exact below_scale h1 (below_power hw (by omega))
  | succ i =>
    rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing R)).total
        (s^2) w with hd|hd
    · apply below_scale h3
      apply below_dvd (below_power hs (show 9 < i.succ+2*j by omega))
      rw [pow_add,pow_mul]
      exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd hd _)
    · have he : i=2*(i/2)+i%2 := by omega
      have hk : s*w^(j+i/2) ∣ s*w^j*s^(2*(i/2)) := by
        rw [pow_add,← mul_assoc,pow_mul]
        exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd hd _)
      rw [pow_succ',show s*s^i*w^j=s*w^j*s^(2*(i/2))*s^(i%2) by
        rw [mul_assoc (s*w^j),← pow_add,← he];ring]
      by_cases hj : 4 < j+i/2
      · apply below_scale h2
        apply (below _).mul_mem_right
        apply below_dvd _ hk
        obtain ⟨v,hv,he'⟩ := below_iff.mp (below_power hw hj)
        exact below_iff.mpr ⟨v,hv,by rw [mul_assoc,he']⟩
      · rw [show j+i/2=4 by omega] at hk
        exact below_scale (dvd_trans h2 hk) (below_mul (by
          rw [map_pow,hs,zero_pow (by omega : i%2≠0)]))

end MF01.Whole7.SigmaJet
