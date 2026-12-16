import NLA.MF01.Charts

/-! Alternative chart for orders 9 and 19. The normalized integral has only
    one nonconstant coefficient not divisible by 19. -/

open Polynomial

namespace MF01.Hermite19

def coeffs : List ℤ :=
  [130712029,42181425,-210907125,520237575,-421814250,-1029226770,3008941650,
    -1602894150,-4766501025,8412850875,-362760255,-12060052875,10517235300,
    5516032500,-14341684500,4780561500,7887926475,-7803563625,-201533475,
    3985034625,-1906600410,-534298050,820620450,-223744950,-70302375,
    62428509,-16223625,1562275]

def rest : List ℤ :=
  [0,2220075,-11100375,27380925,-22200750,-54169830,158365350,-84362850,
    -250868475,442781625,-19092645,-634739625,553538700,290317500,-754825500,
    251608500,415154025,-410713875,-10607025,0,-100347390,-28120950,43190550,
    -11776050,-3700125,3285711,-853875,82225]

def leftQ : List ℤ :=
  [130712029,-1134226836,5291501355,-17250918960,43147746180,-86369107968,
    141292843692,-190905240240,214012771830,-199160258440,153402376842,
    -97170033168,50084916180,-20671328160,6668483580,-1619997456,278743509,
    -30284100,1562275]

def rightQ : List ℤ :=
  [3505699,24426856,75542860,135106720,152547010,111176296,51011884,13459600,1562275]

noncomputable def H := ZPoly.poly coeffs

lemma derivative_H : derivative H = C 42181425 * ((X+1)^8*(X-1)^18) := by
  have he : ZPoly.diff coeffs = ZPoly.scale 42181425
      (ZPoly.mul (ZPoly.pow [1,1] 8) (ZPoly.pow [-1,1] 18)) := by decide +kernel
  have h := congrArg ZPoly.poly he
  have hp : ZPoly.poly [1,1] = X+1 := by simp [ZPoly.poly,add_comm]
  have hn : ZPoly.poly [-1,1] = X-1 := by simp [ZPoly.poly,sub_eq_add_neg,add_comm]
  rw [ZPoly.poly_diff,ZPoly.poly_scale,ZPoly.poly_mul,ZPoly.poly_pow,ZPoly.poly_pow,hp,hn] at h
  rw [H,h]
  norm_num

lemma split_H : H = C 130712029 + C 3985034625 * X^19 + C 19 * ZPoly.poly rest := by
  have he : coeffs = ZPoly.add
      (ZPoly.add [130712029] (ZPoly.scale 3985034625 (ZPoly.pow [0,1] 19)))
      (ZPoly.scale 19 rest) := by decide +kernel
  have h := congrArg ZPoly.poly he
  have hp : ZPoly.poly [0,1] = X := by simp [ZPoly.poly]
  have hc : ZPoly.poly [130712029] = C (130712029:ℝ) := by norm_num [ZPoly.poly]
  rw [ZPoly.poly_add,ZPoly.poly_add,ZPoly.poly_scale,ZPoly.poly_scale,ZPoly.poly_pow,hp,hc] at h
  rw [H,h]
  norm_num

lemma H_degree : H.natDegree = 27 :=
  ZPoly.poly_degree _ (by decide) (by decide)

lemma left_factor : (X+1)^9 ∣ H := by
  have he : coeffs = ZPoly.mul (ZPoly.pow [1,1] 9) leftQ := by decide +kernel
  have h := congrArg ZPoly.poly he
  have hp : ZPoly.poly [1,1] = X+1 := by simp [ZPoly.poly,add_comm]
  rw [ZPoly.poly_mul,ZPoly.poly_pow,hp] at h
  exact ⟨_,h⟩

lemma right_factor : (X-1)^19 ∣ H - C 134217728 := by
  have he : ZPoly.add coeffs [-134217728] =
      ZPoly.mul (ZPoly.pow [-1,1] 19) rightQ := by decide +kernel
  have h := congrArg ZPoly.poly he
  have hp : ZPoly.poly [-1,1] = X-1 := by simp [ZPoly.poly,sub_eq_add_neg,add_comm]
  have hc : ZPoly.poly [-134217728] = -C (134217728:ℝ) := by norm_num [ZPoly.poly]
  rw [ZPoly.poly_add,ZPoly.poly_mul,ZPoly.poly_pow,hp,hc,← sub_eq_add_neg] at h
  exact ⟨_,h⟩

lemma decomposition {P : ℝ[X]} {t : ℝ} (hm : P.Monic) (hd : P.natDegree = 32)
    (ht : t ≠ 0) (ha : (X+1)^9 ∣ P+C t) (hb : (X-1)^19 ∣ P-C t) :
    ∃ (M : ℝ[X]) (g : ℝ), M.Monic ∧ M.natDegree = 4 ∧ g ≠ 0 ∧
      P = (X+1)^9*(X-1)^19*M + C g * H - C t := by
  let g : ℝ := t / 67108864
  have hg : g ≠ 0 := div_ne_zero ht (by norm_num)
  have hgt : C g * C (134217728:ℝ) = C t + C t := by
    rw [← map_mul,← map_add]; congr 1; dsimp [g]; ring
  have hdiv : (X+1)^9 * (X-1)^19 ∣ P+C t-C g*H := by
    apply endpoint_coprime.pow.mul_dvd
    · exact ha.sub (left_factor.mul_left _)
    · have hu := hb.sub (right_factor.mul_left (C g))
      rw [mul_sub,hgt] at hu
      convert hu using 1
      ring
  obtain ⟨M,he⟩ := hdiv
  have hh : (C g * H).natDegree < (P+C t).natDegree :=
    (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_add_C,hd,H_degree]; decide)
  have hm' : ((X+1:ℝ[X])^9 * (X-1)^19).Monic := by
    simpa using ((monic_X_add_C (1:ℝ)).pow 9).mul ((monic_X_sub_C 1).pow 19)
  have hmM : M.Monic := by
    have hl := congrArg leadingCoeff he
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hh),
      leadingCoeff_add_of_degree_lt' (degree_lt_degree (by rw [natDegree_C,hd];decide)),
      hm.leadingCoeff,leadingCoeff_mul,hm'.leadingCoeff,one_mul] at hl
    exact hl.symm
  have hd' := congrArg natDegree he
  rw [natDegree_sub_eq_left_of_natDegree_lt hh,natDegree_add_C,hd,hm'.natDegree_mul hmM,
    endpoint_factor_degree] at hd'
  refine ⟨M,g,hmM,by omega,hg,?_⟩
  rw [← he]
  ring

abbrev Index := Option (Fin 4 ⊕ Bool)

def weight : Index → ℕ
  | none => 1
  | some (.inl i) => i.val+1
  | some (.inr false) => 5
  | some (.inr true) => 13

def coord (M : ℝ[X]) (g : ℝ) : Index → ℝ
  | none => 1
  | some (.inl i) => M.coeff (3-i.val)
  | some (.inr false) => 19*g
  | some (.inr true) => g

lemma candidate_chart (hc : Candidate 9 19) :
    ∃ (M S B L E : ℝ[X]) (g t w : ℝ), M.Monic ∧ M.natDegree = 4 ∧ g ≠ 0 ∧ t ≠ 0 ∧
      Rows ((X+1)^9*(X-1)^19*M+C g*H-C t) S B L E w ∧
      ValuationChart 19 weight (fun i => algebraMap ℝ AlgClosureReal (coord M g i)) := by
  obtain ⟨P,S,B,L,E,w,t,h,ht,ha,hb⟩ := hc
  obtain ⟨M,g,hm,hd,hg,he⟩ := decomposition h.monicP h.degreeP ht ha hb
  refine ⟨M,S,B,L,E,g,t,w,hm,hd,hg,ht,he ▸ h,?_⟩
  apply weighted_real_chart (by decide)
  · rintro (_|i|(_|_)) <;> simp [weight]
  · exact ⟨none,one_ne_zero⟩

end MF01.Hermite19
