import NLA.MF01.JetSignature19

open IsLocalRing
namespace MF01.Hermite19.Jets
open JetRadix

variable {V : ValuationSubring K}
local notation "π" => residue V

lemma layer.trace_value {n j : ℕ} {d z a b : V} {pt : ℕ → ResidueField V}
    {r : Rule} (f : Terms) (hf : ∀ t ∈ f, allowed n j t)
    (h : ∀ t, allowed n j t → layer d (rawVal z a b t) (amount pt (r t))) :
    layer d (read z a b f) (trace pt (f.filterMap r)) := by
  induction f with
  | nil => exact layer.zero _
  | cons x xs ih =>
    rw [read,trace_cons]
    exact (h x (hf x (by simp))).add (ih (fun v hv => hf v (by simp [hv])))

lemma zero_pow_map {x : V} (hx : π x=0) {n : ℕ} (hn : n≠0) : π (x^n)=0 := by
  rw [map_pow,hx,zero_pow hn]

lemma layer.power {x v y : V} {n k : ℕ} (hx : π x=0) (h : n<k) (u : V)
    (he : v=x^k*u) (hy : y∣x^n) : layer y v 0 := by
  apply layer.extend (d:=x^n) _ hy
  refine ⟨x^(k-n)*u,?_,?_⟩
  · rw [he,← mul_assoc,← pow_add,Nat.add_sub_of_le h.le]
  rw [map_mul,zero_pow_map hx (by omega),zero_mul]

lemma nonzero_normal {x y z : V} (hx : x≠0) (he : x=y) (hy : y=x*z) :
    π z≠0 := by
  have hz : z=1 := mul_left_cancel₀ hx (hy.symm.trans (he.symm.trans (mul_one x).symm))
  rw [hz,map_one]
  exact one_ne_zero

lemma common (x y z : V) (hz : z≠0) :
    ∃ d X Y Z : V, d≠0 ∧ x=d*X ∧ y=d*Y ∧ z=d*Z ∧
      (π X≠0 ∨ π Y≠0 ∨ π Z≠0) := by
  obtain ⟨d,hd,hh⟩ := Truncated19.choose_common [x,y,z] (by simp)
  obtain ⟨X,hX⟩ := hh x (by simp)
  obtain ⟨Y,hY⟩ := hh y (by simp)
  obtain ⟨Z,hZ⟩ := hh z (by simp)
  have nd : d≠0 := by
    intro hn
    rw [hn,zero_mul] at hZ
    exact hz hZ
  refine ⟨d,X,Y,Z,nd,hX,hY,hZ,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he|he|he
  · exact .inl (nonzero_normal nd he hX)
  · exact .inr (.inl (nonzero_normal nd he hY))
  exact .inr (.inr (nonzero_normal nd he hZ))

lemma axis_raw (w z a b : V) (i j k : ℕ) :
    (w*z)^i*(w*a)^j*(w^9*b)^k=w^(i+j+9*k)*(z^i*a^j*b^k) := by
  rw [mul_pow,mul_pow,mul_pow,← pow_mul,pow_add,pow_add]
  ring

lemma axis_term (w z a b : V) (t : Term) :
    rawVal (w*z) (w*a) (w^9*b) t =
      w^(JetRadix.weight t.1) * (z^t.1.z*a^t.1.a*b^t.1.b*(t.2:V)) := by
  rw [rawVal,val,axis_raw,JetRadix.weight,
    show t.1.z+t.1.a+9*t.1.b=t.1.a+9*t.1.b+t.1.z by omega,mul_assoc]

namespace ResidualChart

variable (g : ResidualChart V)

lemma axis {w z a b : V} (hw : π w=0)
    (hz : g.z=w*z) (ha : g.a=w*a) (hb : g.b=w^9*b) :
    layer (w^20) (read (w*z) (w*a) (w^9*b) c1) 0 ∧
    layer (w^20) (read (w*z) (w*a) (w^9*b) c2) 0 ∧
    layer (w^20) (read (w*z) (w*a) (w^9*b) c3) 0 := by
  rw [← hz,← ha,← hb]
  apply g.raw
  intro i j k hi
  rw [hz,ha,hb]
  exact layer.power hw hi _ (axis_raw w z a b i j k) (dvd_refl _)

variable [CharP (ResidueField V) 19]

lemma unitK : IsUnit (3985034625:V) := by
  apply Cubic19.unit_of_residue
  rw [map_ofNat,show (3985034625:ResidueField V)=9 by
    exact_mod_cast CharP.natCast_eq_natCast' (ResidueField V) 19 (a:=3985034625) (b:=9) (by decide)]
  exact_mod_cast cast19_ne (F:=ResidueField V) 9 (by decide)

omit [CharP (ResidueField V) 19] in
lemma na : g.a≠0 := by
  intro he
  have hh := g.relation
  rw [he,zero_mul,zero_mul] at hh
  exact mul_ne_zero (show (19:V)≠0 by norm_num) g.nb hh.symm

end ResidualChart
end MF01.Hermite19.Jets
