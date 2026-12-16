import NLA.MF01.JetLastRead19
import NLA.MF01.JetTriSquareProof19

/-! The last collision chart. Pull back the residual rows from the
    ideal at any required scale and discharge all scales. -/
open IsLocalRing Polynomial
namespace MF01.Hermite19.Jets.Cubic
open JetRadix Tri.Square

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

lemma raw (g : Case V) (hm : g.m.coeff 1=2)
    (hs : g.m.map π=(1+X+C g.r*X^2)^2) : Last.Raw g := by
  intro d hd
  let I := smaller d
  let f := Ideal.Quotient.mk I
  have hf : ∀ x ∈ RingHom.ker f, π x=0 := by
    intro x hx
    have he : x∈I := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx)
    obtain ⟨u,hu,hπ⟩ := (show layer d x 0 from he)
    rw [hu,map_mul,hπ,mul_zero]
  have hN : Negligible (f g.z) (f g.a) (f g.b) 19 := by
    intro i j k hi
    rw [← map_pow,← map_pow,← map_pow,← map_mul,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hd i j k hi)
  have hD : IsUnit (system.d:V) := by
    change IsUnit ((1202161015931138494086280277205226015684822905625000000000000000000000000:ℤ):V)
    rw [Int.cast_ofNat]
    exact_mod_cast Axis.unit_nat V
      1202161015931138494086280277205226015684822905625000000000000000000000000 (by decide)
  obtain ⟨u,hu⟩ := hD.exists_left_inv
  obtain ⟨h1,h2,h3⟩ := vanishing g.z g.a g.b g.v u f hf (two_unit V)
    g.rz g.ra g.rb g.root hu g.shape g.fix hN g.degree g.one hm hs g.rows
  have he (xs : Tri Seq) (h : Tri.constant3 xs)
      (hh : (Tri.total (f g.z) (f g.a) (f g.b) (f g.v) 19 xs).coeff 0=0) :
      layer d (Last.read3 g.z g.a g.b g.v (Last.terms xs)) 0 := by
    change Last.read3 g.z g.a g.b g.v (Last.terms xs) ∈ I
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [Last.map_read,Last.read_total _ _ _ _ h]
    exact hh
  exact ⟨he system.r19 constant.1 h1,he system.r21 constant.2.1 h2,
    he system.r25 constant.2.2 h3⟩

theorem Case.impossible (g : Case V) : False :=
  (raw g g.only_square.1 g.only_square.2).exclude

end MF01.Hermite19.Jets.Cubic

namespace MF01.Hermite19

theorem no_candidate (hc : Candidate 9 19) : False := by
  obtain ⟨V,hp,⟨g⟩⟩ := Jets.Cubic.both_cubic hc
  let _ : CharP (ResidueField V) 19 := hp
  exact g.impossible

end MF01.Hermite19
