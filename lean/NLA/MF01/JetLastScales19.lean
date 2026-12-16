import NLA.MF01.JetLastZKernel19
import NLA.MF01.JetLastBKernel19

/-! Each of the three checked coordinate columns supplies a layer.
    Evaluate these at the actual integral root before comparing them. -/
open IsLocalRing
namespace MF01.Hermite19.Jets.Cubic.Last
open JetRadix

variable {V : ValuationSubring K}
local notation "π" => residue V

def Raw (g : Case V) : Prop :=
  ∀ d : V, (∀ i j k : ℕ, 19 < i+j+9*k → layer d (g.z^i*g.a^j*g.b^k) 0) →
    layer d (read3 g.z g.a g.b g.v f1) 0 ∧
    layer d (read3 g.z g.a g.b g.v f2) 0 ∧
    layer d (read3 g.z g.a g.b g.v f3) 0

namespace Raw

variable {g : Case V} (h : Raw g)
include h

lemma axis {w z a b : V} (hw : π w=0)
    (hz : g.z=w*z) (ha : g.a=w*a) (hb : g.b=w^9*b) :
    layer (w^19) (read3 (w*z) (w*a) (w^9*b) g.v f1) 0 ∧
    layer (w^19) (read3 (w*z) (w*a) (w^9*b) g.v f2) 0 ∧
    layer (w^19) (read3 (w*z) (w*a) (w^9*b) g.v f3) 0 := by
  rw [← hz,← ha,← hb]
  apply h
  intro i j k hi
  rw [hz,ha,hb]
  exact layer.power hw hi _ (axis_raw w z a b i j k) (dvd_refl _)

lemma smallB {w x y l : V} (hw : π w=0)
    (hz : g.z=w*y) (ha : g.a=w*x) (hb : w^9=g.b*l) :
    layer (g.b^2) (read3 (w*y) (w*x) g.b g.v f1) 0 ∧
    layer (g.b^2) (read3 (w*y) (w*x) g.b g.v f2) 0 ∧
    layer (g.b^2) (read3 (w*y) (w*x) g.b g.v f3) 0 := by
  rw [← hz,← ha]
  apply h
  intro i j k hh
  rw [hz,ha,mul_pow,mul_pow]
  by_cases hk : 3 ≤ k
  · exact layer.power g.rb (n:=2) (k:=k) (by omega) _ (mul_comm _ _) (dvd_refl _)
  have hix : 9*(2-k) ≤ i+j := by omega
  let n := i+j-9*(2-k)
  refine ⟨w^n*l^(2-k)*y^i*x^j,?_,?_⟩
  · calc
      _ = w^(9*(2-k)+n)*g.b^k*y^i*x^j := by
        rw [show 9*(2-k)+n=i+j from Nat.add_sub_of_le hix,pow_add]
        ring
      _ = g.b^(2-k+k)*w^n*l^(2-k)*y^i*x^j := by
        rw [pow_add w,pow_mul,hb,mul_pow,pow_add g.b]
        ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega)];ring
  simp [hw,zero_pow (show n≠0 by dsimp [n];omega)]

end Raw
end MF01.Hermite19.Jets.Cubic.Last
