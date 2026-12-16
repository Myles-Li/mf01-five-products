import NLA.MF01.JetTriSquareData19
import NLA.MF01.JetCompactExpr19

namespace MF01.JetRadix.Tri.Square
open Expr
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def lowA (n : ℕ) := cross system.b system.b n
def lowB (n : ℕ) := multiple 0 system.d (atN system.s n)

def massLow (n : ℕ) :=
  Compact.valid (2^960) (lowA n).c (lowB n).c &&
  Compact.valid (2^960) (lowA n).x (lowB n).x &&
  Compact.valid (2^960) (lowA n).y (lowB n).y

def codeLow (n : ℕ) :=
  Compact.digits_ok (2^960) 10 (lowA n).c (lowB n).c &&
  Compact.digits_ok (2^960) 10 (lowA n).x (lowB n).x &&
  Compact.digits_ok (2^960) 10 (lowA n).y (lowB n).y

lemma valid_low : ∀ i : Fin 20, massLow i.val=true := by decide +kernel
lemma coded_low : ∀ i : Fin 20, codeLow i.val=true := by decide +kernel

lemma checked_low (i : Fin 20) : fast3 (2^960) 10 (lowA i.val) (lowB i.val)=true := by
  have h := valid_low i
  have g := coded_low i
  simp only [massLow,codeLow,fast3,Bool.and_eq_true] at h g ⊢
  exact ⟨⟨Compact.accepted h.1.1 g.1.1,Compact.accepted h.1.2 g.1.2⟩,
    Compact.accepted h.2 g.2⟩

end MF01.JetRadix.Tri.Square
