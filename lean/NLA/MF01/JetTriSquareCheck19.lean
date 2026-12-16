import NLA.MF01.JetTriSquareRows19
import NLA.MF01.JetTriSquareDigitsC19
import NLA.MF01.JetTriSquareDigitsY19
import NLA.MF01.JetTriSquareMass19
import NLA.MF01.JetTriSquareSupport19
import NLA.MF01.JetTriSquareLow19
import NLA.MF01.JetTriSquareTail19

/-! Assemble the independent compact digit, support, and norm checks
    into the ordinary (wide-radix) direct table identities. -/
namespace MF01.JetRadix.Tri.Square

lemma mainRows (i : Fin 20) : system.mainRow rad i.val=true := by
  have h := mass i
  simp only [System.mainRow,fast3,valid3Expr,Bool.and_eq_true] at h ⊢
  exact ⟨⟨Compact.accepted h.1.1 (digitsC i),Compact.accepted h.1.2 (top i)⟩,
    Compact.accepted h.2 (digitsY i)⟩

lemma restRows (i : Fin 20) : system.rest rad i.val=true := by
  simp only [System.rest,Bool.and_eq_true]
  exact ⟨⟨checked_low i,odd_row i⟩,final_row i⟩

end MF01.JetRadix.Tri.Square
