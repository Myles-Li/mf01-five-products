import NLA.MF01.DepressedExtraFinite

/-! The two projected quadratic relations and their resultant depend
    only on the centered input U and the scalar lam. -/
open Polynomial
namespace MF01.LastGate.Depressed
variable {F : Type*} [Field F] [CharP F 13]
  {T Y A G : F[X]} {θ lam : F}

theorem Data.extra_pair (h : Data T Y A G θ lam) :
    ∃ u v : F, (u≠0 ∨ v≠0) ∧ (Extra.finiteRows T lam).1.atPair u v=0 ∧
      (Extra.finiteRows T lam).2.atPair u v=0 := by
  obtain ⟨P,S,B,L,E,r,hp,hs,-⟩ := h.rows
  simp only [Extra.finite_eq,Extra.read_S h hs,Extra.read_B h r hs,Extra.read_L h r hp hs]
  exact Extra.project_pair h r hp hs

theorem Data.resultant (h : Data T Y A G θ lam) : Extra.R T lam=0 := by
  obtain ⟨u,v,hn,h1,h2⟩ := h.extra_pair
  exact resultant_zero hn h1 h2

theorem Data.extra (h : Data T Y A G θ lam) :
    (T^7).coeff 20=lam*(T^7).coeff 7-G.coeff 0/2 ∧ Extra.R T lam=0 :=
  ⟨h.c20,h.resultant⟩

end MF01.LastGate.Depressed
