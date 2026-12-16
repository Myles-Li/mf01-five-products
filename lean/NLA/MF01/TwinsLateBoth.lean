import NLA.MF01.TwinsLateRoot

/-! Both local inputs have the same description, with extra zeros
on the right. This includes the cases of zero displacement. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

variable [CharP F 13] {i u v w : F} {k : ℕ}

lemma late_root (hs : Side k P U 0 i) (hk : 7<k) (ht : v*w=0)
    (hr : Read P U (lateInput u v w) 0 i)
    (hi : i=3*(w-u)^5-2*u*v*(v-3*u^2)) : LateRoot P U i u v w := by
  have ho := late_octic hs ht hr
  have hp := late_product hs ho
  exact ⟨ht,hr,hi,ho,hp,late_cubic hs hk hp⟩

lemma late_root_left {a b c d : F} (hs : Side 12 P U 0 i)
    (hr : Read P U (four a b c d) 0 i) (hl : LaterCases a b c d i) :
    ∃ u v w, LateRoot P U i u v w := by
  rcases hl with ⟨_,u,w,he,hi⟩|⟨_,u,v,he,hi⟩
  · refine ⟨u,0,w,late_root hs (by decide) (zero_mul _) ?_ ?_⟩
    · rw [he] at hr;simpa [lateInput,two] using hr
    rw [hi];ring
  refine ⟨u,v,0,late_root hs (by decide) (mul_zero _) ?_ ?_⟩
  · rw [he] at hr;simpa [lateInput] using hr
  rw [hi];linear_combination 3*u^5*(Outer.thirteen (R:=F))

lemma late_root_right (hs : Side 14 P U 0 i) :
    ∃ u w, u*w=0 ∧ LateRoot P U i u 0 w := by
  obtain ⟨a,b,hr⟩ := hs.right
  have hf := hr.factors
  have he : b=0 ∨ b= -3*a^2 := by
    by_cases hi : i=0
    · exact .inl (hf.quiet rfl hi).2
    exact (hf.low_case hi).2.2
  rcases he with rfl|rfl
  · refine ⟨0,a,zero_mul _,late_root hs (by decide) (zero_mul _) ?_ ?_⟩
    · simpa [lateInput,two] using hr
    rw [hf.low];linear_combination -15*a^5*(Outer.thirteen (R:=F))
  refine ⟨7*a,0,mul_zero _,late_root hs (by decide) (zero_mul _) ?_ ?_⟩
  · have hu : two a (-3*a^2)=lateInput (7*a) 0 0 := by
      have hp := congrArg (C : F →+* F[X]) (Outer.thirteen (R:=F))
      simp only [lateInput,two,map_mul,map_neg,map_ofNat,map_pow,map_zero] at hp ⊢
      linear_combination (-C a*X-4*(C a)^2*X^2)*hp
    rwa [← hu]
  rw [hf.low];linear_combination 3873*a^5*(Outer.thirteen (R:=F))

section
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable [CharP (ResidueField V) 13]

theorem LaterInput.both (h : Recovered z H j I Z Q w)
    (hh : H=0) (a : LaterInput z j) :
    ∃ u v l k r, LateRoot (z.P.map π) (z.U.map π) (-j) u v l ∧
      LateRoot (z.Q.map π) (z.W.map π) j k 0 r ∧ k*r=0 ∧
      Z.map π=border (l^13) (r^13) (π w) ∧ l^13+r^13+20*π w=0 := by
  subst H
  obtain ⟨_,_,a,b,c,d,hr,_,hl⟩ := a
  obtain ⟨u,v,l,he⟩ := late_root_left h.left hr hl
  obtain ⟨k,r,hk,hf⟩ := late_root_right h.right
  refine ⟨u,v,l,k,r,he,hf,hk,?_⟩
  rw [← he.cubic,← hf.cubic]
  exact ⟨h.full.image,h.full.row⟩
end

end MF01.LastGate.ContactLift.Ends.Twins
