import NLA.MF01.CollisionKey13
import NLA.MF01.CollisionDet13

namespace MF01.Seven.Big
open Digits13.Weighted

inductive Ix | x2 | x3 | x4 | x5 | x6 | x7
open Ix

def profile : Ix → ℕ × ℕ
  | x2 => (2,0)
  | x3 => (3,1)
  | x4 => (4,39)
  | x5 => (5,778)
  | x6 => (6,47323)
  | x7 => (7,63897)

variable {F : Type*} [Field F] (x : Ix → F)

def grade : Grading F where
  mon w m y := ∃ b c d e f v : ℕ, w=2*b+3*c+4*d+5*e+6*f+7*v ∧
    m=c+39*d+778*e+47323*f+63897*v ∧ y=x x2^b*x x3^c*x x4^d*x x5^e*x x6^f*x x7^v
  one := ⟨0,0,0,0,0,0,rfl,rfl,by simp⟩
  times := by
    rintro _ _ _ _ _ _ ⟨a,i,j,k,l,t,rfl,rfl,rfl⟩ ⟨u,b,c,d,e,f,rfl,rfl,rfl⟩
    exact ⟨a+u,i+b,j+c,k+d,l+e,t+f,by ring,by ring,by simp only [pow_add];ring⟩

lemma unique119 {m : ℕ} {u v : F} (hu : (grade x).mon 119 m u)
    (hv : (grade x).mon 119 m v) : u=v := by
  obtain ⟨b,c,d,e,f,t,h1,h2,rfl⟩ := hu
  obtain ⟨B,C,D,E,A,T,h3,h4,rfl⟩ := hv
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    key b c d e f t B C D E A T h1 h3 (h2.symm.trans h4)
  rfl

noncomputable def read119 (i : ℕ) : F := by
  classical
  exact if h : ∃ y, (grade x).mon 119 i y then h.choose else 0

lemma read_mono (i : ℕ) (y : F) (h : (grade x).mon 119 i y) : read119 x i=y := by
  rw [read119,dif_pos (show ∃ z, (grade x).mon 119 i z from ⟨y,h⟩)]
  exact unique119 x (Exists.choose_spec _) h

lemma vars (i : Ix) : (grade x).mon (profile i).1 (profile i).2 (x i) := by
  cases i with
  | x2 => exact ⟨1,0,0,0,0,0,rfl,rfl,by simp⟩
  | x3 => exact ⟨0,1,0,0,0,0,rfl,rfl,by simp⟩
  | x4 => exact ⟨0,0,1,0,0,0,rfl,rfl,by simp⟩
  | x5 => exact ⟨0,0,0,1,0,0,rfl,rfl,by simp⟩
  | x6 => exact ⟨0,0,0,0,1,0,rfl,rfl,by simp⟩
  | x7 => exact ⟨0,0,0,0,0,1,rfl,rfl,by simp⟩

theorem good (k : ℕ) (e : Expr Ix) :
    Good (grade x) (2^k) (Expr.run k profile e) (Expr.ev x e) :=
  Expr.good x (grade x) k profile (vars x) e

theorem zero [CharP F 13] {k n : ℕ} {r : Cell} {u : F}
    (h : Good (grade x) (2^k) r u) (ht : check k n 119 r=true) :
    u=0 := h.vanish ht _ (read_mono x)

end MF01.Seven.Big
