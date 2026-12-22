import NLA.MF01.LastNine
/-! Synthetic multiplication over the prime field, checked against the
coefficient arrays of final.coeff. Indices are in increasing degree in T-1. -/
namespace MF01.Fibre
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
variable {F : Type*} [Field F] [CharP F 13]

def horner (x : F) : List ℕ → F
  | [] => 0
  | n::ns => (n:F)+x*horner x ns
def step (a k : ℕ) : List ℕ → List ℕ
  | [] => [k]
  | n::ns => ((k+a*n)%13)::step a n ns
def expand : List ℕ → List ℕ
  | [] => [1]
  | t::ts => step (14-t) 0 (expand ts)

lemma modcast (n : ℕ) : ((n%13:ℕ):F)=(n:F) := by
  have h := congrArg (fun a : ℕ => (a:F)) (Nat.mod_add_div n 13)
  rw [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero F 13,zero_mul,add_zero] at h
  exact h

lemma step_eval (x : F) (a k : ℕ) (f : List ℕ) :
    horner x (step a k f)=(k:F)+((a:F)+x)*horner x f := by
  induction f generalizing k with
  | nil => simp [step,horner]
  | cons n ns ih =>
    rw [step,horner,modcast,Nat.cast_add,Nat.cast_mul,ih,horner]
    ring

def allowed : List ℕ := [0,2,7,8,9,10,12]
def Away (T : F) := ∀ t ∈ allowed, T≠(t:F)

lemma avoid {T : F} (h : Away T) (xs : List ℕ)
    (ok : xs.all (fun t => allowed.contains t)=true) :
    horner (T-1) (expand xs) ≠ 0 := by
  induction xs with
  | nil => simp [expand,horner]
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true,List.contains_iff_mem] at ok
    have hh : t≤14 := by
      have ht := ok.1
      simp [allowed] at ht
      omega
    rw [expand,step_eval,Nat.cast_zero,zero_add,Nat.cast_sub hh]
    refine mul_ne_zero ?_ (ih ok.2)
    have hc : (↑(14:ℕ):F)=1 := by
      rw [show 14=13+1 by decide,Nat.cast_add,CharP.cast_eq_zero F 13,Nat.cast_one,zero_add]
    rw [hc,show (1:F)-↑t+(T-1)=T-↑t by ring]
    exact sub_ne_zero.mpr (h t ok.1)

def H0 : List ℕ := [9, 1, 7, 12, 3, 7, 2, 9, 3, 6, 0, 10, 3, 4, 11, 2, 4, 1, 9, 12, 11, 5, 0, 0, 12, 11, 3, 10, 4, 7, 10, 1, 5, 2, 4, 11, 0, 0, 10, 2, 3, 6, 9, 4, 5, 3, 3, 1, 4, 0, 6, 5, 10, 4, 12, 0, 12, 6, 0, 1, 2, 8, 0, 12, 10, 3, 9, 5, 12, 1, 6, 2, 11, 7, 9, 0, 8, 10, 4, 11, 3, 7, 1, 12, 6, 1, 4, 1, 0, 4, 3, 4, 3, 0, 1, 7, 6, 9, 1]
def roots0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]
lemma nz0 {T : F} (h : Away T) : horner (T-1) H0 ≠ 0 := by
  rw [show H0=expand roots0 by decide +kernel]
  exact avoid h roots0 (by decide +kernel)

def H1 : List ℕ := [7, 10, 1, 7, 5, 7, 4, 6, 3, 12, 11, 2, 9, 0, 3, 2, 3, 4, 12, 8, 11, 7, 5, 3, 3, 11, 5, 12, 1, 3, 6, 8, 11, 9, 6, 1, 8, 11, 8, 12, 8, 10, 9, 1, 11, 8, 7, 11, 7, 5, 12, 9, 7, 1, 5, 12, 0, 4, 3, 1, 9, 1, 10, 11, 5, 8, 12, 11, 5, 5, 2, 10, 8, 8, 1, 5, 11, 6, 7, 3, 6, 4, 2, 7, 8, 10, 8, 12, 10, 2, 4, 6, 3, 3, 9, 3, 1]
def roots1 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]
lemma nz1 {T : F} (h : Away T) : horner (T-1) H1 ≠ 0 := by
  rw [show H1=expand roots1 by decide +kernel]
  exact avoid h roots1 (by decide +kernel)

def H2 : List ℕ := [8, 12, 9, 3, 12, 0, 1, 7, 11, 8, 2, 8, 3, 10, 2, 2, 5, 9, 1, 5, 1, 10, 5, 4, 12, 2, 0, 9, 7, 11, 5, 1, 9, 3, 2, 11, 12, 5, 1, 9, 3, 11, 8, 1, 5, 4, 1, 1, 0, 4, 9, 12, 9, 0, 7, 11, 2, 10, 8, 2, 2, 0, 8, 5, 11, 0, 12, 10, 12, 3, 7, 4, 11, 2, 8, 5, 5, 12, 9, 5, 3, 1, 7, 2, 8, 1, 11, 7, 4, 8, 11, 7, 9, 3, 1]
def roots2 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]
lemma nz2 {T : F} (h : Away T) : horner (T-1) H2 ≠ 0 := by
  rw [show H2=expand roots2 by decide +kernel]
  exact avoid h roots2 (by decide +kernel)

def H3 : List ℕ := [3, 9, 6, 10, 1, 1, 8, 11, 3, 5, 12, 11, 5, 12, 12, 11, 9, 3, 8, 3, 10, 3, 1, 10, 11, 7, 8, 3, 9, 10, 7, 12, 9, 2, 2, 8, 6, 3, 1, 7, 8, 7, 4, 7, 6, 3, 1, 4, 4, 6, 6, 8, 5, 11, 1, 8, 1, 12, 6, 2, 8, 8, 12, 12, 3, 0, 5, 8, 0, 3, 12, 7, 2, 6, 8, 10, 9, 11, 10, 3, 10, 11, 4, 1, 3, 11, 0, 5, 9, 0, 4, 7, 1]
def roots3 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]
lemma nz3 {T : F} (h : Away T) : horner (T-1) H3 ≠ 0 := by
  rw [show H3=expand roots3 by decide +kernel]
  exact avoid h roots3 (by decide +kernel)

def H4 : List ℕ := [7, 11, 9, 6, 11, 1, 12, 9, 6, 3, 4, 12, 12, 5, 6, 0, 0, 12, 7, 6, 11, 3, 8, 2, 6, 6, 8, 7, 8, 1, 10, 8, 5, 7, 9, 11, 6, 5, 5, 2, 5, 5, 12, 1, 6, 7, 2, 10, 5, 11, 7, 7, 11, 8, 9, 6, 5, 4, 9, 10, 11, 12, 3, 9, 9, 6, 2, 8, 1]
def roots4 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 8, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12]
lemma nz4 {T : F} (h : Away T) : horner (T-1) H4 ≠ 0 := by
  rw [show H4=expand roots4 by decide +kernel]
  exact avoid h roots4 (by decide +kernel)

def H5 : List ℕ := [9, 9, 9, 5, 1, 9, 4, 1, 1, 8, 6, 7, 7, 1, 2, 12, 7, 11, 9, 2, 7, 12, 11, 8, 7, 9, 6, 0, 3, 5, 5, 2, 6, 8, 1, 10, 2, 3, 8, 3, 11, 8, 6, 11, 8, 5, 11, 11, 10, 1, 12, 12, 7, 5, 11, 4, 5, 4, 0, 0, 3, 12, 3, 6, 2, 1, 1, 5, 8, 11, 4, 4, 1, 7, 6, 12, 6, 11, 10, 11, 3, 11, 2, 11, 3, 4, 8, 9, 2, 10, 9, 8, 12, 1, 5, 6, 5, 2, 7, 9, 12, 5, 1, 7, 7, 1, 0, 1]
def roots5 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]
lemma nz5 {T : F} (h : Away T) : horner (T-1) H5 ≠ 0 := by
  rw [show H5=expand roots5 by decide +kernel]
  exact avoid h roots5 (by decide +kernel)

def Regular (T : F) : Prop :=
  horner (T-1) H0 ≠ 0 ∧ horner (T-1) H1 ≠ 0 ∧ horner (T-1) H2 ≠ 0 ∧
  horner (T-1) H3 ≠ 0 ∧ horner (T-1) H4 ≠ 0 ∧ horner (T-1) H5 ≠ 0

theorem denominators {T : F} (h : Away T) : Regular T :=
  ⟨nz0 h,nz1 h,nz2 h,nz3 h,nz4 h,nz5 h⟩

#print axioms denominators
end MF01.Fibre
