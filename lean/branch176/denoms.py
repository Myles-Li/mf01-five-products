"""Read the five denominators in the shifted coordinate s=T-1."""
from build import base
from pathlib import Path
from flint import nmod_poly
from hashlib import sha256
buf=(base/'agent_cross/q4/final.coeff').read_bytes()
assert sha256(buf).hexdigest()=='f4c30abbfc0bbcce5fc62006997a3c1e1b950f8d3a6d3da1ebe2fe23ec71ba81'
assert len(buf)==12*31160 and max(buf)<13
u=nmod_poly([0,1],13)
D,_,*allx=[nmod_poly(list(buf[i*31160:(i+1)*31160]),13) for i in range(12)]
H=allx[:5]
ts=[0,2,7,8,9,10,12]
E=nmod_poly([1],13)
def factors(h):
    roots=[]
    for t in ts:
        while h(t-1)==0:
            roots.append(t)
            h,rem=divmod(h,u+1-t)
            assert not rem
    return roots,h
es,m=factors(D)
assert len(es)==107 and m.degree()==19052
for i in es:E*=u+1-i
assert m*E==D and m.gcd(E)==1 and all(m.gcd(h)==1 for h in H)
s="""import NLA.MF01.LastNine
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
"""
for i,h in enumerate([*H,E]):
    roots,rem=factors(h)
    assert rem==1
    print(i,'degree',h.degree(),[roots.count(t) for t in ts])
    s+=f"""
def H{i} : List ℕ := {list(map(int,h.coeffs()))}
def roots{i} : List ℕ := {roots}
lemma nz{i} {{T : F}} (h : Away T) : horner (T-1) H{i} ≠ 0 := by
  rw [show H{i}=expand roots{i} by decide +kernel]
  exact avoid h roots{i} (by decide +kernel)
"""
s+="""
def Regular (T : F) : Prop :=
  horner (T-1) H0 ≠ 0 ∧ horner (T-1) H1 ≠ 0 ∧ horner (T-1) H2 ≠ 0 ∧
  horner (T-1) H3 ≠ 0 ∧ horner (T-1) H4 ≠ 0 ∧ horner (T-1) H5 ≠ 0

theorem denominators {T : F} (h : Away T) : Regular T :=
  ⟨nz0 h,nz1 h,nz2 h,nz3 h,nz4 h,nz5 h⟩

#print axioms denominators
end MF01.Fibre
"""
Path('Denominators.lean').write_text(s,encoding='utf8',newline='\n')
