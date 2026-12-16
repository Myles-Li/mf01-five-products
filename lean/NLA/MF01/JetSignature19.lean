import NLA.MF01.JetResidual19

/-! Extract the few leading coefficients directly from the signed
    table, independently of any choice of valuation. -/

namespace MF01.Hermite19.Jets

open JetRadix
abbrev Term := Mon × ℤ
abbrev Tag := ℕ × ℤ
abbrev Rule := Term → Option Tag

def allowed (n j : ℕ) (t : Term) : Prop :=
  n ≤ JetRadix.weight t.1 ∧ j ≤ JetRadix.weight t.1 ∧ JetRadix.weight t.1 ≤ 20 ∧
  (t.1.b=0 → JetRadix.weight t.1≤18 → t.1.z<5 ∨ t.1.a=0 → 19 ∣ t.2) ∧
  (t.1.a=0 → t.1.b=1 ∨ j=16 → 19 ∣ t.2)

instance (n j : ℕ) (t : Term) : Decidable (allowed n j t) := by
  unfold allowed
  infer_instance

def ruleA (n : ℕ) (t : Term) : Option Tag :=
  if t.1.z=0 then
    if JetRadix.weight t.1=n ∧ t.1.b=0 then some (0,t.2/19%19)
    else if JetRadix.weight t.1=n ∧ t.1.b=1 then some (1,t.2%19)
    else if JetRadix.weight t.1=n+3 ∧ t.1.b=0 then some (2,t.2%19)
    else none
  else none

def ruleZ (j : ℕ) (t : Term) : Option Tag :=
  if JetRadix.weight t.1=j ∧ t.1.a=0 then some (t.1.b,t.2/19%19)
  else if JetRadix.weight t.1=j ∧ t.1.a=1 then some (t.1.b+1,17*t.2%19)
  else if j=15 ∧ JetRadix.weight t.1=18 ∧ t.1.a=0 ∧ t.1.b=2 then some (3,t.2%19)
  else if j=15 ∧ JetRadix.weight t.1=19 ∧ t.1.a=0 ∧ t.1.b=0 then some (4,t.2%19)
  else none

def ruleB (n : ℕ) (t : Term) : Option Tag :=
  if JetRadix.weight t.1=n ∧ t.1.b=1 ∧ 0<t.1.a then some (t.1.a-1,t.2%19)
  else if JetRadix.weight t.1=18 ∧ t.1.b=2 then some (8,t.2%19)
  else none

structure Signature (n j : ℕ) (f : Terms) (A Z B : List Tag) : Prop where
  ok : (f.all fun t => decide (allowed n j t))=true
  lowA : f.filterMap (ruleA n)=A
  lowZ : f.filterMap (ruleZ j)=Z
  lowB : f.filterMap (ruleB n)=B

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sig1 : Signature 15 15 c1
    [(1,9),(0,8),(2,0)] [(0,9),(1,9),(1,1),(2,3),(3,16),(4,18)]
    [(0,8),(1,7),(2,9),(3,13),(4,12),(5,9),(8,16)] := by
  constructor <;> decide +kernel

theorem sig2 : Signature 16 16 c2
    [(1,18),(0,12),(2,0)] [(0,1),(1,2),(1,15),(2,17)]
    [(0,1),(1,6),(2,2),(3,2),(4,17),(5,7),(6,18),(8,0)] := by
  constructor <;> decide +kernel

theorem sig3 : Signature 16 15 c3
    [(1,15),(0,10),(2,11)] [(3,18),(4,11)]
    [(0,4),(1,5),(2,8),(3,8),(4,11),(5,9),(6,15),(8,18)] := by
  constructor <;> decide +kernel

lemma Signature.each {n j : ℕ} {f : Terms} {A Z B : List Tag}
    (h : Signature n j f A Z B) : ∀ t ∈ f, allowed n j t := by
  simpa only [List.all_eq_true,decide_eq_true_eq] using h.ok

variable {F : Type*} [Field F]

def amount (pt : ℕ → F) : Option Tag → F
  | none => 0
  | some (i,c) => pt i*(c:F)

def trace (pt : ℕ → F) : List Tag → F
  | [] => 0
  | u::us => amount pt (some u)+trace pt us

lemma trace_cons (pt : ℕ → F) (r : Rule) (u : Term) (xs : Terms) :
    trace pt ((u::xs).filterMap r)=amount pt (r u)+trace pt (xs.filterMap r) := by
  cases he : r u <;> simp [he,trace,amount]

lemma intmod [CharP F 19] (m : ℤ) : ((m%19:ℤ):F)=(m:F) := by
  apply (CharP.intCast_eq_intCast F 19).mpr
  rw [Int.ModEq,Nat.cast_ofNat,Int.emod_emod]

end MF01.Hermite19.Jets
