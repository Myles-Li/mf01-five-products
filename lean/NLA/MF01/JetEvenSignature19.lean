import NLA.MF01.JetEvenResidual19

namespace MF01.Hermite19.Jets.Even
open JetRadix

def allowed (n : ℕ) (t : Term) : Prop :=
  n ≤ JetRadix.weight t.1 ∧ JetRadix.weight t.1 ≤ 27 ∧
  (t.1.b=0 → JetRadix.weight t.1≤18 → t.1.z<5 ∨ t.1.a=0 → 19 ∣ t.2) ∧
  (t.1.a=0 → t.1.b=1 ∨ t.1.b=2 → 19 ∣ t.2) ∧
  (t.1.b=2 → JetRadix.weight t.1≤20 → 19 ∣ t.2)

instance (n : ℕ) (t : Term) : Decidable (allowed n t) := by
  unfold allowed
  infer_instance

def ruleA (n : ℕ) (t : Term) : Option Tag :=
  if t.1.z=0 then
    if JetRadix.weight t.1=n ∧ t.1.b=0 then some (0,t.2/19%19)
    else if JetRadix.weight t.1=n ∧ t.1.b=1 then some (1,t.2%19)
    else if JetRadix.weight t.1=n+2 ∧ t.1.b=0 then some (2,t.2%19)
    else none
  else none

def ruleZ (n : ℕ) (t : Term) : Option Tag :=
  if JetRadix.weight t.1=n ∧ t.1.a=0 then some (t.1.b,t.2/19%19)
  else if JetRadix.weight t.1=n ∧ t.1.a=1 then some (t.1.b+1,17*t.2%19)
  else if JetRadix.weight t.1=n+2 ∧ t.1.a=0 ∧ t.1.b=0 then some (4,t.2%19)
  else none

def ruleB (n : ℕ) (t : Term) : Option Tag :=
  if JetRadix.weight t.1=n ∧ t.1.b=1 ∧ 0<t.1.a then some (t.1.a-1,t.2%19)
  else if JetRadix.weight t.1=21 ∧ t.1.b=2 ∧ 0<t.1.a then some (t.1.a+9,t.2%19)
  else if t.1.b=3 then some (20,t.2%19)
  else if JetRadix.weight t.1=19 ∧ t.1.a=0 ∧ t.1.b=0 then some (21,t.2%19)
  else none

structure Signature (n : ℕ) (f : Terms) (A Z B : List Tag) : Prop where
  ok : (f.all fun t => decide (allowed n t))=true
  lowA : f.filterMap (ruleA n)=A
  lowZ : f.filterMap (ruleZ n)=Z
  lowB : f.filterMap (ruleB n)=B

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem sig1 : Signature 15 c1
    [(1,17),(0,18),(2,0)] [(0,4),(1,5),(1,9),(2,10),(4,0)]
    [(0,14),(1,7),(2,16),(3,12),(4,8),(5,17),(21,10),(10,18),(11,4),(12,17),(20,11)] := by
  constructor <;> decide +kernel

theorem sig2 : Signature 17 c2
    [(1,15),(0,12),(2,6)] [(0,13),(1,15),(1,8),(2,6),(4,1)]
    [(0,16),(1,6),(2,8),(3,12),(4,10),(5,10),(6,9),(7,15),(21,1),(10,11),(11,13),(12,3),(20,7)] := by
  constructor <;> decide +kernel

theorem sig3 : Signature 17 c3
    [(1,8),(0,14),(2,15)] [(0,12),(1,8),(1,3),(2,7),(4,12)]
    [(0,6),(1,7),(2,3),(3,14),(4,18),(5,18),(6,1),(7,8),(21,12),(10,17),(11,8),(12,15),(20,4)] := by
  constructor <;> decide +kernel

lemma Signature.each {n : ℕ} {f : Terms} {A Z B : List Tag}
    (h : Signature n f A Z B) : ∀ t ∈ f, allowed n t := by
  simpa only [List.all_eq_true,decide_eq_true_eq] using h.ok

open IsLocalRing
variable {V : ValuationSubring K}
local notation "π" => residue V

lemma trace_value {n : ℕ} {d z a b : V} {pt : ℕ → ResidueField V}
    {r : Rule} (f : Terms) (hf : ∀ t ∈ f, allowed n t)
    (h : ∀ t, allowed n t → layer d (rawVal z a b t) (amount pt (r t))) :
    layer d (read z a b f) (trace pt (f.filterMap r)) := by
  induction f with
  | nil => exact layer.zero _
  | cons x xs ih =>
    rw [read,trace_cons]
    exact (h x (hf x (by simp))).add (ih (fun v hv => hf v (by simp [hv])))

end MF01.Hermite19.Jets.Even
