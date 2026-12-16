import NLA.MF01.SigmaPivots7

/-! Normalize all six equations in either σ-subcase. -/
open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Mon Point)

def uA (k : Bool) : ℕ := if k then 3 else 5
def uB (k : Bool) : ℕ := if k then 0 else 2
def sw (k : Bool) : Mon := ⟨1,uA k,uB k,3,0⟩

def normalized (k : Bool) (n : ℕ) (f : Terms) : Terms :=
  f.map fun t => (⟨cost (sw k) t.1-n,t.1.z,t.1.w,t.1.a,t.1.b⟩,t.2)

def L9 (k : Bool) := normalized k (uA k) S9
def L17 (k : Bool) := normalized k (uA k) S17
def L18 (k : Bool) := normalized k (uB k) S18
def L19 (k : Bool) := normalized k 3 S19
def L21 (k : Bool) := normalized k (uA k) S21
def L25 (k : Bool) := normalized k (uA k) S25

set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

lemma allow9 (k : Bool) : support (sw k) (uA k) S9=true := by
  cases k <;> decide +kernel
lemma allow17 (k : Bool) : support (sw k) (uA k) S17=true := by
  cases k <;> decide +kernel
lemma allow18 (k : Bool) : support (sw k) (uB k) S18=true := by
  cases k <;> decide +kernel
lemma allow19 (k : Bool) : support (sw k) 3 S19=true := by
  cases k <;> decide +kernel
lemma allow21 (k : Bool) : support (sw k) (uA k) S21=true := by
  cases k <;> decide +kernel
lemma allow25 (k : Bool) : support (sw k) (uA k) S25=true := by
  cases k <;> decide +kernel

variable {R : Type*} [CommRing R]

def SEqs (k : Bool) (x : Point R) : Prop :=
  eval x (L9 k)=0 ∧ eval x (L17 k)=0 ∧ eval x (L18 k)=0 ∧
    eval x (L19 k)=0 ∧ eval x (L21 k)=0 ∧ eval x (L25 k)=0

lemma normalized_val (k : Bool) (n : ℕ) (w a b c s : R) (f : Terms) :
    eval ⟨w,a,b,c,s⟩ (normalized k n f) = scaled (sw k) n w ⟨1,a,b,c,s⟩ f := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [show normalized k n (t::ts)=(⟨cost (sw k) t.1-n,t.1.z,t.1.w,t.1.a,t.1.b⟩,t.2)::
      normalized k n ts from rfl,eval,ih,scaled]
    simp only [val,one_pow];ring

variable [IsDomain R] {s w a b c : R}

lemma normalize_rows (k : Bool) (hw : w≠0)
    (he : All (fun f => eval ⟨w,w^(uA k)*a,w^(uB k)*b,w^3*c,s⟩ (Srow f)=0)) :
    SEqs k ⟨w,a,b,c,s⟩ := by
  have step {f : Terms} {n : ℕ} (hs : support (sw k) n (Srow f)=true)
      (h : eval ⟨w,w^(uA k)*a,w^(uB k)*b,w^3*c,s⟩ (Srow f)=0) :
      eval ⟨w,a,b,c,s⟩ (normalized k n (Srow f))=0 := by
    rw [normalized_val]
    apply scaled_zero _ _ _ hs hw
    simpa only [mulW,sw,pow_one,mul_one,pow_zero,one_mul] using h
  obtain ⟨d,e,f,g,h,i⟩ := he
  exact ⟨step (allow9 k) d,step (allow17 k) e,step (allow18 k) f,
    step (allow19 k) g,step (allow21 k) h,step (allow25 k) i⟩

variable {V : ValuationSubring Hermite19.K} [CharP (ResidueField V) 7]
local notation "π" => residue V

theorem normalized_all (h : SCase V) :
    ∃ (k : Bool) (s w a b c : V), s^6=7 ∧ s≠0 ∧ w≠0 ∧ π s=0 ∧ π w=0 ∧
      (k=true → (π b)^6=5) ∧ SEqs k ⟨w,a,b,c,s⟩ := by
  obtain ⟨s,w,a,b,c,h7,hs,hw,hs0,hw0,ha,hb,_,he⟩ := h
  have steps : All (fun f => eval ⟨w,a,b,c,s⟩ (Srow f)=0) := by
    have step {f : Terms} (hsup : support W 7 f=true)
        (h : eval (mulW W s ⟨w,a,b,c,1⟩) f=0) : eval ⟨w,a,b,c,s⟩ (Srow f)=0 := by
      rw [srow_val]
      exact scaled_zero W 7 _ hsup hs h
    obtain ⟨d,e,f,g,h,i⟩ := he
    exact ⟨step initial9.1 d,step initial17.1 e,step initial18.1 f,step initial19.1 g,
      step initial21.1 h,step initial25.1 i⟩
  obtain ⟨⟨A,hA⟩,⟨C,hC⟩⟩ := ac_div hw0 hs0 ha steps.1 steps.2.2.2.1
  rcases hb with hb|hb
  · have row18 := steps.2.2.1
    rw [hA,hC] at row18
    obtain ⟨B,hB⟩ := b_div hw0 hs0 hb row18
    rw [hB,hC] at steps
    obtain ⟨A',hA'⟩ := a_div hw0 hs0 steps.1
    rw [hA'] at steps
    exact ⟨false,s,w,A',B,C,h7,hs,hw,hs0,hw0,by simp,normalize_rows false hw steps⟩
  · rw [hA,hC] at steps
    refine ⟨true,s,w,A,b,C,h7,hs,hw,hs0,hw0,fun _ => hb,normalize_rows true hw ?_⟩
    simpa only [uA,uB,if_true,pow_zero,one_mul] using steps

end MF01.Whole7.PureChart
