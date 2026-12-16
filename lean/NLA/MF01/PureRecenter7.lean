import NLA.MF01.PureThird7

/-! Rescale by the endpoint distance and compress Z^4 into one coordinate. -/
open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Point Mon)
def U : Mon := ⟨1,1,2,3,8⟩
def fit (d : ℕ) (f : Terms) := f.all fun t =>
  d≤cost U t.1 && (cost U t.1-d)%4==0

def endpoint (d : ℕ) (f : Terms) : Terms :=
  f.map fun t => (⟨(cost U t.1-d)/4,t.1.z,t.1.w,t.1.a,t.1.b⟩,t.2)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

def E9 := endpoint 9 F9
lemma fits9 : fit 9 F9=true := by decide +kernel
def E17 := endpoint 9 F17
lemma fits17 : fit 9 F17=true := by decide +kernel
def E18 := endpoint 10 F18
lemma fits18 : fit 10 F18=true := by decide +kernel
def E19 := endpoint 7 F19
lemma fits19 : fit 7 F19=true := by decide +kernel
def E21 := endpoint 9 F21
lemma fits21 : fit 9 F21=true := by decide +kernel
def E25 := endpoint 9 F25
lemma fits25 : fit 9 F25=true := by decide +kernel

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
lemma compress {d : ℕ} {f : Terms} (z a b c q : R) (h : fit d f=true) :
    eval (mulW U z ⟨1,a,b,c,q⟩) f =
      z^d * eval ⟨z^4,a,b,c,q⟩ (endpoint d f) := by
  induction f with
  | nil => simp [eval,endpoint]
  | cons t ts ih =>
    simp only [fit,List.all_cons,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨hd,hm⟩,h'⟩ := h
    have hh : d+4*((cost U t.1-d)/4)=cost U t.1 := by omega
    rw [show endpoint d (t::ts)=(⟨(cost U t.1-d)/4,t.1.z,t.1.w,t.1.a,t.1.b⟩,t.2)::
      endpoint d ts from rfl,eval,eval,ih h',mul_add,mulW_val]
    have he : z^(cost U t.1)=z^d*(z^4)^((cost U t.1-d)/4) := by
      rw [← pow_mul,← pow_add,hh]
    rw [he]
    simp only [val,one_pow];ring

lemma shrink {d : ℕ} {f : Terms} {z a b c q : R} (hn : z≠0)
    (h : fit d f=true) (he : eval (mulW U z ⟨1,a,b,c,q⟩) f=0) :
    eval ⟨z^4,a,b,c,q⟩ (endpoint d f)=0 := by
  rw [compress _ _ _ _ _ h] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)

def Eqs (x : Point R) : Prop :=
  eval x E9=0 ∧ eval x E17=0 ∧ eval x E18=0 ∧ eval x E19=0 ∧
    eval x E21=0 ∧ eval x E25=0

variable {V : ValuationSubring Hermite19.K} [CharP (ResidueField V) 7]
local notation "π" => residue V

theorem recenter (h : ZCase V) :
    ∃ t a b c q : V, π t=0 ∧ π a=3 ∧ q*t^2=7 ∧ Eqs ⟨t,a,b,c,q⟩ := by
  obtain ⟨z,a,b,c,h,hn,hz,ha,hb,hc,hh,h7,he⟩ := h
  have first {f : Terms} (ht : support W 7 f=true)
      (hv : eval (mulW W z ⟨1,a,b,c,h⟩) f=0) : eval ⟨z,a,b,c,h⟩ (Zrow f)=0 := by
    rw [zrow_val]
    exact scaled_zero W 7 _ ht hn hv
  obtain ⟨⟨q,hq⟩,⟨B,hB⟩⟩ := first_divisions hz ha hb hc hh
    (first initial9.1 he.1) (first initial17.1 he.2.1)
  have hB' : b=z*B := mul_left_cancel₀ hn (by rw [hB,sq,mul_assoc])
  have h18 := first initial18.1 he.2.2.1
  rw [hB',hq,second_val] at h18
  obtain ⟨C,hC⟩ := third_division hz ha h18
  have h8 : z^8*q=7 := by rw [← h7,hq];ring
  have all : All (fun f => eval (mulW U z ⟨1,a,B,C,q⟩) f=0) := by
    rw [show mulW U z (⟨1,a,B,C,q⟩ : Point V)=mulW W z ⟨1,a,b,c,h⟩ by
      simp only [mulW,U,W,pow_one,← hB,← hC,h8,h7]]
    exact he
  refine ⟨z^4,a,B,C,q,by simp [hz],ha,by rw [← h8];ring,?_⟩
  obtain ⟨u,v,w,x,y,j⟩ := all
  exact ⟨shrink hn fits9 u,shrink hn fits17 v,shrink hn fits18 w,
    shrink hn fits19 x,shrink hn fits21 y,shrink hn fits25 j⟩

end MF01.Whole7.PureChart
