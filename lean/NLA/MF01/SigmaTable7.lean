import NLA.MF01.SigmaCheck7

/-! Two finite lifts and their six checked residuals. -/
namespace MF01.Whole7.SigmaJet
open PureChart

def tab : Bool → Approx
  | false => ⟨[⟨2,4,0,6⟩,⟨2,16,0,6⟩,⟨4,0,0,2⟩,⟨4,12,0,3⟩,⟨6,8,0,6⟩,⟨8,4,0,3⟩,⟨10,0,0,1⟩],
    [⟨1,12,0,6⟩,⟨3,8,0,5⟩,⟨5,4,0,5⟩,⟨7,0,0,1⟩],
    [⟨0,4,0,5⟩,⟨2,12,0,2⟩,⟨4,8,0,2⟩,⟨6,4,0,2⟩,⟨8,0,0,5⟩]⟩
  | true => ⟨[⟨1,4,1,6⟩,⟨3,0,1,4⟩,⟨4,2,0,2⟩,⟨5,0,3,4⟩,⟨7,0,5,1⟩,⟨9,0,1,2⟩],
    [⟨0,0,1,1⟩,⟨2,0,3,1⟩,⟨4,0,5,2⟩,⟨6,0,1,3⟩,⟨8,0,3,5⟩],
    [⟨0,4,0,5⟩,⟨4,0,2,2⟩,⟨5,2,1,6⟩,⟨6,0,4,4⟩,⟨8,0,0,6⟩]⟩

set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

def result9 : Bool → Sum
  | false => []
  | true => []

lemma cert9 (k : Bool) :
    check k (expand k (tab k) (L9 k)) (result9 k)=true := by
  cases k <;> decide +kernel

def result17 : Bool → Sum
  | false => [⟨2,16,0,2⟩,⟨4,12,0,3⟩,⟨6,8,0,5⟩,⟨10,0,0,2⟩]
  | true => [⟨9,0,1,2⟩]

lemma cert17 (k : Bool) :
    check k (expand k (tab k) (L17 k)) (result17 k)=true := by
  cases k <;> decide +kernel

def result18 : Bool → Sum
  | false => []
  | true => []

lemma cert18 (k : Bool) :
    check k (expand k (tab k) (L18 k)) (result18 k)=true := by
  cases k <;> decide +kernel

def result19 : Bool → Sum
  | false => []
  | true => []

lemma cert19 (k : Bool) :
    check k (expand k (tab k) (L19 k)) (result19 k)=true := by
  cases k <;> decide +kernel

def result21 : Bool → Sum
  | false => [⟨0,44,0,5⟩,⟨4,12,0,4⟩,⟨6,8,0,6⟩,⟨8,4,0,3⟩,⟨10,0,0,2⟩]
  | true => [⟨0,46,0,5⟩,⟨1,4,1,3⟩,⟨9,0,1,2⟩]

lemma cert21 (k : Bool) :
    check k (expand k (tab k) (L21 k)) (result21 k)=true := by
  cases k <;> decide +kernel

def result25 : Bool → Sum
  | false => [⟨0,44,0,2⟩,⟨2,16,0,4⟩,⟨4,12,0,2⟩,⟨8,4,0,1⟩,⟨10,0,0,5⟩]
  | true => [⟨0,46,0,2⟩,⟨1,4,1,6⟩,⟨9,0,1,3⟩]

lemma cert25 (k : Bool) :
    check k (expand k (tab k) (L25 k)) (result25 k)=true := by
  cases k <;> decide +kernel

end MF01.Whole7.SigmaJet
