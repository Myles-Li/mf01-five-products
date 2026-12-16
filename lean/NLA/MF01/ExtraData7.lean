import NLA.MF01.ExtraCheck7

namespace MF01.Extra7

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def input : P := [
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  J.num (0),
  ⟨[-65,-28,-4],[1],0,-1,-2368080⟩,
  ⟨[-449,-195,-29],[8],0,-7,-15823080⟩,
  ⟨[-1248,-551,-88],[28],0,-20,-45405360⟩,
  ⟨[-1619,-748,-140],[56],0,-28,-72522450⟩,
  ⟨[-454,-308,-112],[70],0,-14,-69621552⟩,
  ⟨[1582,518,-14],[56],0,14,-40166280⟩,
  ⟨[2492,910,56],[28],0,28,-12892880⟩,
  ⟨[1762,644,52],[8],0,20,-1776060⟩,
  ⟨[671,232,20],[1],0,7,0⟩,
  ⟨[131,37,3],[],0,1,0⟩,
  ⟨[12,1],[],0,0,0⟩,
  J.num (1)]
def half : P := [
  ⟨[33,0,5,0,1,0,6,3],[4,0,3],0,3,3⟩,
  ⟨[31,4,0,3,5,6,4],[3,1,5,4],2,1,6⟩,
  ⟨[3,0,6,1,2,4,4,4],[0,4,5,1],3,3,1⟩,
  ⟨[21,3,2,1,0,4,6],[1,3,0,1],3,6,2⟩,
  ⟨[15,1,3,6,2,6,0,4],[0,5,1],5,1,5⟩,
  ⟨[40,1,1,5,0,0,0,6],[6,2],2,1,6⟩,
  ⟨[30,6,6,2,0,0,0,1],[3],5,3,3⟩,
  ⟨[7,2,5,0,6,0,1,6],[3,0,4],5,0,0⟩,
  ⟨[12,6,0,4,2,1,3],[4,6,2,3],0,6,4⟩,
  ⟨[17,0,1,6,5,3,3,6],[0,3,2,6],2,4,3⟩,
  ⟨[28,4,5,6,0,3,1],[6,4,0,6],6,1,3⟩,
  ⟨[41,6,4,1,5,1],[0,2,6],0,6,4⟩,
  ⟨[44,6,6,2],[1,5],0,6,4⟩,
  ⟨[26,1,1,5],[4],0,4,0⟩,
  ⟨[23,5,4],[],0,4,0⟩,
  ⟨[6,4],[],0,0,0⟩,
  J.num (1)]
def fourth : P := [
  ⟨[36,5,2,0,2,0,0,1],[3,0,6],1,4,3⟩,
  ⟨[24,3,5,6,1,0,0,5],[1,2,4],2,2,5⟩,
  ⟨[16,4,0,3,5],[1,6,4],1,0,3⟩,
  ⟨[12,2,4,1,1],[6,6,6],0,2,3⟩,
  ⟨[46,0,4,3,2],[5,2],0,1,2⟩,
  ⟨[41,4,4,6],[2],0,3,0⟩,
  ⟨[7],[],0,2,0⟩,
  ⟨[3,2],[],0,0,0⟩,
  J.num (1)]

lemma sqrt_ok : ((sqErr half input).drop 16).all J.zero = true := by decide +kernel
lemma fourth_ok : ((sqErr fourth half).drop 8).all J.zero = true := by decide +kernel

def expected0 : J := ⟨[21],[],0,4,0⟩
lemma row0 : ((atJ (sqErr fourth half) 7).plus expected0.neg).zero = true := by decide +kernel
def expected1 : J := ⟨[7,0,0,0,0,0,0,1],[],6,0,3⟩
lemma row1 : ((atJ (sqErr half input) 15).plus expected1.neg).zero = true := by decide +kernel
def expected2 : J := ⟨[0,0,0,0,0,0,0,5],[],2,0,4⟩
lemma row2 : ((atJ (sqErr half input) 14).plus expected2.neg).zero = true := by decide +kernel
def expected3 : J := ⟨[14],[],3,0,5⟩
lemma row3 : ((atJ (sqErr half input) 13).plus expected3.neg).zero = true := by decide +kernel
def expected4 : J := ⟨[0,0,0,0,0,0,0,1],[],0,0,0⟩
lemma row4 : ((skew half input fourth).plus expected4.neg).zero = true := by decide +kernel

end MF01.Extra7
