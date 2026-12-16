import NLA.MF01.SevenSpecialId2

namespace MF01.Seven.Special
open Digits13 Digits13.Form
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
def bez_0 : Form := stack ([
  [[8]],
  [[10]],
  [[6]],
  [[5]],
  [[6]]].map table)

def bez_1 : Form := stack ([
  [[8]],
  [[5]],
  [[1]],
  [[6]],
  [[1]]].map table)

def bez_2 : Form := stack ([
  [[9,5,10,8],[7,11,7],[7,11],[2]],
  [[6,2,11],[1,3,4],[12,12],[1]],
  [[4,6,7,9],[12,5,7]],
  [[5,9,5,7],[6,5,5],[8,3],[10]],
  [[2,9,11,9],[10,9,7],[5]],
  [[5,0,8],[0,6],[12]],
  [[8],[6]]].map table)

def bez_3 : Form := stack ([
  [[1],[3],[],[11]],
  [[10],[11],[1],[12]],
  [[7],[6],[12]],
  [[4],[5],[],[3]],
  [[3],[12],[5]],
  [[2],[5]]].map table)

def bez : Form :=
  bez_0*aRow+bez_1*bRow+bez_2*l1+bez_3*l2
def dist_0 : Form := stack ([
  [[12,11,9],[9,1],[8]],
  [[7,5],[9]],
  [[5]]].map table)

def dist_1 : Form := stack ([
  [[12],[8],[5]],
  [[1],[11]],
  [[],[7]],
  [[1]],
  [[2]]].map table)

def dist_2 : Form := stack ([
  [[12]],
  [[2]],
  [[3]],
  [[8]]].map table)

def dist : Form :=
  dist_0*l1+dist_1*l2+dist_2*cubic
def val_0 : Form := stack ([
  [[8,3,6,1],[2,10,1],[11,5],[6]],
  [[6,6,2],[6,10],[8]],
  [[5,2],[8]],
  [[2]]].map table)

def val_1 : Form := stack ([
  [[6],[10],[11],[7]],
  [[10],[10],[7]],
  [[4],[1],[2]],
  [[12],[12]],
  [[12],[8]],
  [[10]],
  [[6]]].map table)

def val_2 : Form := stack ([
  [[10]],
  [[4]],
  [[11]],
  [[5]],
  [[11]],
  [[11]]].map table)

def val : Form :=
  val_0*l1+val_1*l2+val_2*cubic
theorem vBez : test ⟨32,16,16⟩ 4096 (bez-cubic)=true := by decide +kernel
theorem vDist : test ⟨32,16,16⟩ 4096 (dist-(separation-2*X₃-9*quad))=true := by decide +kernel
theorem vVal : test ⟨32,16,16⟩ 4096 (val-(value-quad))=true := by decide +kernel
end MF01.Seven.Special
