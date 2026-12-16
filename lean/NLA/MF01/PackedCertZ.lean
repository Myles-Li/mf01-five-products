import NLA.MF01.Packed19

namespace MF01.Terms19.Packed.CertZ
open Expr

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def f17 : Terms := [(⟨0,2,0,0,1⟩,18),(⟨0,0,0,1,1⟩,14)]
def q17 : Terms := [(⟨0,4,0,0,1⟩,12),(⟨0,2,0,1,1⟩,2),(⟨0,0,0,2,1⟩,16)]

def f21 : Terms := [(⟨0,4,0,0,1⟩,12),(⟨0,2,0,1,1⟩,14),(⟨0,0,0,2,1⟩,14)]
def q21 : Terms := [(⟨0,0,0,1,1⟩,3)]

def target : Terms := [(⟨0,6,0,0,2⟩,7),(⟨0,4,0,1,2⟩,12),(⟨0,2,0,2,2⟩,16)]
def slack : Terms := [(⟨0,6,0,0,2⟩,11),(⟨0,4,0,1,2⟩,12),(⟨0,2,0,2,2⟩,18),(⟨0,0,0,3,2⟩,14)]

def lhs : Expr 38 := (plus (prod (data 17 f17) (data 21 q17))
    (prod (data 21 f21) (data 17 q21)))
def rhs : Expr 38 := plus (data 38 target) (prod (data 0 [(unit,19)]) (data 38 slack))

theorem checked : matchTest lhs rhs = true := by decide +kernel

end MF01.Terms19.Packed.CertZ
