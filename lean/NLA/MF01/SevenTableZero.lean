import NLA.MF01.SevenForm13

namespace MF01.Seven.Special
open Digits13 Digits13.Form
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Zero
open Code
def lamb : Form := 7*((0:Form)^13+(1:Form))
def p1_0 : Form := 0+1*1
def p2_0 : Form := 0+1*p1_0
def p3_0 : Form := 0+1*p2_0
def p4_0 : Form := 0+1*p3_0
def p5_0 : Form := 0+1*p4_0
def p6_0 : Form := 0+1*p5_0
def p7_0 : Form := 0+1*p6_0
def r0 : Form := p7_0-0
def p1_1 : Form := 0+1*0+0*1
def p2_1 : Form := 0+1*p1_1+0*p1_0
def p3_1 : Form := 0+1*p2_1+0*p2_0
def p4_1 : Form := 0+1*p3_1+0*p3_0
def p5_1 : Form := 0+1*p4_1+0*p4_0
def p6_1 : Form := 0+1*p5_1+0*p5_0
def p7_1 : Form := 0+1*p6_1+0*p6_0
def r1 : Form := p7_1-0
def p1_2 : Form := 0+1*0+0*0+0*1
def p2_2 : Form := 0+1*p1_2+0*p1_1+0*p1_0
def p3_2 : Form := 0+1*p2_2+0*p2_1+0*p2_0
def p4_2 : Form := 0+1*p3_2+0*p3_1+0*p3_0
def p5_2 : Form := 0+1*p4_2+0*p4_1+0*p4_0
def p6_2 : Form := 0+1*p5_2+0*p5_1+0*p5_0
def p7_2 : Form := 0+1*p6_2+0*p6_1+0*p6_0
def r2 : Form := p7_2-0
def p1_3 : Form := 0+1*0+0*0+0*0+0*1
def p2_3 : Form := 0+1*p1_3+0*p1_2+0*p1_1+0*p1_0
def p3_3 : Form := 0+1*p2_3+0*p2_2+0*p2_1+0*p2_0
def p4_3 : Form := 0+1*p3_3+0*p3_2+0*p3_1+0*p3_0
def p5_3 : Form := 0+1*p4_3+0*p4_2+0*p4_1+0*p4_0
def p6_3 : Form := 0+1*p5_3+0*p5_2+0*p5_1+0*p5_0
def p7_3 : Form := 0+1*p6_3+0*p6_2+0*p6_1+0*p6_0
def r3 : Form := p7_3-0
def p1_4 : Form := 0+1*0+0*0+0*0+0*0+0*1
def p2_4 : Form := 0+1*p1_4+0*p1_3+0*p1_2+0*p1_1+0*p1_0
def p3_4 : Form := 0+1*p2_4+0*p2_3+0*p2_2+0*p2_1+0*p2_0
def p4_4 : Form := 0+1*p3_4+0*p3_3+0*p3_2+0*p3_1+0*p3_0
def p5_4 : Form := 0+1*p4_4+0*p4_3+0*p4_2+0*p4_1+0*p4_0
def p6_4 : Form := 0+1*p5_4+0*p5_3+0*p5_2+0*p5_1+0*p5_0
def p7_4 : Form := 0+1*p6_4+0*p6_3+0*p6_2+0*p6_1+0*p6_0
def r4 : Form := p7_4-0
def p1_5 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*1
def p2_5 : Form := 0+1*p1_5+0*p1_4+0*p1_3+0*p1_2+0*p1_1+X₁*p1_0
def p3_5 : Form := 0+1*p2_5+0*p2_4+0*p2_3+0*p2_2+0*p2_1+X₁*p2_0
def p4_5 : Form := 0+1*p3_5+0*p3_4+0*p3_3+0*p3_2+0*p3_1+X₁*p3_0
def p5_5 : Form := 0+1*p4_5+0*p4_4+0*p4_3+0*p4_2+0*p4_1+X₁*p4_0
def p6_5 : Form := 0+1*p5_5+0*p5_4+0*p5_3+0*p5_2+0*p5_1+X₁*p5_0
def p7_5 : Form := 0+1*p6_5+0*p6_4+0*p6_3+0*p6_2+0*p6_1+X₁*p6_0
def r5 : Form := p7_5-0
def p1_6 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*1
def p2_6 : Form := 0+1*p1_6+0*p1_5+0*p1_4+0*p1_3+0*p1_2+X₁*p1_1+X₂*p1_0
def p3_6 : Form := 0+1*p2_6+0*p2_5+0*p2_4+0*p2_3+0*p2_2+X₁*p2_1+X₂*p2_0
def p4_6 : Form := 0+1*p3_6+0*p3_5+0*p3_4+0*p3_3+0*p3_2+X₁*p3_1+X₂*p3_0
def p5_6 : Form := 0+1*p4_6+0*p4_5+0*p4_4+0*p4_3+0*p4_2+X₁*p4_1+X₂*p4_0
def p6_6 : Form := 0+1*p5_6+0*p5_5+0*p5_4+0*p5_3+0*p5_2+X₁*p5_1+X₂*p5_0
def p7_6 : Form := 0+1*p6_6+0*p6_5+0*p6_4+0*p6_3+0*p6_2+X₁*p6_1+X₂*p6_0
def r6 : Form := p7_6-0
def p1_7 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*1
def p2_7 : Form := 0+1*p1_7+0*p1_6+0*p1_5+0*p1_4+0*p1_3+X₁*p1_2+X₂*p1_1+X₃*p1_0
def p3_7 : Form := 0+1*p2_7+0*p2_6+0*p2_5+0*p2_4+0*p2_3+X₁*p2_2+X₂*p2_1+X₃*p2_0
def p4_7 : Form := 0+1*p3_7+0*p3_6+0*p3_5+0*p3_4+0*p3_3+X₁*p3_2+X₂*p3_1+X₃*p3_0
def p5_7 : Form := 0+1*p4_7+0*p4_6+0*p4_5+0*p4_4+0*p4_3+X₁*p4_2+X₂*p4_1+X₃*p4_0
def p6_7 : Form := 0+1*p5_7+0*p5_6+0*p5_5+0*p5_4+0*p5_3+X₁*p5_2+X₂*p5_1+X₃*p5_0
def p7_7 : Form := 0+1*p6_7+0*p6_6+0*p6_5+0*p6_4+0*p6_3+X₁*p6_2+X₂*p6_1+X₃*p6_0
def r7 : Form := p7_7-0
def p1_8 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*0
def p2_8 : Form := 0+1*p1_8+0*p1_7+0*p1_6+0*p1_5+0*p1_4+X₁*p1_3+X₂*p1_2+X₃*p1_1
def p3_8 : Form := 0+1*p2_8+0*p2_7+0*p2_6+0*p2_5+0*p2_4+X₁*p2_3+X₂*p2_2+X₃*p2_1
def p4_8 : Form := 0+1*p3_8+0*p3_7+0*p3_6+0*p3_5+0*p3_4+X₁*p3_3+X₂*p3_2+X₃*p3_1
def p5_8 : Form := 0+1*p4_8+0*p4_7+0*p4_6+0*p4_5+0*p4_4+X₁*p4_3+X₂*p4_2+X₃*p4_1
def p6_8 : Form := 0+1*p5_8+0*p5_7+0*p5_6+0*p5_5+0*p5_4+X₁*p5_3+X₂*p5_2+X₃*p5_1
def p7_8 : Form := 0+1*p6_8+0*p6_7+0*p6_6+0*p6_5+0*p6_4+X₁*p6_3+X₂*p6_2+X₃*p6_1
def r8 : Form := p7_8-0
def p1_9 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*0
def p2_9 : Form := 0+1*p1_9+0*p1_8+0*p1_7+0*p1_6+0*p1_5+X₁*p1_4+X₂*p1_3+X₃*p1_2
def p3_9 : Form := 0+1*p2_9+0*p2_8+0*p2_7+0*p2_6+0*p2_5+X₁*p2_4+X₂*p2_3+X₃*p2_2
def p4_9 : Form := 0+1*p3_9+0*p3_8+0*p3_7+0*p3_6+0*p3_5+X₁*p3_4+X₂*p3_3+X₃*p3_2
def p5_9 : Form := 0+1*p4_9+0*p4_8+0*p4_7+0*p4_6+0*p4_5+X₁*p4_4+X₂*p4_3+X₃*p4_2
def p6_9 : Form := 0+1*p5_9+0*p5_8+0*p5_7+0*p5_6+0*p5_5+X₁*p5_4+X₂*p5_3+X₃*p5_2
def p7_9 : Form := 0+1*p6_9+0*p6_8+0*p6_7+0*p6_6+0*p6_5+X₁*p6_4+X₂*p6_3+X₃*p6_2
def r9 : Form := p7_9-0
def p1_10 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*0
def p2_10 : Form := 0+1*p1_10+0*p1_9+0*p1_8+0*p1_7+0*p1_6+X₁*p1_5+X₂*p1_4+X₃*p1_3
def p3_10 : Form := 0+1*p2_10+0*p2_9+0*p2_8+0*p2_7+0*p2_6+X₁*p2_5+X₂*p2_4+X₃*p2_3
def p4_10 : Form := 0+1*p3_10+0*p3_9+0*p3_8+0*p3_7+0*p3_6+X₁*p3_5+X₂*p3_4+X₃*p3_3
def p5_10 : Form := 0+1*p4_10+0*p4_9+0*p4_8+0*p4_7+0*p4_6+X₁*p4_5+X₂*p4_4+X₃*p4_3
def p6_10 : Form := 0+1*p5_10+0*p5_9+0*p5_8+0*p5_7+0*p5_6+X₁*p5_5+X₂*p5_4+X₃*p5_3
def p7_10 : Form := 0+1*p6_10+0*p6_9+0*p6_8+0*p6_7+0*p6_6+X₁*p6_5+X₂*p6_4+X₃*p6_3
def r10 : Form := p7_10-0
def p1_11 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*0
def p2_11 : Form := 0+1*p1_11+0*p1_10+0*p1_9+0*p1_8+0*p1_7+X₁*p1_6+X₂*p1_5+X₃*p1_4
def p3_11 : Form := 0+1*p2_11+0*p2_10+0*p2_9+0*p2_8+0*p2_7+X₁*p2_6+X₂*p2_5+X₃*p2_4
def p4_11 : Form := 0+1*p3_11+0*p3_10+0*p3_9+0*p3_8+0*p3_7+X₁*p3_6+X₂*p3_5+X₃*p3_4
def p5_11 : Form := 0+1*p4_11+0*p4_10+0*p4_9+0*p4_8+0*p4_7+X₁*p4_6+X₂*p4_5+X₃*p4_4
def p6_11 : Form := 0+1*p5_11+0*p5_10+0*p5_9+0*p5_8+0*p5_7+X₁*p5_6+X₂*p5_5+X₃*p5_4
def p7_11 : Form := 0+1*p6_11+0*p6_10+0*p6_9+0*p6_8+0*p6_7+X₁*p6_6+X₂*p6_5+X₃*p6_4
def r11 : Form := p7_11-0
def p1_12 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*0
def p2_12 : Form := 0+1*p1_12+0*p1_11+0*p1_10+0*p1_9+0*p1_8+X₁*p1_7+X₂*p1_6+X₃*p1_5
def p3_12 : Form := 0+1*p2_12+0*p2_11+0*p2_10+0*p2_9+0*p2_8+X₁*p2_7+X₂*p2_6+X₃*p2_5
def p4_12 : Form := 0+1*p3_12+0*p3_11+0*p3_10+0*p3_9+0*p3_8+X₁*p3_7+X₂*p3_6+X₃*p3_5
def p5_12 : Form := 0+1*p4_12+0*p4_11+0*p4_10+0*p4_9+0*p4_8+X₁*p4_7+X₂*p4_6+X₃*p4_5
def p6_12 : Form := 0+1*p5_12+0*p5_11+0*p5_10+0*p5_9+0*p5_8+X₁*p5_7+X₂*p5_6+X₃*p5_5
def p7_12 : Form := 0+1*p6_12+0*p6_11+0*p6_10+0*p6_9+0*p6_8+X₁*p6_7+X₂*p6_6+X₃*p6_5
def r12 : Form := p7_12-0
def p1_13 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*0
def p2_13 : Form := 0+1*p1_13+0*p1_12+0*p1_11+0*p1_10+0*p1_9+X₁*p1_8+X₂*p1_7+X₃*p1_6
def p3_13 : Form := 0+1*p2_13+0*p2_12+0*p2_11+0*p2_10+0*p2_9+X₁*p2_8+X₂*p2_7+X₃*p2_6
def p4_13 : Form := 0+1*p3_13+0*p3_12+0*p3_11+0*p3_10+0*p3_9+X₁*p3_8+X₂*p3_7+X₃*p3_6
def p5_13 : Form := 0+1*p4_13+0*p4_12+0*p4_11+0*p4_10+0*p4_9+X₁*p4_8+X₂*p4_7+X₃*p4_6
def p6_13 : Form := 0+1*p5_13+0*p5_12+0*p5_11+0*p5_10+0*p5_9+X₁*p5_8+X₂*p5_7+X₃*p5_6
def p7_13 : Form := 0+1*p6_13+0*p6_12+0*p6_11+0*p6_10+0*p6_9+X₁*p6_8+X₂*p6_7+X₃*p6_6
def r13 : Form := p7_13-lamb*p7_0
def p1_14 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*0
def p2_14 : Form := 0+1*p1_14+0*p1_13+0*p1_12+0*p1_11+0*p1_10+X₁*p1_9+X₂*p1_8+X₃*p1_7
def p3_14 : Form := 0+1*p2_14+0*p2_13+0*p2_12+0*p2_11+0*p2_10+X₁*p2_9+X₂*p2_8+X₃*p2_7
def p4_14 : Form := 0+1*p3_14+0*p3_13+0*p3_12+0*p3_11+0*p3_10+X₁*p3_9+X₂*p3_8+X₃*p3_7
def p5_14 : Form := 0+1*p4_14+0*p4_13+0*p4_12+0*p4_11+0*p4_10+X₁*p4_9+X₂*p4_8+X₃*p4_7
def p6_14 : Form := 0+1*p5_14+0*p5_13+0*p5_12+0*p5_11+0*p5_10+X₁*p5_9+X₂*p5_8+X₃*p5_7
def p7_14 : Form := 0+1*p6_14+0*p6_13+0*p6_12+0*p6_11+0*p6_10+X₁*p6_9+X₂*p6_8+X₃*p6_7
def r14 : Form := p7_14-lamb*p7_1
def p1_15 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*0
def p2_15 : Form := 0+1*p1_15+0*p1_14+0*p1_13+0*p1_12+0*p1_11+X₁*p1_10+X₂*p1_9+X₃*p1_8
def p3_15 : Form := 0+1*p2_15+0*p2_14+0*p2_13+0*p2_12+0*p2_11+X₁*p2_10+X₂*p2_9+X₃*p2_8
def p4_15 : Form := 0+1*p3_15+0*p3_14+0*p3_13+0*p3_12+0*p3_11+X₁*p3_10+X₂*p3_9+X₃*p3_8
def p5_15 : Form := 0+1*p4_15+0*p4_14+0*p4_13+0*p4_12+0*p4_11+X₁*p4_10+X₂*p4_9+X₃*p4_8
def p6_15 : Form := 0+1*p5_15+0*p5_14+0*p5_13+0*p5_12+0*p5_11+X₁*p5_10+X₂*p5_9+X₃*p5_8
def p7_15 : Form := 0+1*p6_15+0*p6_14+0*p6_13+0*p6_12+0*p6_11+X₁*p6_10+X₂*p6_9+X₃*p6_8
def r15 : Form := p7_15-lamb*p7_2
def p1_16 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*0
def p2_16 : Form := 0+1*p1_16+0*p1_15+0*p1_14+0*p1_13+0*p1_12+X₁*p1_11+X₂*p1_10+X₃*p1_9
def p3_16 : Form := 0+1*p2_16+0*p2_15+0*p2_14+0*p2_13+0*p2_12+X₁*p2_11+X₂*p2_10+X₃*p2_9
def p4_16 : Form := 0+1*p3_16+0*p3_15+0*p3_14+0*p3_13+0*p3_12+X₁*p3_11+X₂*p3_10+X₃*p3_9
def p5_16 : Form := 0+1*p4_16+0*p4_15+0*p4_14+0*p4_13+0*p4_12+X₁*p4_11+X₂*p4_10+X₃*p4_9
def p6_16 : Form := 0+1*p5_16+0*p5_15+0*p5_14+0*p5_13+0*p5_12+X₁*p5_11+X₂*p5_10+X₃*p5_9
def p7_16 : Form := 0+1*p6_16+0*p6_15+0*p6_14+0*p6_13+0*p6_12+X₁*p6_11+X₂*p6_10+X₃*p6_9
def r16 : Form := p7_16-lamb*p7_3
def p1_17 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*0
def p2_17 : Form := 0+1*p1_17+0*p1_16+0*p1_15+0*p1_14+0*p1_13+X₁*p1_12+X₂*p1_11+X₃*p1_10
def p3_17 : Form := 0+1*p2_17+0*p2_16+0*p2_15+0*p2_14+0*p2_13+X₁*p2_12+X₂*p2_11+X₃*p2_10
def p4_17 : Form := 0+1*p3_17+0*p3_16+0*p3_15+0*p3_14+0*p3_13+X₁*p3_12+X₂*p3_11+X₃*p3_10
def p5_17 : Form := 0+1*p4_17+0*p4_16+0*p4_15+0*p4_14+0*p4_13+X₁*p4_12+X₂*p4_11+X₃*p4_10
def p6_17 : Form := 0+1*p5_17+0*p5_16+0*p5_15+0*p5_14+0*p5_13+X₁*p5_12+X₂*p5_11+X₃*p5_10
def p7_17 : Form := 0+1*p6_17+0*p6_16+0*p6_15+0*p6_14+0*p6_13+X₁*p6_12+X₂*p6_11+X₃*p6_10
def r17 : Form := p7_17-lamb*p7_4
def p1_18 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*0
def p2_18 : Form := 0+1*p1_18+0*p1_17+0*p1_16+0*p1_15+0*p1_14+X₁*p1_13+X₂*p1_12+X₃*p1_11
def p3_18 : Form := 0+1*p2_18+0*p2_17+0*p2_16+0*p2_15+0*p2_14+X₁*p2_13+X₂*p2_12+X₃*p2_11
def p4_18 : Form := 0+1*p3_18+0*p3_17+0*p3_16+0*p3_15+0*p3_14+X₁*p3_13+X₂*p3_12+X₃*p3_11
def p5_18 : Form := 0+1*p4_18+0*p4_17+0*p4_16+0*p4_15+0*p4_14+X₁*p4_13+X₂*p4_12+X₃*p4_11
def p6_18 : Form := 0+1*p5_18+0*p5_17+0*p5_16+0*p5_15+0*p5_14+X₁*p5_13+X₂*p5_12+X₃*p5_11
def p7_18 : Form := 0+1*p6_18+0*p6_17+0*p6_16+0*p6_15+0*p6_14+X₁*p6_13+X₂*p6_12+X₃*p6_11
def r18 : Form := p7_18-lamb*p7_5
def p1_19 : Form := 0+1*0+0*0+0*0+0*0+0*0+X₁*0+X₂*0+X₃*0
def p2_19 : Form := 0+1*p1_19+0*p1_18+0*p1_17+0*p1_16+0*p1_15+X₁*p1_14+X₂*p1_13+X₃*p1_12
def p3_19 : Form := 0+1*p2_19+0*p2_18+0*p2_17+0*p2_16+0*p2_15+X₁*p2_14+X₂*p2_13+X₃*p2_12
def p4_19 : Form := 0+1*p3_19+0*p3_18+0*p3_17+0*p3_16+0*p3_15+X₁*p3_14+X₂*p3_13+X₃*p3_12
def p5_19 : Form := 0+1*p4_19+0*p4_18+0*p4_17+0*p4_16+0*p4_15+X₁*p4_14+X₂*p4_13+X₃*p4_12
def p6_19 : Form := 0+1*p5_19+0*p5_18+0*p5_17+0*p5_16+0*p5_15+X₁*p5_14+X₂*p5_13+X₃*p5_12
def p7_19 : Form := 0+1*p6_19+0*p6_18+0*p6_17+0*p6_16+0*p6_15+X₁*p6_14+X₂*p6_13+X₃*p6_12
def r19 : Form := p7_19-lamb*p7_6
def g0 : Form := (0+r0*0+r1*0+r2*0+r3*0+r4*r16+r5*r15+r6*r14+r7*r13+r8*r12+r9*r11+r10*r10+r11*r9+r12*r8+r13*r7+r14*r6+r15*r5+r16*r4+0*r3+0*r2+0*r1+0*r0)+(1:Form)*X₃
def h0 : Form := 0+g0*p3_0
def g1 : Form := (0+r0*0+r1*0+r2*0+r3*0+r4*0+r5*r16+r6*r15+r7*r14+r8*r13+r9*r12+r10*r11+r11*r10+r12*r9+r13*r8+r14*r7+r15*r6+r16*r5+0*r4+0*r3+0*r2+0*r1+0*r0)+0
def h1 : Form := 0+g0*p3_1+g1*p3_0
def g2 : Form := (0+r0*0+r1*0+r2*0+r3*0+r4*0+r5*0+r6*r16+r7*r15+r8*r14+r9*r13+r10*r12+r11*r11+r12*r10+r13*r9+r14*r8+r15*r7+r16*r6+0*r5+0*r4+0*r3+0*r2+0*r1+0*r0)+0
def h2 : Form := 0+g0*p3_2+g1*p3_1+g2*p3_0
def g3 : Form := (0+r0*0+r1*0+r2*0+r3*0+r4*0+r5*0+r6*0+r7*r16+r8*r15+r9*r14+r10*r13+r11*r12+r12*r11+r13*r10+r14*r9+r15*r8+r16*r7+0*r6+0*r5+0*r4+0*r3+0*r2+0*r1+0*r0)+0
def h3 : Form := 0+g0*p3_3+g1*p3_2+g2*p3_1+g3*p3_0
def g4 : Form := (0+r0*0+r1*0+r2*0+r3*0+r4*0+r5*0+r6*0+r7*0+r8*r16+r9*r15+r10*r14+r11*r13+r12*r12+r13*r11+r14*r10+r15*r9+r16*r8+0*r7+0*r6+0*r5+0*r4+0*r3+0*r2+0*r1+0*r0)+0
def h4 : Form := 0+g0*p3_4+g1*p3_3+g2*p3_2+g3*p3_1+g4*p3_0
def g5 : Form := (0+r0*0+r1*0+r2*0+r3*0+r4*0+r5*0+r6*0+r7*0+r8*0+r9*r16+r10*r15+r11*r14+r12*r13+r13*r12+r14*r11+r15*r10+r16*r9+0*r8+0*r7+0*r6+0*r5+0*r4+0*r3+0*r2+0*r1+0*r0)+0
def h5 : Form := 0+g0*p3_5+g1*p3_4+g2*p3_3+g3*p3_2+g4*p3_1+g5*p3_0
def quot : Form := 2*h1+3*0*h0

theorem lamb_eq : lamb=lam zeroList (1:Form) := rfl
theorem p1_0_eq : p1_0=atPow zeroList 1 0 := rfl
theorem p2_0_eq : p2_0=atPow zeroList 2 0 := by
  rw [p2_0,p1_0_eq]
  rfl
theorem p3_0_eq : p3_0=atPow zeroList 3 0 := by
  rw [p3_0,p2_0_eq]
  rfl
theorem p4_0_eq : p4_0=atPow zeroList 4 0 := by
  rw [p4_0,p3_0_eq]
  rfl
theorem p5_0_eq : p5_0=atPow zeroList 5 0 := by
  rw [p5_0,p4_0_eq]
  rfl
theorem p6_0_eq : p6_0=atPow zeroList 6 0 := by
  rw [p6_0,p5_0_eq]
  rfl
theorem p7_0_eq : p7_0=atPow zeroList 7 0 := by
  rw [p7_0,p6_0_eq]
  rfl
theorem r0_eq : r0=Y zeroList (1:Form) 0 := by
  rw [r0,p7_0_eq]
  rfl
theorem p1_1_eq : p1_1=atPow zeroList 1 1 := rfl
theorem p2_1_eq : p2_1=atPow zeroList 2 1 := by
  rw [p2_1,p1_1_eq,p1_0_eq]
  rfl
theorem p3_1_eq : p3_1=atPow zeroList 3 1 := by
  rw [p3_1,p2_1_eq,p2_0_eq]
  rfl
theorem p4_1_eq : p4_1=atPow zeroList 4 1 := by
  rw [p4_1,p3_1_eq,p3_0_eq]
  rfl
theorem p5_1_eq : p5_1=atPow zeroList 5 1 := by
  rw [p5_1,p4_1_eq,p4_0_eq]
  rfl
theorem p6_1_eq : p6_1=atPow zeroList 6 1 := by
  rw [p6_1,p5_1_eq,p5_0_eq]
  rfl
theorem p7_1_eq : p7_1=atPow zeroList 7 1 := by
  rw [p7_1,p6_1_eq,p6_0_eq]
  rfl
theorem r1_eq : r1=Y zeroList (1:Form) 1 := by
  rw [r1,p7_1_eq]
  rfl
theorem p1_2_eq : p1_2=atPow zeroList 1 2 := rfl
theorem p2_2_eq : p2_2=atPow zeroList 2 2 := by
  rw [p2_2,p1_2_eq,p1_1_eq,p1_0_eq]
  rfl
theorem p3_2_eq : p3_2=atPow zeroList 3 2 := by
  rw [p3_2,p2_2_eq,p2_1_eq,p2_0_eq]
  rfl
theorem p4_2_eq : p4_2=atPow zeroList 4 2 := by
  rw [p4_2,p3_2_eq,p3_1_eq,p3_0_eq]
  rfl
theorem p5_2_eq : p5_2=atPow zeroList 5 2 := by
  rw [p5_2,p4_2_eq,p4_1_eq,p4_0_eq]
  rfl
theorem p6_2_eq : p6_2=atPow zeroList 6 2 := by
  rw [p6_2,p5_2_eq,p5_1_eq,p5_0_eq]
  rfl
theorem p7_2_eq : p7_2=atPow zeroList 7 2 := by
  rw [p7_2,p6_2_eq,p6_1_eq,p6_0_eq]
  rfl
theorem r2_eq : r2=Y zeroList (1:Form) 2 := by
  rw [r2,p7_2_eq]
  rfl
theorem p1_3_eq : p1_3=atPow zeroList 1 3 := rfl
theorem p2_3_eq : p2_3=atPow zeroList 2 3 := by
  rw [p2_3,p1_3_eq,p1_2_eq,p1_1_eq,p1_0_eq]
  rfl
theorem p3_3_eq : p3_3=atPow zeroList 3 3 := by
  rw [p3_3,p2_3_eq,p2_2_eq,p2_1_eq,p2_0_eq]
  rfl
theorem p4_3_eq : p4_3=atPow zeroList 4 3 := by
  rw [p4_3,p3_3_eq,p3_2_eq,p3_1_eq,p3_0_eq]
  rfl
theorem p5_3_eq : p5_3=atPow zeroList 5 3 := by
  rw [p5_3,p4_3_eq,p4_2_eq,p4_1_eq,p4_0_eq]
  rfl
theorem p6_3_eq : p6_3=atPow zeroList 6 3 := by
  rw [p6_3,p5_3_eq,p5_2_eq,p5_1_eq,p5_0_eq]
  rfl
theorem p7_3_eq : p7_3=atPow zeroList 7 3 := by
  rw [p7_3,p6_3_eq,p6_2_eq,p6_1_eq,p6_0_eq]
  rfl
theorem r3_eq : r3=Y zeroList (1:Form) 3 := by
  rw [r3,p7_3_eq]
  rfl
theorem p1_4_eq : p1_4=atPow zeroList 1 4 := rfl
theorem p2_4_eq : p2_4=atPow zeroList 2 4 := by
  rw [p2_4,p1_4_eq,p1_3_eq,p1_2_eq,p1_1_eq,p1_0_eq]
  rfl
theorem p3_4_eq : p3_4=atPow zeroList 3 4 := by
  rw [p3_4,p2_4_eq,p2_3_eq,p2_2_eq,p2_1_eq,p2_0_eq]
  rfl
theorem p4_4_eq : p4_4=atPow zeroList 4 4 := by
  rw [p4_4,p3_4_eq,p3_3_eq,p3_2_eq,p3_1_eq,p3_0_eq]
  rfl
theorem p5_4_eq : p5_4=atPow zeroList 5 4 := by
  rw [p5_4,p4_4_eq,p4_3_eq,p4_2_eq,p4_1_eq,p4_0_eq]
  rfl
theorem p6_4_eq : p6_4=atPow zeroList 6 4 := by
  rw [p6_4,p5_4_eq,p5_3_eq,p5_2_eq,p5_1_eq,p5_0_eq]
  rfl
theorem p7_4_eq : p7_4=atPow zeroList 7 4 := by
  rw [p7_4,p6_4_eq,p6_3_eq,p6_2_eq,p6_1_eq,p6_0_eq]
  rfl
theorem r4_eq : r4=Y zeroList (1:Form) 4 := by
  rw [r4,p7_4_eq]
  rfl
theorem p1_5_eq : p1_5=atPow zeroList 1 5 := rfl
theorem p2_5_eq : p2_5=atPow zeroList 2 5 := by
  rw [p2_5,p1_5_eq,p1_4_eq,p1_3_eq,p1_2_eq,p1_1_eq,p1_0_eq]
  rfl
theorem p3_5_eq : p3_5=atPow zeroList 3 5 := by
  rw [p3_5,p2_5_eq,p2_4_eq,p2_3_eq,p2_2_eq,p2_1_eq,p2_0_eq]
  rfl
theorem p4_5_eq : p4_5=atPow zeroList 4 5 := by
  rw [p4_5,p3_5_eq,p3_4_eq,p3_3_eq,p3_2_eq,p3_1_eq,p3_0_eq]
  rfl
theorem p5_5_eq : p5_5=atPow zeroList 5 5 := by
  rw [p5_5,p4_5_eq,p4_4_eq,p4_3_eq,p4_2_eq,p4_1_eq,p4_0_eq]
  rfl
theorem p6_5_eq : p6_5=atPow zeroList 6 5 := by
  rw [p6_5,p5_5_eq,p5_4_eq,p5_3_eq,p5_2_eq,p5_1_eq,p5_0_eq]
  rfl
theorem p7_5_eq : p7_5=atPow zeroList 7 5 := by
  rw [p7_5,p6_5_eq,p6_4_eq,p6_3_eq,p6_2_eq,p6_1_eq,p6_0_eq]
  rfl
theorem r5_eq : r5=Y zeroList (1:Form) 5 := by
  rw [r5,p7_5_eq]
  rfl
theorem p1_6_eq : p1_6=atPow zeroList 1 6 := rfl
theorem p2_6_eq : p2_6=atPow zeroList 2 6 := by
  rw [p2_6,p1_6_eq,p1_5_eq,p1_4_eq,p1_3_eq,p1_2_eq,p1_1_eq,p1_0_eq]
  rfl
theorem p3_6_eq : p3_6=atPow zeroList 3 6 := by
  rw [p3_6,p2_6_eq,p2_5_eq,p2_4_eq,p2_3_eq,p2_2_eq,p2_1_eq,p2_0_eq]
  rfl
theorem p4_6_eq : p4_6=atPow zeroList 4 6 := by
  rw [p4_6,p3_6_eq,p3_5_eq,p3_4_eq,p3_3_eq,p3_2_eq,p3_1_eq,p3_0_eq]
  rfl
theorem p5_6_eq : p5_6=atPow zeroList 5 6 := by
  rw [p5_6,p4_6_eq,p4_5_eq,p4_4_eq,p4_3_eq,p4_2_eq,p4_1_eq,p4_0_eq]
  rfl
theorem p6_6_eq : p6_6=atPow zeroList 6 6 := by
  rw [p6_6,p5_6_eq,p5_5_eq,p5_4_eq,p5_3_eq,p5_2_eq,p5_1_eq,p5_0_eq]
  rfl
theorem p7_6_eq : p7_6=atPow zeroList 7 6 := by
  rw [p7_6,p6_6_eq,p6_5_eq,p6_4_eq,p6_3_eq,p6_2_eq,p6_1_eq,p6_0_eq]
  rfl
theorem r6_eq : r6=Y zeroList (1:Form) 6 := by
  rw [r6,p7_6_eq]
  rfl
theorem p1_7_eq : p1_7=atPow zeroList 1 7 := rfl
theorem p2_7_eq : p2_7=atPow zeroList 2 7 := by
  rw [p2_7,p1_7_eq,p1_6_eq,p1_5_eq,p1_4_eq,p1_3_eq,p1_2_eq,p1_1_eq,p1_0_eq]
  rfl
theorem p3_7_eq : p3_7=atPow zeroList 3 7 := by
  rw [p3_7,p2_7_eq,p2_6_eq,p2_5_eq,p2_4_eq,p2_3_eq,p2_2_eq,p2_1_eq,p2_0_eq]
  rfl
theorem p4_7_eq : p4_7=atPow zeroList 4 7 := by
  rw [p4_7,p3_7_eq,p3_6_eq,p3_5_eq,p3_4_eq,p3_3_eq,p3_2_eq,p3_1_eq,p3_0_eq]
  rfl
theorem p5_7_eq : p5_7=atPow zeroList 5 7 := by
  rw [p5_7,p4_7_eq,p4_6_eq,p4_5_eq,p4_4_eq,p4_3_eq,p4_2_eq,p4_1_eq,p4_0_eq]
  rfl
theorem p6_7_eq : p6_7=atPow zeroList 6 7 := by
  rw [p6_7,p5_7_eq,p5_6_eq,p5_5_eq,p5_4_eq,p5_3_eq,p5_2_eq,p5_1_eq,p5_0_eq]
  rfl
theorem p7_7_eq : p7_7=atPow zeroList 7 7 := by
  rw [p7_7,p6_7_eq,p6_6_eq,p6_5_eq,p6_4_eq,p6_3_eq,p6_2_eq,p6_1_eq,p6_0_eq]
  rfl
theorem r7_eq : r7=Y zeroList (1:Form) 7 := by
  rw [r7,p7_7_eq]
  rfl
theorem p1_8_eq : p1_8=atPow zeroList 1 8 := rfl
theorem p2_8_eq : p2_8=atPow zeroList 2 8 := by
  rw [p2_8,p1_8_eq,p1_7_eq,p1_6_eq,p1_5_eq,p1_4_eq,p1_3_eq,p1_2_eq,p1_1_eq]
  rfl
theorem p3_8_eq : p3_8=atPow zeroList 3 8 := by
  rw [p3_8,p2_8_eq,p2_7_eq,p2_6_eq,p2_5_eq,p2_4_eq,p2_3_eq,p2_2_eq,p2_1_eq]
  rfl
theorem p4_8_eq : p4_8=atPow zeroList 4 8 := by
  rw [p4_8,p3_8_eq,p3_7_eq,p3_6_eq,p3_5_eq,p3_4_eq,p3_3_eq,p3_2_eq,p3_1_eq]
  rfl
theorem p5_8_eq : p5_8=atPow zeroList 5 8 := by
  rw [p5_8,p4_8_eq,p4_7_eq,p4_6_eq,p4_5_eq,p4_4_eq,p4_3_eq,p4_2_eq,p4_1_eq]
  rfl
theorem p6_8_eq : p6_8=atPow zeroList 6 8 := by
  rw [p6_8,p5_8_eq,p5_7_eq,p5_6_eq,p5_5_eq,p5_4_eq,p5_3_eq,p5_2_eq,p5_1_eq]
  rfl
theorem p7_8_eq : p7_8=atPow zeroList 7 8 := by
  rw [p7_8,p6_8_eq,p6_7_eq,p6_6_eq,p6_5_eq,p6_4_eq,p6_3_eq,p6_2_eq,p6_1_eq]
  rfl
theorem r8_eq : r8=Y zeroList (1:Form) 8 := by
  rw [r8,p7_8_eq]
  rfl
theorem p1_9_eq : p1_9=atPow zeroList 1 9 := rfl
theorem p2_9_eq : p2_9=atPow zeroList 2 9 := by
  rw [p2_9,p1_9_eq,p1_8_eq,p1_7_eq,p1_6_eq,p1_5_eq,p1_4_eq,p1_3_eq,p1_2_eq]
  rfl
theorem p3_9_eq : p3_9=atPow zeroList 3 9 := by
  rw [p3_9,p2_9_eq,p2_8_eq,p2_7_eq,p2_6_eq,p2_5_eq,p2_4_eq,p2_3_eq,p2_2_eq]
  rfl
theorem p4_9_eq : p4_9=atPow zeroList 4 9 := by
  rw [p4_9,p3_9_eq,p3_8_eq,p3_7_eq,p3_6_eq,p3_5_eq,p3_4_eq,p3_3_eq,p3_2_eq]
  rfl
theorem p5_9_eq : p5_9=atPow zeroList 5 9 := by
  rw [p5_9,p4_9_eq,p4_8_eq,p4_7_eq,p4_6_eq,p4_5_eq,p4_4_eq,p4_3_eq,p4_2_eq]
  rfl
theorem p6_9_eq : p6_9=atPow zeroList 6 9 := by
  rw [p6_9,p5_9_eq,p5_8_eq,p5_7_eq,p5_6_eq,p5_5_eq,p5_4_eq,p5_3_eq,p5_2_eq]
  rfl
theorem p7_9_eq : p7_9=atPow zeroList 7 9 := by
  rw [p7_9,p6_9_eq,p6_8_eq,p6_7_eq,p6_6_eq,p6_5_eq,p6_4_eq,p6_3_eq,p6_2_eq]
  rfl
theorem r9_eq : r9=Y zeroList (1:Form) 9 := by
  rw [r9,p7_9_eq]
  rfl
theorem p1_10_eq : p1_10=atPow zeroList 1 10 := rfl
theorem p2_10_eq : p2_10=atPow zeroList 2 10 := by
  rw [p2_10,p1_10_eq,p1_9_eq,p1_8_eq,p1_7_eq,p1_6_eq,p1_5_eq,p1_4_eq,p1_3_eq]
  rfl
theorem p3_10_eq : p3_10=atPow zeroList 3 10 := by
  rw [p3_10,p2_10_eq,p2_9_eq,p2_8_eq,p2_7_eq,p2_6_eq,p2_5_eq,p2_4_eq,p2_3_eq]
  rfl
theorem p4_10_eq : p4_10=atPow zeroList 4 10 := by
  rw [p4_10,p3_10_eq,p3_9_eq,p3_8_eq,p3_7_eq,p3_6_eq,p3_5_eq,p3_4_eq,p3_3_eq]
  rfl
theorem p5_10_eq : p5_10=atPow zeroList 5 10 := by
  rw [p5_10,p4_10_eq,p4_9_eq,p4_8_eq,p4_7_eq,p4_6_eq,p4_5_eq,p4_4_eq,p4_3_eq]
  rfl
theorem p6_10_eq : p6_10=atPow zeroList 6 10 := by
  rw [p6_10,p5_10_eq,p5_9_eq,p5_8_eq,p5_7_eq,p5_6_eq,p5_5_eq,p5_4_eq,p5_3_eq]
  rfl
theorem p7_10_eq : p7_10=atPow zeroList 7 10 := by
  rw [p7_10,p6_10_eq,p6_9_eq,p6_8_eq,p6_7_eq,p6_6_eq,p6_5_eq,p6_4_eq,p6_3_eq]
  rfl
theorem r10_eq : r10=Y zeroList (1:Form) 10 := by
  rw [r10,p7_10_eq]
  rfl
theorem p1_11_eq : p1_11=atPow zeroList 1 11 := rfl
theorem p2_11_eq : p2_11=atPow zeroList 2 11 := by
  rw [p2_11,p1_11_eq,p1_10_eq,p1_9_eq,p1_8_eq,p1_7_eq,p1_6_eq,p1_5_eq,p1_4_eq]
  rfl
theorem p3_11_eq : p3_11=atPow zeroList 3 11 := by
  rw [p3_11,p2_11_eq,p2_10_eq,p2_9_eq,p2_8_eq,p2_7_eq,p2_6_eq,p2_5_eq,p2_4_eq]
  rfl
theorem p4_11_eq : p4_11=atPow zeroList 4 11 := by
  rw [p4_11,p3_11_eq,p3_10_eq,p3_9_eq,p3_8_eq,p3_7_eq,p3_6_eq,p3_5_eq,p3_4_eq]
  rfl
theorem p5_11_eq : p5_11=atPow zeroList 5 11 := by
  rw [p5_11,p4_11_eq,p4_10_eq,p4_9_eq,p4_8_eq,p4_7_eq,p4_6_eq,p4_5_eq,p4_4_eq]
  rfl
theorem p6_11_eq : p6_11=atPow zeroList 6 11 := by
  rw [p6_11,p5_11_eq,p5_10_eq,p5_9_eq,p5_8_eq,p5_7_eq,p5_6_eq,p5_5_eq,p5_4_eq]
  rfl
theorem p7_11_eq : p7_11=atPow zeroList 7 11 := by
  rw [p7_11,p6_11_eq,p6_10_eq,p6_9_eq,p6_8_eq,p6_7_eq,p6_6_eq,p6_5_eq,p6_4_eq]
  rfl
theorem r11_eq : r11=Y zeroList (1:Form) 11 := by
  rw [r11,p7_11_eq]
  rfl
theorem p1_12_eq : p1_12=atPow zeroList 1 12 := rfl
theorem p2_12_eq : p2_12=atPow zeroList 2 12 := by
  rw [p2_12,p1_12_eq,p1_11_eq,p1_10_eq,p1_9_eq,p1_8_eq,p1_7_eq,p1_6_eq,p1_5_eq]
  rfl
theorem p3_12_eq : p3_12=atPow zeroList 3 12 := by
  rw [p3_12,p2_12_eq,p2_11_eq,p2_10_eq,p2_9_eq,p2_8_eq,p2_7_eq,p2_6_eq,p2_5_eq]
  rfl
theorem p4_12_eq : p4_12=atPow zeroList 4 12 := by
  rw [p4_12,p3_12_eq,p3_11_eq,p3_10_eq,p3_9_eq,p3_8_eq,p3_7_eq,p3_6_eq,p3_5_eq]
  rfl
theorem p5_12_eq : p5_12=atPow zeroList 5 12 := by
  rw [p5_12,p4_12_eq,p4_11_eq,p4_10_eq,p4_9_eq,p4_8_eq,p4_7_eq,p4_6_eq,p4_5_eq]
  rfl
theorem p6_12_eq : p6_12=atPow zeroList 6 12 := by
  rw [p6_12,p5_12_eq,p5_11_eq,p5_10_eq,p5_9_eq,p5_8_eq,p5_7_eq,p5_6_eq,p5_5_eq]
  rfl
theorem p7_12_eq : p7_12=atPow zeroList 7 12 := by
  rw [p7_12,p6_12_eq,p6_11_eq,p6_10_eq,p6_9_eq,p6_8_eq,p6_7_eq,p6_6_eq,p6_5_eq]
  rfl
theorem r12_eq : r12=Y zeroList (1:Form) 12 := by
  rw [r12,p7_12_eq]
  rfl
theorem p1_13_eq : p1_13=atPow zeroList 1 13 := rfl
theorem p2_13_eq : p2_13=atPow zeroList 2 13 := by
  rw [p2_13,p1_13_eq,p1_12_eq,p1_11_eq,p1_10_eq,p1_9_eq,p1_8_eq,p1_7_eq,p1_6_eq]
  rfl
theorem p3_13_eq : p3_13=atPow zeroList 3 13 := by
  rw [p3_13,p2_13_eq,p2_12_eq,p2_11_eq,p2_10_eq,p2_9_eq,p2_8_eq,p2_7_eq,p2_6_eq]
  rfl
theorem p4_13_eq : p4_13=atPow zeroList 4 13 := by
  rw [p4_13,p3_13_eq,p3_12_eq,p3_11_eq,p3_10_eq,p3_9_eq,p3_8_eq,p3_7_eq,p3_6_eq]
  rfl
theorem p5_13_eq : p5_13=atPow zeroList 5 13 := by
  rw [p5_13,p4_13_eq,p4_12_eq,p4_11_eq,p4_10_eq,p4_9_eq,p4_8_eq,p4_7_eq,p4_6_eq]
  rfl
theorem p6_13_eq : p6_13=atPow zeroList 6 13 := by
  rw [p6_13,p5_13_eq,p5_12_eq,p5_11_eq,p5_10_eq,p5_9_eq,p5_8_eq,p5_7_eq,p5_6_eq]
  rfl
theorem p7_13_eq : p7_13=atPow zeroList 7 13 := by
  rw [p7_13,p6_13_eq,p6_12_eq,p6_11_eq,p6_10_eq,p6_9_eq,p6_8_eq,p6_7_eq,p6_6_eq]
  rfl
theorem r13_eq : r13=Y zeroList (1:Form) 13 := by
  rw [r13,p7_13_eq,lamb_eq,p7_0_eq]
  rfl
theorem p1_14_eq : p1_14=atPow zeroList 1 14 := rfl
theorem p2_14_eq : p2_14=atPow zeroList 2 14 := by
  rw [p2_14,p1_14_eq,p1_13_eq,p1_12_eq,p1_11_eq,p1_10_eq,p1_9_eq,p1_8_eq,p1_7_eq]
  rfl
theorem p3_14_eq : p3_14=atPow zeroList 3 14 := by
  rw [p3_14,p2_14_eq,p2_13_eq,p2_12_eq,p2_11_eq,p2_10_eq,p2_9_eq,p2_8_eq,p2_7_eq]
  rfl
theorem p4_14_eq : p4_14=atPow zeroList 4 14 := by
  rw [p4_14,p3_14_eq,p3_13_eq,p3_12_eq,p3_11_eq,p3_10_eq,p3_9_eq,p3_8_eq,p3_7_eq]
  rfl
theorem p5_14_eq : p5_14=atPow zeroList 5 14 := by
  rw [p5_14,p4_14_eq,p4_13_eq,p4_12_eq,p4_11_eq,p4_10_eq,p4_9_eq,p4_8_eq,p4_7_eq]
  rfl
theorem p6_14_eq : p6_14=atPow zeroList 6 14 := by
  rw [p6_14,p5_14_eq,p5_13_eq,p5_12_eq,p5_11_eq,p5_10_eq,p5_9_eq,p5_8_eq,p5_7_eq]
  rfl
theorem p7_14_eq : p7_14=atPow zeroList 7 14 := by
  rw [p7_14,p6_14_eq,p6_13_eq,p6_12_eq,p6_11_eq,p6_10_eq,p6_9_eq,p6_8_eq,p6_7_eq]
  rfl
theorem r14_eq : r14=Y zeroList (1:Form) 14 := by
  rw [r14,p7_14_eq,lamb_eq,p7_1_eq]
  rfl
theorem p1_15_eq : p1_15=atPow zeroList 1 15 := rfl
theorem p2_15_eq : p2_15=atPow zeroList 2 15 := by
  rw [p2_15,p1_15_eq,p1_14_eq,p1_13_eq,p1_12_eq,p1_11_eq,p1_10_eq,p1_9_eq,p1_8_eq]
  rfl
theorem p3_15_eq : p3_15=atPow zeroList 3 15 := by
  rw [p3_15,p2_15_eq,p2_14_eq,p2_13_eq,p2_12_eq,p2_11_eq,p2_10_eq,p2_9_eq,p2_8_eq]
  rfl
theorem p4_15_eq : p4_15=atPow zeroList 4 15 := by
  rw [p4_15,p3_15_eq,p3_14_eq,p3_13_eq,p3_12_eq,p3_11_eq,p3_10_eq,p3_9_eq,p3_8_eq]
  rfl
theorem p5_15_eq : p5_15=atPow zeroList 5 15 := by
  rw [p5_15,p4_15_eq,p4_14_eq,p4_13_eq,p4_12_eq,p4_11_eq,p4_10_eq,p4_9_eq,p4_8_eq]
  rfl
theorem p6_15_eq : p6_15=atPow zeroList 6 15 := by
  rw [p6_15,p5_15_eq,p5_14_eq,p5_13_eq,p5_12_eq,p5_11_eq,p5_10_eq,p5_9_eq,p5_8_eq]
  rfl
theorem p7_15_eq : p7_15=atPow zeroList 7 15 := by
  rw [p7_15,p6_15_eq,p6_14_eq,p6_13_eq,p6_12_eq,p6_11_eq,p6_10_eq,p6_9_eq,p6_8_eq]
  rfl
theorem r15_eq : r15=Y zeroList (1:Form) 15 := by
  rw [r15,p7_15_eq,lamb_eq,p7_2_eq]
  rfl
theorem p1_16_eq : p1_16=atPow zeroList 1 16 := rfl
theorem p2_16_eq : p2_16=atPow zeroList 2 16 := by
  rw [p2_16,p1_16_eq,p1_15_eq,p1_14_eq,p1_13_eq,p1_12_eq,p1_11_eq,p1_10_eq,p1_9_eq]
  rfl
theorem p3_16_eq : p3_16=atPow zeroList 3 16 := by
  rw [p3_16,p2_16_eq,p2_15_eq,p2_14_eq,p2_13_eq,p2_12_eq,p2_11_eq,p2_10_eq,p2_9_eq]
  rfl
theorem p4_16_eq : p4_16=atPow zeroList 4 16 := by
  rw [p4_16,p3_16_eq,p3_15_eq,p3_14_eq,p3_13_eq,p3_12_eq,p3_11_eq,p3_10_eq,p3_9_eq]
  rfl
theorem p5_16_eq : p5_16=atPow zeroList 5 16 := by
  rw [p5_16,p4_16_eq,p4_15_eq,p4_14_eq,p4_13_eq,p4_12_eq,p4_11_eq,p4_10_eq,p4_9_eq]
  rfl
theorem p6_16_eq : p6_16=atPow zeroList 6 16 := by
  rw [p6_16,p5_16_eq,p5_15_eq,p5_14_eq,p5_13_eq,p5_12_eq,p5_11_eq,p5_10_eq,p5_9_eq]
  rfl
theorem p7_16_eq : p7_16=atPow zeroList 7 16 := by
  rw [p7_16,p6_16_eq,p6_15_eq,p6_14_eq,p6_13_eq,p6_12_eq,p6_11_eq,p6_10_eq,p6_9_eq]
  rfl
theorem r16_eq : r16=Y zeroList (1:Form) 16 := by
  rw [r16,p7_16_eq,lamb_eq,p7_3_eq]
  rfl
theorem p1_17_eq : p1_17=atPow zeroList 1 17 := rfl
theorem p2_17_eq : p2_17=atPow zeroList 2 17 := by
  rw [p2_17,p1_17_eq,p1_16_eq,p1_15_eq,p1_14_eq,p1_13_eq,p1_12_eq,p1_11_eq,p1_10_eq]
  rfl
theorem p3_17_eq : p3_17=atPow zeroList 3 17 := by
  rw [p3_17,p2_17_eq,p2_16_eq,p2_15_eq,p2_14_eq,p2_13_eq,p2_12_eq,p2_11_eq,p2_10_eq]
  rfl
theorem p4_17_eq : p4_17=atPow zeroList 4 17 := by
  rw [p4_17,p3_17_eq,p3_16_eq,p3_15_eq,p3_14_eq,p3_13_eq,p3_12_eq,p3_11_eq,p3_10_eq]
  rfl
theorem p5_17_eq : p5_17=atPow zeroList 5 17 := by
  rw [p5_17,p4_17_eq,p4_16_eq,p4_15_eq,p4_14_eq,p4_13_eq,p4_12_eq,p4_11_eq,p4_10_eq]
  rfl
theorem p6_17_eq : p6_17=atPow zeroList 6 17 := by
  rw [p6_17,p5_17_eq,p5_16_eq,p5_15_eq,p5_14_eq,p5_13_eq,p5_12_eq,p5_11_eq,p5_10_eq]
  rfl
theorem p7_17_eq : p7_17=atPow zeroList 7 17 := by
  rw [p7_17,p6_17_eq,p6_16_eq,p6_15_eq,p6_14_eq,p6_13_eq,p6_12_eq,p6_11_eq,p6_10_eq]
  rfl
theorem r17_eq : r17=Y zeroList (1:Form) 17 := by
  rw [r17,p7_17_eq,lamb_eq,p7_4_eq]
  rfl
theorem p1_18_eq : p1_18=atPow zeroList 1 18 := rfl
theorem p2_18_eq : p2_18=atPow zeroList 2 18 := by
  rw [p2_18,p1_18_eq,p1_17_eq,p1_16_eq,p1_15_eq,p1_14_eq,p1_13_eq,p1_12_eq,p1_11_eq]
  rfl
theorem p3_18_eq : p3_18=atPow zeroList 3 18 := by
  rw [p3_18,p2_18_eq,p2_17_eq,p2_16_eq,p2_15_eq,p2_14_eq,p2_13_eq,p2_12_eq,p2_11_eq]
  rfl
theorem p4_18_eq : p4_18=atPow zeroList 4 18 := by
  rw [p4_18,p3_18_eq,p3_17_eq,p3_16_eq,p3_15_eq,p3_14_eq,p3_13_eq,p3_12_eq,p3_11_eq]
  rfl
theorem p5_18_eq : p5_18=atPow zeroList 5 18 := by
  rw [p5_18,p4_18_eq,p4_17_eq,p4_16_eq,p4_15_eq,p4_14_eq,p4_13_eq,p4_12_eq,p4_11_eq]
  rfl
theorem p6_18_eq : p6_18=atPow zeroList 6 18 := by
  rw [p6_18,p5_18_eq,p5_17_eq,p5_16_eq,p5_15_eq,p5_14_eq,p5_13_eq,p5_12_eq,p5_11_eq]
  rfl
theorem p7_18_eq : p7_18=atPow zeroList 7 18 := by
  rw [p7_18,p6_18_eq,p6_17_eq,p6_16_eq,p6_15_eq,p6_14_eq,p6_13_eq,p6_12_eq,p6_11_eq]
  rfl
theorem r18_eq : r18=Y zeroList (1:Form) 18 := by
  rw [r18,p7_18_eq,lamb_eq,p7_5_eq]
  rfl
theorem p1_19_eq : p1_19=atPow zeroList 1 19 := rfl
theorem p2_19_eq : p2_19=atPow zeroList 2 19 := by
  rw [p2_19,p1_19_eq,p1_18_eq,p1_17_eq,p1_16_eq,p1_15_eq,p1_14_eq,p1_13_eq,p1_12_eq]
  rfl
theorem p3_19_eq : p3_19=atPow zeroList 3 19 := by
  rw [p3_19,p2_19_eq,p2_18_eq,p2_17_eq,p2_16_eq,p2_15_eq,p2_14_eq,p2_13_eq,p2_12_eq]
  rfl
theorem p4_19_eq : p4_19=atPow zeroList 4 19 := by
  rw [p4_19,p3_19_eq,p3_18_eq,p3_17_eq,p3_16_eq,p3_15_eq,p3_14_eq,p3_13_eq,p3_12_eq]
  rfl
theorem p5_19_eq : p5_19=atPow zeroList 5 19 := by
  rw [p5_19,p4_19_eq,p4_18_eq,p4_17_eq,p4_16_eq,p4_15_eq,p4_14_eq,p4_13_eq,p4_12_eq]
  rfl
theorem p6_19_eq : p6_19=atPow zeroList 6 19 := by
  rw [p6_19,p5_19_eq,p5_18_eq,p5_17_eq,p5_16_eq,p5_15_eq,p5_14_eq,p5_13_eq,p5_12_eq]
  rfl
theorem p7_19_eq : p7_19=atPow zeroList 7 19 := by
  rw [p7_19,p6_19_eq,p6_18_eq,p6_17_eq,p6_16_eq,p6_15_eq,p6_14_eq,p6_13_eq,p6_12_eq]
  rfl
theorem r19_eq : r19=Y zeroList (1:Form) 19 := by
  rw [r19,p7_19_eq,lamb_eq,p7_6_eq]
  rfl
theorem g0_eq : g0=G zeroList (1:Form) 0 := by
  rw [g0,r0_eq,r1_eq,r2_eq,r3_eq,r4_eq,r5_eq,r6_eq,r7_eq,r8_eq,r9_eq,r10_eq,r11_eq,r12_eq,r13_eq,r14_eq,r15_eq,r16_eq]
  rfl
theorem h0_eq : h0=H zeroList (1:Form) 0 := by
  rw [h0,g0_eq,p3_0_eq]
  rfl
theorem g1_eq : g1=G zeroList (1:Form) 1 := by
  rw [g1,r0_eq,r1_eq,r2_eq,r3_eq,r4_eq,r5_eq,r6_eq,r7_eq,r8_eq,r9_eq,r10_eq,r11_eq,r12_eq,r13_eq,r14_eq,r15_eq,r16_eq]
  rfl
theorem h1_eq : h1=H zeroList (1:Form) 1 := by
  rw [h1,g0_eq,g1_eq,p3_0_eq,p3_1_eq]
  rfl
theorem g2_eq : g2=G zeroList (1:Form) 2 := by
  rw [g2,r0_eq,r1_eq,r2_eq,r3_eq,r4_eq,r5_eq,r6_eq,r7_eq,r8_eq,r9_eq,r10_eq,r11_eq,r12_eq,r13_eq,r14_eq,r15_eq,r16_eq]
  rfl
theorem h2_eq : h2=H zeroList (1:Form) 2 := by
  rw [h2,g0_eq,g1_eq,g2_eq,p3_0_eq,p3_1_eq,p3_2_eq]
  rfl
theorem g3_eq : g3=G zeroList (1:Form) 3 := by
  rw [g3,r0_eq,r1_eq,r2_eq,r3_eq,r4_eq,r5_eq,r6_eq,r7_eq,r8_eq,r9_eq,r10_eq,r11_eq,r12_eq,r13_eq,r14_eq,r15_eq,r16_eq]
  rfl
theorem h3_eq : h3=H zeroList (1:Form) 3 := by
  rw [h3,g0_eq,g1_eq,g2_eq,g3_eq,p3_0_eq,p3_1_eq,p3_2_eq,p3_3_eq]
  rfl
theorem g4_eq : g4=G zeroList (1:Form) 4 := by
  rw [g4,r0_eq,r1_eq,r2_eq,r3_eq,r4_eq,r5_eq,r6_eq,r7_eq,r8_eq,r9_eq,r10_eq,r11_eq,r12_eq,r13_eq,r14_eq,r15_eq,r16_eq]
  rfl
theorem h4_eq : h4=H zeroList (1:Form) 4 := by
  rw [h4,g0_eq,g1_eq,g2_eq,g3_eq,g4_eq,p3_0_eq,p3_1_eq,p3_2_eq,p3_3_eq,p3_4_eq]
  rfl
theorem g5_eq : g5=G zeroList (1:Form) 5 := by
  rw [g5,r0_eq,r1_eq,r2_eq,r3_eq,r4_eq,r5_eq,r6_eq,r7_eq,r8_eq,r9_eq,r10_eq,r11_eq,r12_eq,r13_eq,r14_eq,r15_eq,r16_eq]
  rfl
theorem h5_eq : h5=H zeroList (1:Form) 5 := by
  rw [h5,g0_eq,g1_eq,g2_eq,g3_eq,g4_eq,g5_eq,p3_0_eq,p3_1_eq,p3_2_eq,p3_3_eq,p3_4_eq,p3_5_eq]
  rfl
theorem quot_eq : quot=R21 zeroList (1:Form) := by
  rw [quot,h1_eq,h0_eq]
  rfl

theorem checkFirst : test ⟨64,8,8⟩ 512 (r17-(X₁^2*X₃+X₁*X₂^2))=true := by decide +kernel
theorem checkQuot : test ⟨96,10,10⟩ 1000 (quot-(-X₁^3*X₂+3*X₃^3))=true := by decide +kernel
theorem checkResidue : test ⟨96,10,10⟩ 1000 (h5-(5*(X₁*X₃+X₂^2)-X₁^5+8*X₁*X₂*X₃^2+9*X₂^3*X₃))=true := by decide +kernel
end Zero
end MF01.Seven.Special
