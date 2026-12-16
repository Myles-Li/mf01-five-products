import NLA.MF01.CollisionGrade13

/-! Shared circuit for the five high rows and the last determinant. -/
namespace MF01.Seven.Big
open Digits13.Weighted Digits13.Weighted.Expr Ix
def entries : List (Expr Ix) := [1,0,var x2,var x3,var x4,var x5,var x6,var x7]
def p1_9 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*0+var x7*0
def p1_8 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*0+var x7*0
def p1_7 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*0+var x7*1
def p1_6 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*1
def p1_5 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*1
def p1_4 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*1
def p1_3 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*1
def p1_2 : Expr Ix := 0+1*0+0*0+var x2*1
def p2_9 : Expr Ix := 0+1*p1_9+0*p1_8+var x2*p1_7+var x3*p1_6+var x4*p1_5+var x5*p1_4+var x6*p1_3+var x7*p1_2
def p1_1 : Expr Ix := 0+1*0+0*1
def p2_8 : Expr Ix := 0+1*p1_8+0*p1_7+var x2*p1_6+var x3*p1_5+var x4*p1_4+var x5*p1_3+var x6*p1_2+var x7*p1_1
def p1_0 : Expr Ix := 0+1*1
def p2_7 : Expr Ix := 0+1*p1_7+0*p1_6+var x2*p1_5+var x3*p1_4+var x4*p1_3+var x5*p1_2+var x6*p1_1+var x7*p1_0
def p2_6 : Expr Ix := 0+1*p1_6+0*p1_5+var x2*p1_4+var x3*p1_3+var x4*p1_2+var x5*p1_1+var x6*p1_0
def p2_5 : Expr Ix := 0+1*p1_5+0*p1_4+var x2*p1_3+var x3*p1_2+var x4*p1_1+var x5*p1_0
def p2_4 : Expr Ix := 0+1*p1_4+0*p1_3+var x2*p1_2+var x3*p1_1+var x4*p1_0
def p2_3 : Expr Ix := 0+1*p1_3+0*p1_2+var x2*p1_1+var x3*p1_0
def p2_2 : Expr Ix := 0+1*p1_2+0*p1_1+var x2*p1_0
def p3_9 : Expr Ix := 0+1*p2_9+0*p2_8+var x2*p2_7+var x3*p2_6+var x4*p2_5+var x5*p2_4+var x6*p2_3+var x7*p2_2
def p2_1 : Expr Ix := 0+1*p1_1+0*p1_0
def p3_8 : Expr Ix := 0+1*p2_8+0*p2_7+var x2*p2_6+var x3*p2_5+var x4*p2_4+var x5*p2_3+var x6*p2_2+var x7*p2_1
def p2_0 : Expr Ix := 0+1*p1_0
def p3_7 : Expr Ix := 0+1*p2_7+0*p2_6+var x2*p2_5+var x3*p2_4+var x4*p2_3+var x5*p2_2+var x6*p2_1+var x7*p2_0
def p3_6 : Expr Ix := 0+1*p2_6+0*p2_5+var x2*p2_4+var x3*p2_3+var x4*p2_2+var x5*p2_1+var x6*p2_0
def p3_5 : Expr Ix := 0+1*p2_5+0*p2_4+var x2*p2_3+var x3*p2_2+var x4*p2_1+var x5*p2_0
def p3_4 : Expr Ix := 0+1*p2_4+0*p2_3+var x2*p2_2+var x3*p2_1+var x4*p2_0
def p3_3 : Expr Ix := 0+1*p2_3+0*p2_2+var x2*p2_1+var x3*p2_0
def p3_2 : Expr Ix := 0+1*p2_2+0*p2_1+var x2*p2_0
def p4_9 : Expr Ix := 0+1*p3_9+0*p3_8+var x2*p3_7+var x3*p3_6+var x4*p3_5+var x5*p3_4+var x6*p3_3+var x7*p3_2
def p3_1 : Expr Ix := 0+1*p2_1+0*p2_0
def p4_8 : Expr Ix := 0+1*p3_8+0*p3_7+var x2*p3_6+var x3*p3_5+var x4*p3_4+var x5*p3_3+var x6*p3_2+var x7*p3_1
def p3_0 : Expr Ix := 0+1*p2_0
def p4_7 : Expr Ix := 0+1*p3_7+0*p3_6+var x2*p3_5+var x3*p3_4+var x4*p3_3+var x5*p3_2+var x6*p3_1+var x7*p3_0
def p4_6 : Expr Ix := 0+1*p3_6+0*p3_5+var x2*p3_4+var x3*p3_3+var x4*p3_2+var x5*p3_1+var x6*p3_0
def p4_5 : Expr Ix := 0+1*p3_5+0*p3_4+var x2*p3_3+var x3*p3_2+var x4*p3_1+var x5*p3_0
def p4_4 : Expr Ix := 0+1*p3_4+0*p3_3+var x2*p3_2+var x3*p3_1+var x4*p3_0
def p4_3 : Expr Ix := 0+1*p3_3+0*p3_2+var x2*p3_1+var x3*p3_0
def p4_2 : Expr Ix := 0+1*p3_2+0*p3_1+var x2*p3_0
def p5_9 : Expr Ix := 0+1*p4_9+0*p4_8+var x2*p4_7+var x3*p4_6+var x4*p4_5+var x5*p4_4+var x6*p4_3+var x7*p4_2
def p4_1 : Expr Ix := 0+1*p3_1+0*p3_0
def p5_8 : Expr Ix := 0+1*p4_8+0*p4_7+var x2*p4_6+var x3*p4_5+var x4*p4_4+var x5*p4_3+var x6*p4_2+var x7*p4_1
def p4_0 : Expr Ix := 0+1*p3_0
def p5_7 : Expr Ix := 0+1*p4_7+0*p4_6+var x2*p4_5+var x3*p4_4+var x4*p4_3+var x5*p4_2+var x6*p4_1+var x7*p4_0
def p5_6 : Expr Ix := 0+1*p4_6+0*p4_5+var x2*p4_4+var x3*p4_3+var x4*p4_2+var x5*p4_1+var x6*p4_0
def p5_5 : Expr Ix := 0+1*p4_5+0*p4_4+var x2*p4_3+var x3*p4_2+var x4*p4_1+var x5*p4_0
def p5_4 : Expr Ix := 0+1*p4_4+0*p4_3+var x2*p4_2+var x3*p4_1+var x4*p4_0
def p5_3 : Expr Ix := 0+1*p4_3+0*p4_2+var x2*p4_1+var x3*p4_0
def p5_2 : Expr Ix := 0+1*p4_2+0*p4_1+var x2*p4_0
def p6_9 : Expr Ix := 0+1*p5_9+0*p5_8+var x2*p5_7+var x3*p5_6+var x4*p5_5+var x5*p5_4+var x6*p5_3+var x7*p5_2
def p5_1 : Expr Ix := 0+1*p4_1+0*p4_0
def p6_8 : Expr Ix := 0+1*p5_8+0*p5_7+var x2*p5_6+var x3*p5_5+var x4*p5_4+var x5*p5_3+var x6*p5_2+var x7*p5_1
def p5_0 : Expr Ix := 0+1*p4_0
def p6_7 : Expr Ix := 0+1*p5_7+0*p5_6+var x2*p5_5+var x3*p5_4+var x4*p5_3+var x5*p5_2+var x6*p5_1+var x7*p5_0
def p6_6 : Expr Ix := 0+1*p5_6+0*p5_5+var x2*p5_4+var x3*p5_3+var x4*p5_2+var x5*p5_1+var x6*p5_0
def p6_5 : Expr Ix := 0+1*p5_5+0*p5_4+var x2*p5_3+var x3*p5_2+var x4*p5_1+var x5*p5_0
def p6_4 : Expr Ix := 0+1*p5_4+0*p5_3+var x2*p5_2+var x3*p5_1+var x4*p5_0
def p6_3 : Expr Ix := 0+1*p5_3+0*p5_2+var x2*p5_1+var x3*p5_0
def p6_2 : Expr Ix := 0+1*p5_2+0*p5_1+var x2*p5_0
def p7_9 : Expr Ix := 0+1*p6_9+0*p6_8+var x2*p6_7+var x3*p6_6+var x4*p6_5+var x5*p6_4+var x6*p6_3+var x7*p6_2
def p6_1 : Expr Ix := 0+1*p5_1+0*p5_0
def p7_8 : Expr Ix := 0+1*p6_8+0*p6_7+var x2*p6_6+var x3*p6_5+var x4*p6_4+var x5*p6_3+var x6*p6_2+var x7*p6_1
def p6_0 : Expr Ix := 0+1*p5_0
def p7_7 : Expr Ix := 0+1*p6_7+0*p6_6+var x2*p6_5+var x3*p6_4+var x4*p6_3+var x5*p6_2+var x6*p6_1+var x7*p6_0
def p7_6 : Expr Ix := 0+1*p6_6+0*p6_5+var x2*p6_4+var x3*p6_3+var x4*p6_2+var x5*p6_1+var x6*p6_0
def p7_5 : Expr Ix := 0+1*p6_5+0*p6_4+var x2*p6_3+var x3*p6_2+var x4*p6_1+var x5*p6_0
def p7_4 : Expr Ix := 0+1*p6_4+0*p6_3+var x2*p6_2+var x3*p6_1+var x4*p6_0
def p7_3 : Expr Ix := 0+1*p6_3+0*p6_2+var x2*p6_1+var x3*p6_0
def p7_2 : Expr Ix := 0+1*p6_2+0*p6_1+var x2*p6_0
def p8_9 : Expr Ix := 0+1*p7_9+0*p7_8+var x2*p7_7+var x3*p7_6+var x4*p7_5+var x5*p7_4+var x6*p7_3+var x7*p7_2
def p7_1 : Expr Ix := 0+1*p6_1+0*p6_0
def p8_8 : Expr Ix := 0+1*p7_8+0*p7_7+var x2*p7_6+var x3*p7_5+var x4*p7_4+var x5*p7_3+var x6*p7_2+var x7*p7_1
def p7_0 : Expr Ix := 0+1*p6_0
def p8_7 : Expr Ix := 0+1*p7_7+0*p7_6+var x2*p7_5+var x3*p7_4+var x4*p7_3+var x5*p7_2+var x6*p7_1+var x7*p7_0
def p8_6 : Expr Ix := 0+1*p7_6+0*p7_5+var x2*p7_4+var x3*p7_3+var x4*p7_2+var x5*p7_1+var x6*p7_0
def p8_5 : Expr Ix := 0+1*p7_5+0*p7_4+var x2*p7_3+var x3*p7_2+var x4*p7_1+var x5*p7_0
def p8_4 : Expr Ix := 0+1*p7_4+0*p7_3+var x2*p7_2+var x3*p7_1+var x4*p7_0
def p8_3 : Expr Ix := 0+1*p7_3+0*p7_2+var x2*p7_1+var x3*p7_0
def p8_2 : Expr Ix := 0+1*p7_2+0*p7_1+var x2*p7_0
def p9_9 : Expr Ix := 0+1*p8_9+0*p8_8+var x2*p8_7+var x3*p8_6+var x4*p8_5+var x5*p8_4+var x6*p8_3+var x7*p8_2
def p8_1 : Expr Ix := 0+1*p7_1+0*p7_0
def p9_8 : Expr Ix := 0+1*p8_8+0*p8_7+var x2*p8_6+var x3*p8_5+var x4*p8_4+var x5*p8_3+var x6*p8_2+var x7*p8_1
def p8_0 : Expr Ix := 0+1*p7_0
def p9_7 : Expr Ix := 0+1*p8_7+0*p8_6+var x2*p8_5+var x3*p8_4+var x4*p8_3+var x5*p8_2+var x6*p8_1+var x7*p8_0
def p9_6 : Expr Ix := 0+1*p8_6+0*p8_5+var x2*p8_4+var x3*p8_3+var x4*p8_2+var x5*p8_1+var x6*p8_0
def p9_5 : Expr Ix := 0+1*p8_5+0*p8_4+var x2*p8_3+var x3*p8_2+var x4*p8_1+var x5*p8_0
def p9_4 : Expr Ix := 0+1*p8_4+0*p8_3+var x2*p8_2+var x3*p8_1+var x4*p8_0
def p9_3 : Expr Ix := 0+1*p8_3+0*p8_2+var x2*p8_1+var x3*p8_0
def p9_2 : Expr Ix := 0+1*p8_2+0*p8_1+var x2*p8_0
def p10_9 : Expr Ix := 0+1*p9_9+0*p9_8+var x2*p9_7+var x3*p9_6+var x4*p9_5+var x5*p9_4+var x6*p9_3+var x7*p9_2
def p1_17 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*0+var x7*0
def p1_16 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*0+var x7*0
def p1_15 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*0+var x7*0
def p1_14 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*0+var x7*0
def p1_13 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*0+var x7*0
def p1_12 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*0+var x7*0
def p1_11 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*0+var x7*0
def p1_10 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*0+var x7*0
def p2_17 : Expr Ix := 0+1*p1_17+0*p1_16+var x2*p1_15+var x3*p1_14+var x4*p1_13+var x5*p1_12+var x6*p1_11+var x7*p1_10
def p2_16 : Expr Ix := 0+1*p1_16+0*p1_15+var x2*p1_14+var x3*p1_13+var x4*p1_12+var x5*p1_11+var x6*p1_10+var x7*p1_9
def p2_15 : Expr Ix := 0+1*p1_15+0*p1_14+var x2*p1_13+var x3*p1_12+var x4*p1_11+var x5*p1_10+var x6*p1_9+var x7*p1_8
def p2_14 : Expr Ix := 0+1*p1_14+0*p1_13+var x2*p1_12+var x3*p1_11+var x4*p1_10+var x5*p1_9+var x6*p1_8+var x7*p1_7
def p2_13 : Expr Ix := 0+1*p1_13+0*p1_12+var x2*p1_11+var x3*p1_10+var x4*p1_9+var x5*p1_8+var x6*p1_7+var x7*p1_6
def p2_12 : Expr Ix := 0+1*p1_12+0*p1_11+var x2*p1_10+var x3*p1_9+var x4*p1_8+var x5*p1_7+var x6*p1_6+var x7*p1_5
def p2_11 : Expr Ix := 0+1*p1_11+0*p1_10+var x2*p1_9+var x3*p1_8+var x4*p1_7+var x5*p1_6+var x6*p1_5+var x7*p1_4
def p2_10 : Expr Ix := 0+1*p1_10+0*p1_9+var x2*p1_8+var x3*p1_7+var x4*p1_6+var x5*p1_5+var x6*p1_4+var x7*p1_3
def p3_17 : Expr Ix := 0+1*p2_17+0*p2_16+var x2*p2_15+var x3*p2_14+var x4*p2_13+var x5*p2_12+var x6*p2_11+var x7*p2_10
def p3_16 : Expr Ix := 0+1*p2_16+0*p2_15+var x2*p2_14+var x3*p2_13+var x4*p2_12+var x5*p2_11+var x6*p2_10+var x7*p2_9
def p3_15 : Expr Ix := 0+1*p2_15+0*p2_14+var x2*p2_13+var x3*p2_12+var x4*p2_11+var x5*p2_10+var x6*p2_9+var x7*p2_8
def p3_14 : Expr Ix := 0+1*p2_14+0*p2_13+var x2*p2_12+var x3*p2_11+var x4*p2_10+var x5*p2_9+var x6*p2_8+var x7*p2_7
def p3_13 : Expr Ix := 0+1*p2_13+0*p2_12+var x2*p2_11+var x3*p2_10+var x4*p2_9+var x5*p2_8+var x6*p2_7+var x7*p2_6
def p3_12 : Expr Ix := 0+1*p2_12+0*p2_11+var x2*p2_10+var x3*p2_9+var x4*p2_8+var x5*p2_7+var x6*p2_6+var x7*p2_5
def p3_11 : Expr Ix := 0+1*p2_11+0*p2_10+var x2*p2_9+var x3*p2_8+var x4*p2_7+var x5*p2_6+var x6*p2_5+var x7*p2_4
def p3_10 : Expr Ix := 0+1*p2_10+0*p2_9+var x2*p2_8+var x3*p2_7+var x4*p2_6+var x5*p2_5+var x6*p2_4+var x7*p2_3
def p4_17 : Expr Ix := 0+1*p3_17+0*p3_16+var x2*p3_15+var x3*p3_14+var x4*p3_13+var x5*p3_12+var x6*p3_11+var x7*p3_10
def p4_16 : Expr Ix := 0+1*p3_16+0*p3_15+var x2*p3_14+var x3*p3_13+var x4*p3_12+var x5*p3_11+var x6*p3_10+var x7*p3_9
def p4_15 : Expr Ix := 0+1*p3_15+0*p3_14+var x2*p3_13+var x3*p3_12+var x4*p3_11+var x5*p3_10+var x6*p3_9+var x7*p3_8
def p4_14 : Expr Ix := 0+1*p3_14+0*p3_13+var x2*p3_12+var x3*p3_11+var x4*p3_10+var x5*p3_9+var x6*p3_8+var x7*p3_7
def p4_13 : Expr Ix := 0+1*p3_13+0*p3_12+var x2*p3_11+var x3*p3_10+var x4*p3_9+var x5*p3_8+var x6*p3_7+var x7*p3_6
def p4_12 : Expr Ix := 0+1*p3_12+0*p3_11+var x2*p3_10+var x3*p3_9+var x4*p3_8+var x5*p3_7+var x6*p3_6+var x7*p3_5
def p4_11 : Expr Ix := 0+1*p3_11+0*p3_10+var x2*p3_9+var x3*p3_8+var x4*p3_7+var x5*p3_6+var x6*p3_5+var x7*p3_4
def p4_10 : Expr Ix := 0+1*p3_10+0*p3_9+var x2*p3_8+var x3*p3_7+var x4*p3_6+var x5*p3_5+var x6*p3_4+var x7*p3_3
def p5_17 : Expr Ix := 0+1*p4_17+0*p4_16+var x2*p4_15+var x3*p4_14+var x4*p4_13+var x5*p4_12+var x6*p4_11+var x7*p4_10
def p5_16 : Expr Ix := 0+1*p4_16+0*p4_15+var x2*p4_14+var x3*p4_13+var x4*p4_12+var x5*p4_11+var x6*p4_10+var x7*p4_9
def p5_15 : Expr Ix := 0+1*p4_15+0*p4_14+var x2*p4_13+var x3*p4_12+var x4*p4_11+var x5*p4_10+var x6*p4_9+var x7*p4_8
def p5_14 : Expr Ix := 0+1*p4_14+0*p4_13+var x2*p4_12+var x3*p4_11+var x4*p4_10+var x5*p4_9+var x6*p4_8+var x7*p4_7
def p5_13 : Expr Ix := 0+1*p4_13+0*p4_12+var x2*p4_11+var x3*p4_10+var x4*p4_9+var x5*p4_8+var x6*p4_7+var x7*p4_6
def p5_12 : Expr Ix := 0+1*p4_12+0*p4_11+var x2*p4_10+var x3*p4_9+var x4*p4_8+var x5*p4_7+var x6*p4_6+var x7*p4_5
def p5_11 : Expr Ix := 0+1*p4_11+0*p4_10+var x2*p4_9+var x3*p4_8+var x4*p4_7+var x5*p4_6+var x6*p4_5+var x7*p4_4
def p5_10 : Expr Ix := 0+1*p4_10+0*p4_9+var x2*p4_8+var x3*p4_7+var x4*p4_6+var x5*p4_5+var x6*p4_4+var x7*p4_3
def p6_17 : Expr Ix := 0+1*p5_17+0*p5_16+var x2*p5_15+var x3*p5_14+var x4*p5_13+var x5*p5_12+var x6*p5_11+var x7*p5_10
def p6_16 : Expr Ix := 0+1*p5_16+0*p5_15+var x2*p5_14+var x3*p5_13+var x4*p5_12+var x5*p5_11+var x6*p5_10+var x7*p5_9
def p6_15 : Expr Ix := 0+1*p5_15+0*p5_14+var x2*p5_13+var x3*p5_12+var x4*p5_11+var x5*p5_10+var x6*p5_9+var x7*p5_8
def p6_14 : Expr Ix := 0+1*p5_14+0*p5_13+var x2*p5_12+var x3*p5_11+var x4*p5_10+var x5*p5_9+var x6*p5_8+var x7*p5_7
def p6_13 : Expr Ix := 0+1*p5_13+0*p5_12+var x2*p5_11+var x3*p5_10+var x4*p5_9+var x5*p5_8+var x6*p5_7+var x7*p5_6
def p6_12 : Expr Ix := 0+1*p5_12+0*p5_11+var x2*p5_10+var x3*p5_9+var x4*p5_8+var x5*p5_7+var x6*p5_6+var x7*p5_5
def p6_11 : Expr Ix := 0+1*p5_11+0*p5_10+var x2*p5_9+var x3*p5_8+var x4*p5_7+var x5*p5_6+var x6*p5_5+var x7*p5_4
def p6_10 : Expr Ix := 0+1*p5_10+0*p5_9+var x2*p5_8+var x3*p5_7+var x4*p5_6+var x5*p5_5+var x6*p5_4+var x7*p5_3
def p7_17 : Expr Ix := 0+1*p6_17+0*p6_16+var x2*p6_15+var x3*p6_14+var x4*p6_13+var x5*p6_12+var x6*p6_11+var x7*p6_10
def p1_18 : Expr Ix := 0+1*0+0*0+var x2*0+var x3*0+var x4*0+var x5*0+var x6*0+var x7*0
def p2_18 : Expr Ix := 0+1*p1_18+0*p1_17+var x2*p1_16+var x3*p1_15+var x4*p1_14+var x5*p1_13+var x6*p1_12+var x7*p1_11
def p3_18 : Expr Ix := 0+1*p2_18+0*p2_17+var x2*p2_16+var x3*p2_15+var x4*p2_14+var x5*p2_13+var x6*p2_12+var x7*p2_11
def p4_18 : Expr Ix := 0+1*p3_18+0*p3_17+var x2*p3_16+var x3*p3_15+var x4*p3_14+var x5*p3_13+var x6*p3_12+var x7*p3_11
def p5_18 : Expr Ix := 0+1*p4_18+0*p4_17+var x2*p4_16+var x3*p4_15+var x4*p4_14+var x5*p4_13+var x6*p4_12+var x7*p4_11
def p6_18 : Expr Ix := 0+1*p5_18+0*p5_17+var x2*p5_16+var x3*p5_15+var x4*p5_14+var x5*p5_13+var x6*p5_12+var x7*p5_11
def p7_18 : Expr Ix := 0+1*p6_18+0*p6_17+var x2*p6_16+var x3*p6_15+var x4*p6_14+var x5*p6_13+var x6*p6_12+var x7*p6_11
def p7_16 : Expr Ix := 0+1*p6_16+0*p6_15+var x2*p6_14+var x3*p6_13+var x4*p6_12+var x5*p6_11+var x6*p6_10+var x7*p6_9
def p7_15 : Expr Ix := 0+1*p6_15+0*p6_14+var x2*p6_13+var x3*p6_12+var x4*p6_11+var x5*p6_10+var x6*p6_9+var x7*p6_8
def p7_14 : Expr Ix := 0+1*p6_14+0*p6_13+var x2*p6_12+var x3*p6_11+var x4*p6_10+var x5*p6_9+var x6*p6_8+var x7*p6_7
def p7_13 : Expr Ix := 0+1*p6_13+0*p6_12+var x2*p6_11+var x3*p6_10+var x4*p6_9+var x5*p6_8+var x6*p6_7+var x7*p6_6
def p7_12 : Expr Ix := 0+1*p6_12+0*p6_11+var x2*p6_10+var x3*p6_9+var x4*p6_8+var x5*p6_7+var x6*p6_6+var x7*p6_5
def p7_11 : Expr Ix := 0+1*p6_11+0*p6_10+var x2*p6_9+var x3*p6_8+var x4*p6_7+var x5*p6_6+var x6*p6_5+var x7*p6_4
def p7_10 : Expr Ix := 0+1*p6_10+0*p6_9+var x2*p6_8+var x3*p6_7+var x4*p6_6+var x5*p6_5+var x6*p6_4+var x7*p6_3
def g0 : Expr Ix := 0+p7_0*0+p7_1*0+p7_2*0+p7_3*0+p7_4*p7_16+p7_5*p7_15+p7_6*p7_14+p7_7*p7_13+p7_8*p7_12+p7_9*p7_11+p7_10*p7_10+p7_11*p7_9+p7_12*p7_8+p7_13*p7_7+p7_14*p7_6+p7_15*p7_5+p7_16*p7_4+0*p7_3+0*p7_2+0*p7_1+0*p7_0
def g1 : Expr Ix := 0+p7_0*0+p7_1*0+p7_2*0+p7_3*0+p7_4*0+p7_5*p7_16+p7_6*p7_15+p7_7*p7_14+p7_8*p7_13+p7_9*p7_12+p7_10*p7_11+p7_11*p7_10+p7_12*p7_9+p7_13*p7_8+p7_14*p7_7+p7_15*p7_6+p7_16*p7_5+0*p7_4+0*p7_3+0*p7_2+0*p7_1+0*p7_0
def g2 : Expr Ix := 0+p7_0*0+p7_1*0+p7_2*0+p7_3*0+p7_4*0+p7_5*0+p7_6*p7_16+p7_7*p7_15+p7_8*p7_14+p7_9*p7_13+p7_10*p7_12+p7_11*p7_11+p7_12*p7_10+p7_13*p7_9+p7_14*p7_8+p7_15*p7_7+p7_16*p7_6+0*p7_5+0*p7_4+0*p7_3+0*p7_2+0*p7_1+0*p7_0
def g3 : Expr Ix := 0+p7_0*0+p7_1*0+p7_2*0+p7_3*0+p7_4*0+p7_5*0+p7_6*0+p7_7*p7_16+p7_8*p7_15+p7_9*p7_14+p7_10*p7_13+p7_11*p7_12+p7_12*p7_11+p7_13*p7_10+p7_14*p7_9+p7_15*p7_8+p7_16*p7_7+0*p7_6+0*p7_5+0*p7_4+0*p7_3+0*p7_2+0*p7_1+0*p7_0
def g4 : Expr Ix := 0+p7_0*0+p7_1*0+p7_2*0+p7_3*0+p7_4*0+p7_5*0+p7_6*0+p7_7*0+p7_8*p7_16+p7_9*p7_15+p7_10*p7_14+p7_11*p7_13+p7_12*p7_12+p7_13*p7_11+p7_14*p7_10+p7_15*p7_9+p7_16*p7_8+0*p7_7+0*p7_6+0*p7_5+0*p7_4+0*p7_3+0*p7_2+0*p7_1+0*p7_0
def g5 : Expr Ix := 0+p7_0*0+p7_1*0+p7_2*0+p7_3*0+p7_4*0+p7_5*0+p7_6*0+p7_7*0+p7_8*0+p7_9*p7_16+p7_10*p7_15+p7_11*p7_14+p7_12*p7_13+p7_13*p7_12+p7_14*p7_11+p7_15*p7_10+p7_16*p7_9+0*p7_8+0*p7_7+0*p7_6+0*p7_5+0*p7_4+0*p7_3+0*p7_2+0*p7_1+0*p7_0
def g6 : Expr Ix := 0+p7_0*0+p7_1*0+p7_2*0+p7_3*0+p7_4*0+p7_5*0+p7_6*0+p7_7*0+p7_8*0+p7_9*0+p7_10*p7_16+p7_11*p7_15+p7_12*p7_14+p7_13*p7_13+p7_14*p7_12+p7_15*p7_11+p7_16*p7_10+0*p7_9+0*p7_8+0*p7_7+0*p7_6+0*p7_5+0*p7_4+0*p7_3+0*p7_2+0*p7_1+0*p7_0
def g7 : Expr Ix := 0+p7_0*0+p7_1*0+p7_2*0+p7_3*0+p7_4*0+p7_5*0+p7_6*0+p7_7*0+p7_8*0+p7_9*0+p7_10*0+p7_11*p7_16+p7_12*p7_15+p7_13*p7_14+p7_14*p7_13+p7_15*p7_12+p7_16*p7_11+0*p7_10+0*p7_9+0*p7_8+0*p7_7+0*p7_6+0*p7_5+0*p7_4+0*p7_3+0*p7_2+0*p7_1+0*p7_0
def g8 : Expr Ix := 0+p7_0*0+p7_1*0+p7_2*0+p7_3*0+p7_4*0+p7_5*0+p7_6*0+p7_7*0+p7_8*0+p7_9*0+p7_10*0+p7_11*0+p7_12*p7_16+p7_13*p7_15+p7_14*p7_14+p7_15*p7_13+p7_16*p7_12+0*p7_11+0*p7_10+0*p7_9+0*p7_8+0*p7_7+0*p7_6+0*p7_5+0*p7_4+0*p7_3+0*p7_2+0*p7_1+0*p7_0
def g9 : Expr Ix := 0+p7_0*0+p7_1*0+p7_2*0+p7_3*0+p7_4*0+p7_5*0+p7_6*0+p7_7*0+p7_8*0+p7_9*0+p7_10*0+p7_11*0+p7_12*0+p7_13*p7_16+p7_14*p7_15+p7_15*p7_14+p7_16*p7_13+0*p7_12+0*p7_11+0*p7_10+0*p7_9+0*p7_8+0*p7_7+0*p7_6+0*p7_5+0*p7_4+0*p7_3+0*p7_2+0*p7_1+0*p7_0
def h0 : Expr Ix := 0+g0*p3_0
def h1 : Expr Ix := 0+g0*p3_1+g1*p3_0
def h2 : Expr Ix := 0+g0*p3_2+g1*p3_1+g2*p3_0
def h3 : Expr Ix := 0+g0*p3_3+g1*p3_2+g2*p3_1+g3*p3_0
def h4 : Expr Ix := 0+g0*p3_4+g1*p3_3+g2*p3_2+g3*p3_1+g4*p3_0
def h5 : Expr Ix := 0+g0*p3_5+g1*p3_4+g2*p3_3+g3*p3_2+g4*p3_1+g5*p3_0
def h6 : Expr Ix := 0+g0*p3_6+g1*p3_5+g2*p3_4+g3*p3_3+g4*p3_2+g5*p3_1+g6*p3_0
def h7 : Expr Ix := 0+g0*p3_7+g1*p3_6+g2*p3_5+g3*p3_4+g4*p3_3+g5*p3_2+g6*p3_1+g7*p3_0
def h8 : Expr Ix := 0+g0*p3_8+g1*p3_7+g2*p3_6+g3*p3_5+g4*p3_4+g5*p3_3+g6*p3_2+g7*p3_1+g8*p3_0
def h9 : Expr Ix := 0+g0*p3_9+g1*p3_8+g2*p3_7+g3*p3_6+g4*p3_5+g5*p3_4+g6*p3_3+g7*p3_2+g8*p3_1+g9*p3_0
def l0 : Expr Ix := 0+h0*h0
def l1 : Expr Ix := 0+h0*h1+h1*h0
def l2 : Expr Ix := 0+h0*h2+h1*h1+h2*h0
def l3 : Expr Ix := 0+h0*h3+h1*h2+h2*h1+h3*h0
def l4 : Expr Ix := 0+h0*0+h1*h3+h2*h2+h3*h1+0*h0
def l5 : Expr Ix := 0+h0*0+h1*0+h2*h3+h3*h2+0*h1+0*h0
def p8_10 : Expr Ix := 0+1*p7_10+0*p7_9+var x2*p7_8+var x3*p7_7+var x4*p7_6+var x5*p7_5+var x6*p7_4+var x7*p7_3
def p9_10 : Expr Ix := 0+1*p8_10+0*p8_9+var x2*p8_8+var x3*p8_7+var x4*p8_6+var x5*p8_5+var x6*p8_4+var x7*p8_3
def p10_10 : Expr Ix := 0+1*p9_10+0*p9_9+var x2*p9_8+var x3*p9_7+var x4*p9_6+var x5*p9_5+var x6*p9_4+var x7*p9_3
def j2 : Expr Ix := -(2*p10_10)
def q2 : Expr Ix := 0+l0*p3_2+l1*p3_1+l2*p3_0
def p8_11 : Expr Ix := 0+1*p7_11+0*p7_10+var x2*p7_9+var x3*p7_8+var x4*p7_7+var x5*p7_6+var x6*p7_5+var x7*p7_4
def p9_11 : Expr Ix := 0+1*p8_11+0*p8_10+var x2*p8_9+var x3*p8_8+var x4*p8_7+var x5*p8_6+var x6*p8_5+var x7*p8_4
def p10_11 : Expr Ix := 0+1*p9_11+0*p9_10+var x2*p9_9+var x3*p9_8+var x4*p9_7+var x5*p9_6+var x6*p9_5+var x7*p9_4
def j3 : Expr Ix := -(2*p10_11)
def q3 : Expr Ix := 0+l0*p3_3+l1*p3_2+l2*p3_1+l3*p3_0
def p8_13 : Expr Ix := 0+1*p7_13+0*p7_12+var x2*p7_11+var x3*p7_10+var x4*p7_9+var x5*p7_8+var x6*p7_7+var x7*p7_6
def p8_12 : Expr Ix := 0+1*p7_12+0*p7_11+var x2*p7_10+var x3*p7_9+var x4*p7_8+var x5*p7_7+var x6*p7_6+var x7*p7_5
def p9_13 : Expr Ix := 0+1*p8_13+0*p8_12+var x2*p8_11+var x3*p8_10+var x4*p8_9+var x5*p8_8+var x6*p8_7+var x7*p8_6
def p9_12 : Expr Ix := 0+1*p8_12+0*p8_11+var x2*p8_10+var x3*p8_9+var x4*p8_8+var x5*p8_7+var x6*p8_6+var x7*p8_5
def p10_13 : Expr Ix := 0+1*p9_13+0*p9_12+var x2*p9_11+var x3*p9_10+var x4*p9_9+var x5*p9_8+var x6*p9_7+var x7*p9_6
def j5 : Expr Ix := -(2*p10_13)
def q5 : Expr Ix := 0+l0*p3_5+l1*p3_4+l2*p3_3+l3*p3_2+l4*p3_1+l5*p3_0
def delta : Expr Ix := (h6*q3-q2*h7)*j5+(q2*j3-j2*q3)*h9+(j2*h7-h6*j3)*q5

theorem p1_9_eq : p1_9=atPow entries 1 9 := rfl
theorem p1_8_eq : p1_8=atPow entries 1 8 := rfl
theorem p1_7_eq : p1_7=atPow entries 1 7 := rfl
theorem p1_6_eq : p1_6=atPow entries 1 6 := rfl
theorem p1_5_eq : p1_5=atPow entries 1 5 := rfl
theorem p1_4_eq : p1_4=atPow entries 1 4 := rfl
theorem p1_3_eq : p1_3=atPow entries 1 3 := rfl
theorem p1_2_eq : p1_2=atPow entries 1 2 := rfl
theorem p2_9_eq : p2_9=atPow entries 2 9 := by
  rw [p2_9,p1_9_eq,p1_8_eq,p1_7_eq,p1_6_eq,p1_5_eq,p1_4_eq,p1_3_eq,p1_2_eq]
  rfl
theorem p1_1_eq : p1_1=atPow entries 1 1 := rfl
theorem p2_8_eq : p2_8=atPow entries 2 8 := by
  rw [p2_8,p1_8_eq,p1_7_eq,p1_6_eq,p1_5_eq,p1_4_eq,p1_3_eq,p1_2_eq,p1_1_eq]
  rfl
theorem p1_0_eq : p1_0=atPow entries 1 0 := rfl
theorem p2_7_eq : p2_7=atPow entries 2 7 := by
  rw [p2_7,p1_7_eq,p1_6_eq,p1_5_eq,p1_4_eq,p1_3_eq,p1_2_eq,p1_1_eq,p1_0_eq]
  rfl
theorem p2_6_eq : p2_6=atPow entries 2 6 := by
  rw [p2_6,p1_6_eq,p1_5_eq,p1_4_eq,p1_3_eq,p1_2_eq,p1_1_eq,p1_0_eq]
  rfl
theorem p2_5_eq : p2_5=atPow entries 2 5 := by
  rw [p2_5,p1_5_eq,p1_4_eq,p1_3_eq,p1_2_eq,p1_1_eq,p1_0_eq]
  rfl
theorem p2_4_eq : p2_4=atPow entries 2 4 := by
  rw [p2_4,p1_4_eq,p1_3_eq,p1_2_eq,p1_1_eq,p1_0_eq]
  rfl
theorem p2_3_eq : p2_3=atPow entries 2 3 := by
  rw [p2_3,p1_3_eq,p1_2_eq,p1_1_eq,p1_0_eq]
  rfl
theorem p2_2_eq : p2_2=atPow entries 2 2 := by
  rw [p2_2,p1_2_eq,p1_1_eq,p1_0_eq]
  rfl
theorem p3_9_eq : p3_9=atPow entries 3 9 := by
  rw [p3_9,p2_9_eq,p2_8_eq,p2_7_eq,p2_6_eq,p2_5_eq,p2_4_eq,p2_3_eq,p2_2_eq]
  rfl
theorem p2_1_eq : p2_1=atPow entries 2 1 := by
  rw [p2_1,p1_1_eq,p1_0_eq]
  rfl
theorem p3_8_eq : p3_8=atPow entries 3 8 := by
  rw [p3_8,p2_8_eq,p2_7_eq,p2_6_eq,p2_5_eq,p2_4_eq,p2_3_eq,p2_2_eq,p2_1_eq]
  rfl
theorem p2_0_eq : p2_0=atPow entries 2 0 := by
  rw [p2_0,p1_0_eq]
  rfl
theorem p3_7_eq : p3_7=atPow entries 3 7 := by
  rw [p3_7,p2_7_eq,p2_6_eq,p2_5_eq,p2_4_eq,p2_3_eq,p2_2_eq,p2_1_eq,p2_0_eq]
  rfl
theorem p3_6_eq : p3_6=atPow entries 3 6 := by
  rw [p3_6,p2_6_eq,p2_5_eq,p2_4_eq,p2_3_eq,p2_2_eq,p2_1_eq,p2_0_eq]
  rfl
theorem p3_5_eq : p3_5=atPow entries 3 5 := by
  rw [p3_5,p2_5_eq,p2_4_eq,p2_3_eq,p2_2_eq,p2_1_eq,p2_0_eq]
  rfl
theorem p3_4_eq : p3_4=atPow entries 3 4 := by
  rw [p3_4,p2_4_eq,p2_3_eq,p2_2_eq,p2_1_eq,p2_0_eq]
  rfl
theorem p3_3_eq : p3_3=atPow entries 3 3 := by
  rw [p3_3,p2_3_eq,p2_2_eq,p2_1_eq,p2_0_eq]
  rfl
theorem p3_2_eq : p3_2=atPow entries 3 2 := by
  rw [p3_2,p2_2_eq,p2_1_eq,p2_0_eq]
  rfl
theorem p4_9_eq : p4_9=atPow entries 4 9 := by
  rw [p4_9,p3_9_eq,p3_8_eq,p3_7_eq,p3_6_eq,p3_5_eq,p3_4_eq,p3_3_eq,p3_2_eq]
  rfl
theorem p3_1_eq : p3_1=atPow entries 3 1 := by
  rw [p3_1,p2_1_eq,p2_0_eq]
  rfl
theorem p4_8_eq : p4_8=atPow entries 4 8 := by
  rw [p4_8,p3_8_eq,p3_7_eq,p3_6_eq,p3_5_eq,p3_4_eq,p3_3_eq,p3_2_eq,p3_1_eq]
  rfl
theorem p3_0_eq : p3_0=atPow entries 3 0 := by
  rw [p3_0,p2_0_eq]
  rfl
theorem p4_7_eq : p4_7=atPow entries 4 7 := by
  rw [p4_7,p3_7_eq,p3_6_eq,p3_5_eq,p3_4_eq,p3_3_eq,p3_2_eq,p3_1_eq,p3_0_eq]
  rfl
theorem p4_6_eq : p4_6=atPow entries 4 6 := by
  rw [p4_6,p3_6_eq,p3_5_eq,p3_4_eq,p3_3_eq,p3_2_eq,p3_1_eq,p3_0_eq]
  rfl
theorem p4_5_eq : p4_5=atPow entries 4 5 := by
  rw [p4_5,p3_5_eq,p3_4_eq,p3_3_eq,p3_2_eq,p3_1_eq,p3_0_eq]
  rfl
theorem p4_4_eq : p4_4=atPow entries 4 4 := by
  rw [p4_4,p3_4_eq,p3_3_eq,p3_2_eq,p3_1_eq,p3_0_eq]
  rfl
theorem p4_3_eq : p4_3=atPow entries 4 3 := by
  rw [p4_3,p3_3_eq,p3_2_eq,p3_1_eq,p3_0_eq]
  rfl
theorem p4_2_eq : p4_2=atPow entries 4 2 := by
  rw [p4_2,p3_2_eq,p3_1_eq,p3_0_eq]
  rfl
theorem p5_9_eq : p5_9=atPow entries 5 9 := by
  rw [p5_9,p4_9_eq,p4_8_eq,p4_7_eq,p4_6_eq,p4_5_eq,p4_4_eq,p4_3_eq,p4_2_eq]
  rfl
theorem p4_1_eq : p4_1=atPow entries 4 1 := by
  rw [p4_1,p3_1_eq,p3_0_eq]
  rfl
theorem p5_8_eq : p5_8=atPow entries 5 8 := by
  rw [p5_8,p4_8_eq,p4_7_eq,p4_6_eq,p4_5_eq,p4_4_eq,p4_3_eq,p4_2_eq,p4_1_eq]
  rfl
theorem p4_0_eq : p4_0=atPow entries 4 0 := by
  rw [p4_0,p3_0_eq]
  rfl
theorem p5_7_eq : p5_7=atPow entries 5 7 := by
  rw [p5_7,p4_7_eq,p4_6_eq,p4_5_eq,p4_4_eq,p4_3_eq,p4_2_eq,p4_1_eq,p4_0_eq]
  rfl
theorem p5_6_eq : p5_6=atPow entries 5 6 := by
  rw [p5_6,p4_6_eq,p4_5_eq,p4_4_eq,p4_3_eq,p4_2_eq,p4_1_eq,p4_0_eq]
  rfl
theorem p5_5_eq : p5_5=atPow entries 5 5 := by
  rw [p5_5,p4_5_eq,p4_4_eq,p4_3_eq,p4_2_eq,p4_1_eq,p4_0_eq]
  rfl
theorem p5_4_eq : p5_4=atPow entries 5 4 := by
  rw [p5_4,p4_4_eq,p4_3_eq,p4_2_eq,p4_1_eq,p4_0_eq]
  rfl
theorem p5_3_eq : p5_3=atPow entries 5 3 := by
  rw [p5_3,p4_3_eq,p4_2_eq,p4_1_eq,p4_0_eq]
  rfl
theorem p5_2_eq : p5_2=atPow entries 5 2 := by
  rw [p5_2,p4_2_eq,p4_1_eq,p4_0_eq]
  rfl
theorem p6_9_eq : p6_9=atPow entries 6 9 := by
  rw [p6_9,p5_9_eq,p5_8_eq,p5_7_eq,p5_6_eq,p5_5_eq,p5_4_eq,p5_3_eq,p5_2_eq]
  rfl
theorem p5_1_eq : p5_1=atPow entries 5 1 := by
  rw [p5_1,p4_1_eq,p4_0_eq]
  rfl
theorem p6_8_eq : p6_8=atPow entries 6 8 := by
  rw [p6_8,p5_8_eq,p5_7_eq,p5_6_eq,p5_5_eq,p5_4_eq,p5_3_eq,p5_2_eq,p5_1_eq]
  rfl
theorem p5_0_eq : p5_0=atPow entries 5 0 := by
  rw [p5_0,p4_0_eq]
  rfl
theorem p6_7_eq : p6_7=atPow entries 6 7 := by
  rw [p6_7,p5_7_eq,p5_6_eq,p5_5_eq,p5_4_eq,p5_3_eq,p5_2_eq,p5_1_eq,p5_0_eq]
  rfl
theorem p6_6_eq : p6_6=atPow entries 6 6 := by
  rw [p6_6,p5_6_eq,p5_5_eq,p5_4_eq,p5_3_eq,p5_2_eq,p5_1_eq,p5_0_eq]
  rfl
theorem p6_5_eq : p6_5=atPow entries 6 5 := by
  rw [p6_5,p5_5_eq,p5_4_eq,p5_3_eq,p5_2_eq,p5_1_eq,p5_0_eq]
  rfl
theorem p6_4_eq : p6_4=atPow entries 6 4 := by
  rw [p6_4,p5_4_eq,p5_3_eq,p5_2_eq,p5_1_eq,p5_0_eq]
  rfl
theorem p6_3_eq : p6_3=atPow entries 6 3 := by
  rw [p6_3,p5_3_eq,p5_2_eq,p5_1_eq,p5_0_eq]
  rfl
theorem p6_2_eq : p6_2=atPow entries 6 2 := by
  rw [p6_2,p5_2_eq,p5_1_eq,p5_0_eq]
  rfl
theorem p7_9_eq : p7_9=atPow entries 7 9 := by
  rw [p7_9,p6_9_eq,p6_8_eq,p6_7_eq,p6_6_eq,p6_5_eq,p6_4_eq,p6_3_eq,p6_2_eq]
  rfl
theorem p6_1_eq : p6_1=atPow entries 6 1 := by
  rw [p6_1,p5_1_eq,p5_0_eq]
  rfl
theorem p7_8_eq : p7_8=atPow entries 7 8 := by
  rw [p7_8,p6_8_eq,p6_7_eq,p6_6_eq,p6_5_eq,p6_4_eq,p6_3_eq,p6_2_eq,p6_1_eq]
  rfl
theorem p6_0_eq : p6_0=atPow entries 6 0 := by
  rw [p6_0,p5_0_eq]
  rfl
theorem p7_7_eq : p7_7=atPow entries 7 7 := by
  rw [p7_7,p6_7_eq,p6_6_eq,p6_5_eq,p6_4_eq,p6_3_eq,p6_2_eq,p6_1_eq,p6_0_eq]
  rfl
theorem p7_6_eq : p7_6=atPow entries 7 6 := by
  rw [p7_6,p6_6_eq,p6_5_eq,p6_4_eq,p6_3_eq,p6_2_eq,p6_1_eq,p6_0_eq]
  rfl
theorem p7_5_eq : p7_5=atPow entries 7 5 := by
  rw [p7_5,p6_5_eq,p6_4_eq,p6_3_eq,p6_2_eq,p6_1_eq,p6_0_eq]
  rfl
theorem p7_4_eq : p7_4=atPow entries 7 4 := by
  rw [p7_4,p6_4_eq,p6_3_eq,p6_2_eq,p6_1_eq,p6_0_eq]
  rfl
theorem p7_3_eq : p7_3=atPow entries 7 3 := by
  rw [p7_3,p6_3_eq,p6_2_eq,p6_1_eq,p6_0_eq]
  rfl
theorem p7_2_eq : p7_2=atPow entries 7 2 := by
  rw [p7_2,p6_2_eq,p6_1_eq,p6_0_eq]
  rfl
theorem p8_9_eq : p8_9=atPow entries 8 9 := by
  rw [p8_9,p7_9_eq,p7_8_eq,p7_7_eq,p7_6_eq,p7_5_eq,p7_4_eq,p7_3_eq,p7_2_eq]
  rfl
theorem p7_1_eq : p7_1=atPow entries 7 1 := by
  rw [p7_1,p6_1_eq,p6_0_eq]
  rfl
theorem p8_8_eq : p8_8=atPow entries 8 8 := by
  rw [p8_8,p7_8_eq,p7_7_eq,p7_6_eq,p7_5_eq,p7_4_eq,p7_3_eq,p7_2_eq,p7_1_eq]
  rfl
theorem p7_0_eq : p7_0=atPow entries 7 0 := by
  rw [p7_0,p6_0_eq]
  rfl
theorem p8_7_eq : p8_7=atPow entries 8 7 := by
  rw [p8_7,p7_7_eq,p7_6_eq,p7_5_eq,p7_4_eq,p7_3_eq,p7_2_eq,p7_1_eq,p7_0_eq]
  rfl
theorem p8_6_eq : p8_6=atPow entries 8 6 := by
  rw [p8_6,p7_6_eq,p7_5_eq,p7_4_eq,p7_3_eq,p7_2_eq,p7_1_eq,p7_0_eq]
  rfl
theorem p8_5_eq : p8_5=atPow entries 8 5 := by
  rw [p8_5,p7_5_eq,p7_4_eq,p7_3_eq,p7_2_eq,p7_1_eq,p7_0_eq]
  rfl
theorem p8_4_eq : p8_4=atPow entries 8 4 := by
  rw [p8_4,p7_4_eq,p7_3_eq,p7_2_eq,p7_1_eq,p7_0_eq]
  rfl
theorem p8_3_eq : p8_3=atPow entries 8 3 := by
  rw [p8_3,p7_3_eq,p7_2_eq,p7_1_eq,p7_0_eq]
  rfl
theorem p8_2_eq : p8_2=atPow entries 8 2 := by
  rw [p8_2,p7_2_eq,p7_1_eq,p7_0_eq]
  rfl
theorem p9_9_eq : p9_9=atPow entries 9 9 := by
  rw [p9_9,p8_9_eq,p8_8_eq,p8_7_eq,p8_6_eq,p8_5_eq,p8_4_eq,p8_3_eq,p8_2_eq]
  rfl
theorem p8_1_eq : p8_1=atPow entries 8 1 := by
  rw [p8_1,p7_1_eq,p7_0_eq]
  rfl
theorem p9_8_eq : p9_8=atPow entries 9 8 := by
  rw [p9_8,p8_8_eq,p8_7_eq,p8_6_eq,p8_5_eq,p8_4_eq,p8_3_eq,p8_2_eq,p8_1_eq]
  rfl
theorem p8_0_eq : p8_0=atPow entries 8 0 := by
  rw [p8_0,p7_0_eq]
  rfl
theorem p9_7_eq : p9_7=atPow entries 9 7 := by
  rw [p9_7,p8_7_eq,p8_6_eq,p8_5_eq,p8_4_eq,p8_3_eq,p8_2_eq,p8_1_eq,p8_0_eq]
  rfl
theorem p9_6_eq : p9_6=atPow entries 9 6 := by
  rw [p9_6,p8_6_eq,p8_5_eq,p8_4_eq,p8_3_eq,p8_2_eq,p8_1_eq,p8_0_eq]
  rfl
theorem p9_5_eq : p9_5=atPow entries 9 5 := by
  rw [p9_5,p8_5_eq,p8_4_eq,p8_3_eq,p8_2_eq,p8_1_eq,p8_0_eq]
  rfl
theorem p9_4_eq : p9_4=atPow entries 9 4 := by
  rw [p9_4,p8_4_eq,p8_3_eq,p8_2_eq,p8_1_eq,p8_0_eq]
  rfl
theorem p9_3_eq : p9_3=atPow entries 9 3 := by
  rw [p9_3,p8_3_eq,p8_2_eq,p8_1_eq,p8_0_eq]
  rfl
theorem p9_2_eq : p9_2=atPow entries 9 2 := by
  rw [p9_2,p8_2_eq,p8_1_eq,p8_0_eq]
  rfl
theorem p10_9_eq : p10_9=atPow entries 10 9 := by
  rw [p10_9,p9_9_eq,p9_8_eq,p9_7_eq,p9_6_eq,p9_5_eq,p9_4_eq,p9_3_eq,p9_2_eq]
  rfl
theorem p1_17_eq : p1_17=atPow entries 1 17 := rfl
theorem p1_16_eq : p1_16=atPow entries 1 16 := rfl
theorem p1_15_eq : p1_15=atPow entries 1 15 := rfl
theorem p1_14_eq : p1_14=atPow entries 1 14 := rfl
theorem p1_13_eq : p1_13=atPow entries 1 13 := rfl
theorem p1_12_eq : p1_12=atPow entries 1 12 := rfl
theorem p1_11_eq : p1_11=atPow entries 1 11 := rfl
theorem p1_10_eq : p1_10=atPow entries 1 10 := rfl
theorem p2_17_eq : p2_17=atPow entries 2 17 := by
  rw [p2_17,p1_17_eq,p1_16_eq,p1_15_eq,p1_14_eq,p1_13_eq,p1_12_eq,p1_11_eq,p1_10_eq]
  rfl
theorem p2_16_eq : p2_16=atPow entries 2 16 := by
  rw [p2_16,p1_16_eq,p1_15_eq,p1_14_eq,p1_13_eq,p1_12_eq,p1_11_eq,p1_10_eq,p1_9_eq]
  rfl
theorem p2_15_eq : p2_15=atPow entries 2 15 := by
  rw [p2_15,p1_15_eq,p1_14_eq,p1_13_eq,p1_12_eq,p1_11_eq,p1_10_eq,p1_9_eq,p1_8_eq]
  rfl
theorem p2_14_eq : p2_14=atPow entries 2 14 := by
  rw [p2_14,p1_14_eq,p1_13_eq,p1_12_eq,p1_11_eq,p1_10_eq,p1_9_eq,p1_8_eq,p1_7_eq]
  rfl
theorem p2_13_eq : p2_13=atPow entries 2 13 := by
  rw [p2_13,p1_13_eq,p1_12_eq,p1_11_eq,p1_10_eq,p1_9_eq,p1_8_eq,p1_7_eq,p1_6_eq]
  rfl
theorem p2_12_eq : p2_12=atPow entries 2 12 := by
  rw [p2_12,p1_12_eq,p1_11_eq,p1_10_eq,p1_9_eq,p1_8_eq,p1_7_eq,p1_6_eq,p1_5_eq]
  rfl
theorem p2_11_eq : p2_11=atPow entries 2 11 := by
  rw [p2_11,p1_11_eq,p1_10_eq,p1_9_eq,p1_8_eq,p1_7_eq,p1_6_eq,p1_5_eq,p1_4_eq]
  rfl
theorem p2_10_eq : p2_10=atPow entries 2 10 := by
  rw [p2_10,p1_10_eq,p1_9_eq,p1_8_eq,p1_7_eq,p1_6_eq,p1_5_eq,p1_4_eq,p1_3_eq]
  rfl
theorem p3_17_eq : p3_17=atPow entries 3 17 := by
  rw [p3_17,p2_17_eq,p2_16_eq,p2_15_eq,p2_14_eq,p2_13_eq,p2_12_eq,p2_11_eq,p2_10_eq]
  rfl
theorem p3_16_eq : p3_16=atPow entries 3 16 := by
  rw [p3_16,p2_16_eq,p2_15_eq,p2_14_eq,p2_13_eq,p2_12_eq,p2_11_eq,p2_10_eq,p2_9_eq]
  rfl
theorem p3_15_eq : p3_15=atPow entries 3 15 := by
  rw [p3_15,p2_15_eq,p2_14_eq,p2_13_eq,p2_12_eq,p2_11_eq,p2_10_eq,p2_9_eq,p2_8_eq]
  rfl
theorem p3_14_eq : p3_14=atPow entries 3 14 := by
  rw [p3_14,p2_14_eq,p2_13_eq,p2_12_eq,p2_11_eq,p2_10_eq,p2_9_eq,p2_8_eq,p2_7_eq]
  rfl
theorem p3_13_eq : p3_13=atPow entries 3 13 := by
  rw [p3_13,p2_13_eq,p2_12_eq,p2_11_eq,p2_10_eq,p2_9_eq,p2_8_eq,p2_7_eq,p2_6_eq]
  rfl
theorem p3_12_eq : p3_12=atPow entries 3 12 := by
  rw [p3_12,p2_12_eq,p2_11_eq,p2_10_eq,p2_9_eq,p2_8_eq,p2_7_eq,p2_6_eq,p2_5_eq]
  rfl
theorem p3_11_eq : p3_11=atPow entries 3 11 := by
  rw [p3_11,p2_11_eq,p2_10_eq,p2_9_eq,p2_8_eq,p2_7_eq,p2_6_eq,p2_5_eq,p2_4_eq]
  rfl
theorem p3_10_eq : p3_10=atPow entries 3 10 := by
  rw [p3_10,p2_10_eq,p2_9_eq,p2_8_eq,p2_7_eq,p2_6_eq,p2_5_eq,p2_4_eq,p2_3_eq]
  rfl
theorem p4_17_eq : p4_17=atPow entries 4 17 := by
  rw [p4_17,p3_17_eq,p3_16_eq,p3_15_eq,p3_14_eq,p3_13_eq,p3_12_eq,p3_11_eq,p3_10_eq]
  rfl
theorem p4_16_eq : p4_16=atPow entries 4 16 := by
  rw [p4_16,p3_16_eq,p3_15_eq,p3_14_eq,p3_13_eq,p3_12_eq,p3_11_eq,p3_10_eq,p3_9_eq]
  rfl
theorem p4_15_eq : p4_15=atPow entries 4 15 := by
  rw [p4_15,p3_15_eq,p3_14_eq,p3_13_eq,p3_12_eq,p3_11_eq,p3_10_eq,p3_9_eq,p3_8_eq]
  rfl
theorem p4_14_eq : p4_14=atPow entries 4 14 := by
  rw [p4_14,p3_14_eq,p3_13_eq,p3_12_eq,p3_11_eq,p3_10_eq,p3_9_eq,p3_8_eq,p3_7_eq]
  rfl
theorem p4_13_eq : p4_13=atPow entries 4 13 := by
  rw [p4_13,p3_13_eq,p3_12_eq,p3_11_eq,p3_10_eq,p3_9_eq,p3_8_eq,p3_7_eq,p3_6_eq]
  rfl
theorem p4_12_eq : p4_12=atPow entries 4 12 := by
  rw [p4_12,p3_12_eq,p3_11_eq,p3_10_eq,p3_9_eq,p3_8_eq,p3_7_eq,p3_6_eq,p3_5_eq]
  rfl
theorem p4_11_eq : p4_11=atPow entries 4 11 := by
  rw [p4_11,p3_11_eq,p3_10_eq,p3_9_eq,p3_8_eq,p3_7_eq,p3_6_eq,p3_5_eq,p3_4_eq]
  rfl
theorem p4_10_eq : p4_10=atPow entries 4 10 := by
  rw [p4_10,p3_10_eq,p3_9_eq,p3_8_eq,p3_7_eq,p3_6_eq,p3_5_eq,p3_4_eq,p3_3_eq]
  rfl
theorem p5_17_eq : p5_17=atPow entries 5 17 := by
  rw [p5_17,p4_17_eq,p4_16_eq,p4_15_eq,p4_14_eq,p4_13_eq,p4_12_eq,p4_11_eq,p4_10_eq]
  rfl
theorem p5_16_eq : p5_16=atPow entries 5 16 := by
  rw [p5_16,p4_16_eq,p4_15_eq,p4_14_eq,p4_13_eq,p4_12_eq,p4_11_eq,p4_10_eq,p4_9_eq]
  rfl
theorem p5_15_eq : p5_15=atPow entries 5 15 := by
  rw [p5_15,p4_15_eq,p4_14_eq,p4_13_eq,p4_12_eq,p4_11_eq,p4_10_eq,p4_9_eq,p4_8_eq]
  rfl
theorem p5_14_eq : p5_14=atPow entries 5 14 := by
  rw [p5_14,p4_14_eq,p4_13_eq,p4_12_eq,p4_11_eq,p4_10_eq,p4_9_eq,p4_8_eq,p4_7_eq]
  rfl
theorem p5_13_eq : p5_13=atPow entries 5 13 := by
  rw [p5_13,p4_13_eq,p4_12_eq,p4_11_eq,p4_10_eq,p4_9_eq,p4_8_eq,p4_7_eq,p4_6_eq]
  rfl
theorem p5_12_eq : p5_12=atPow entries 5 12 := by
  rw [p5_12,p4_12_eq,p4_11_eq,p4_10_eq,p4_9_eq,p4_8_eq,p4_7_eq,p4_6_eq,p4_5_eq]
  rfl
theorem p5_11_eq : p5_11=atPow entries 5 11 := by
  rw [p5_11,p4_11_eq,p4_10_eq,p4_9_eq,p4_8_eq,p4_7_eq,p4_6_eq,p4_5_eq,p4_4_eq]
  rfl
theorem p5_10_eq : p5_10=atPow entries 5 10 := by
  rw [p5_10,p4_10_eq,p4_9_eq,p4_8_eq,p4_7_eq,p4_6_eq,p4_5_eq,p4_4_eq,p4_3_eq]
  rfl
theorem p6_17_eq : p6_17=atPow entries 6 17 := by
  rw [p6_17,p5_17_eq,p5_16_eq,p5_15_eq,p5_14_eq,p5_13_eq,p5_12_eq,p5_11_eq,p5_10_eq]
  rfl
theorem p6_16_eq : p6_16=atPow entries 6 16 := by
  rw [p6_16,p5_16_eq,p5_15_eq,p5_14_eq,p5_13_eq,p5_12_eq,p5_11_eq,p5_10_eq,p5_9_eq]
  rfl
theorem p6_15_eq : p6_15=atPow entries 6 15 := by
  rw [p6_15,p5_15_eq,p5_14_eq,p5_13_eq,p5_12_eq,p5_11_eq,p5_10_eq,p5_9_eq,p5_8_eq]
  rfl
theorem p6_14_eq : p6_14=atPow entries 6 14 := by
  rw [p6_14,p5_14_eq,p5_13_eq,p5_12_eq,p5_11_eq,p5_10_eq,p5_9_eq,p5_8_eq,p5_7_eq]
  rfl
theorem p6_13_eq : p6_13=atPow entries 6 13 := by
  rw [p6_13,p5_13_eq,p5_12_eq,p5_11_eq,p5_10_eq,p5_9_eq,p5_8_eq,p5_7_eq,p5_6_eq]
  rfl
theorem p6_12_eq : p6_12=atPow entries 6 12 := by
  rw [p6_12,p5_12_eq,p5_11_eq,p5_10_eq,p5_9_eq,p5_8_eq,p5_7_eq,p5_6_eq,p5_5_eq]
  rfl
theorem p6_11_eq : p6_11=atPow entries 6 11 := by
  rw [p6_11,p5_11_eq,p5_10_eq,p5_9_eq,p5_8_eq,p5_7_eq,p5_6_eq,p5_5_eq,p5_4_eq]
  rfl
theorem p6_10_eq : p6_10=atPow entries 6 10 := by
  rw [p6_10,p5_10_eq,p5_9_eq,p5_8_eq,p5_7_eq,p5_6_eq,p5_5_eq,p5_4_eq,p5_3_eq]
  rfl
theorem p7_17_eq : p7_17=atPow entries 7 17 := by
  rw [p7_17,p6_17_eq,p6_16_eq,p6_15_eq,p6_14_eq,p6_13_eq,p6_12_eq,p6_11_eq,p6_10_eq]
  rfl
theorem p1_18_eq : p1_18=atPow entries 1 18 := rfl
theorem p2_18_eq : p2_18=atPow entries 2 18 := by
  rw [p2_18,p1_18_eq,p1_17_eq,p1_16_eq,p1_15_eq,p1_14_eq,p1_13_eq,p1_12_eq,p1_11_eq]
  rfl
theorem p3_18_eq : p3_18=atPow entries 3 18 := by
  rw [p3_18,p2_18_eq,p2_17_eq,p2_16_eq,p2_15_eq,p2_14_eq,p2_13_eq,p2_12_eq,p2_11_eq]
  rfl
theorem p4_18_eq : p4_18=atPow entries 4 18 := by
  rw [p4_18,p3_18_eq,p3_17_eq,p3_16_eq,p3_15_eq,p3_14_eq,p3_13_eq,p3_12_eq,p3_11_eq]
  rfl
theorem p5_18_eq : p5_18=atPow entries 5 18 := by
  rw [p5_18,p4_18_eq,p4_17_eq,p4_16_eq,p4_15_eq,p4_14_eq,p4_13_eq,p4_12_eq,p4_11_eq]
  rfl
theorem p6_18_eq : p6_18=atPow entries 6 18 := by
  rw [p6_18,p5_18_eq,p5_17_eq,p5_16_eq,p5_15_eq,p5_14_eq,p5_13_eq,p5_12_eq,p5_11_eq]
  rfl
theorem p7_18_eq : p7_18=atPow entries 7 18 := by
  rw [p7_18,p6_18_eq,p6_17_eq,p6_16_eq,p6_15_eq,p6_14_eq,p6_13_eq,p6_12_eq,p6_11_eq]
  rfl
theorem p7_16_eq : p7_16=atPow entries 7 16 := by
  rw [p7_16,p6_16_eq,p6_15_eq,p6_14_eq,p6_13_eq,p6_12_eq,p6_11_eq,p6_10_eq,p6_9_eq]
  rfl
theorem p7_15_eq : p7_15=atPow entries 7 15 := by
  rw [p7_15,p6_15_eq,p6_14_eq,p6_13_eq,p6_12_eq,p6_11_eq,p6_10_eq,p6_9_eq,p6_8_eq]
  rfl
theorem p7_14_eq : p7_14=atPow entries 7 14 := by
  rw [p7_14,p6_14_eq,p6_13_eq,p6_12_eq,p6_11_eq,p6_10_eq,p6_9_eq,p6_8_eq,p6_7_eq]
  rfl
theorem p7_13_eq : p7_13=atPow entries 7 13 := by
  rw [p7_13,p6_13_eq,p6_12_eq,p6_11_eq,p6_10_eq,p6_9_eq,p6_8_eq,p6_7_eq,p6_6_eq]
  rfl
theorem p7_12_eq : p7_12=atPow entries 7 12 := by
  rw [p7_12,p6_12_eq,p6_11_eq,p6_10_eq,p6_9_eq,p6_8_eq,p6_7_eq,p6_6_eq,p6_5_eq]
  rfl
theorem p7_11_eq : p7_11=atPow entries 7 11 := by
  rw [p7_11,p6_11_eq,p6_10_eq,p6_9_eq,p6_8_eq,p6_7_eq,p6_6_eq,p6_5_eq,p6_4_eq]
  rfl
theorem p7_10_eq : p7_10=atPow entries 7 10 := by
  rw [p7_10,p6_10_eq,p6_9_eq,p6_8_eq,p6_7_eq,p6_6_eq,p6_5_eq,p6_4_eq,p6_3_eq]
  rfl
theorem g0_eq : g0=middle entries 0 := by
  rw [g0,p7_0_eq,p7_1_eq,p7_2_eq,p7_3_eq,p7_4_eq,p7_5_eq,p7_6_eq,p7_7_eq,p7_8_eq,p7_9_eq,p7_10_eq,p7_11_eq,p7_12_eq,p7_13_eq,p7_14_eq,p7_15_eq,p7_16_eq]
  rfl
theorem g1_eq : g1=middle entries 1 := by
  rw [g1,p7_0_eq,p7_1_eq,p7_2_eq,p7_3_eq,p7_4_eq,p7_5_eq,p7_6_eq,p7_7_eq,p7_8_eq,p7_9_eq,p7_10_eq,p7_11_eq,p7_12_eq,p7_13_eq,p7_14_eq,p7_15_eq,p7_16_eq]
  rfl
theorem g2_eq : g2=middle entries 2 := by
  rw [g2,p7_0_eq,p7_1_eq,p7_2_eq,p7_3_eq,p7_4_eq,p7_5_eq,p7_6_eq,p7_7_eq,p7_8_eq,p7_9_eq,p7_10_eq,p7_11_eq,p7_12_eq,p7_13_eq,p7_14_eq,p7_15_eq,p7_16_eq]
  rfl
theorem g3_eq : g3=middle entries 3 := by
  rw [g3,p7_0_eq,p7_1_eq,p7_2_eq,p7_3_eq,p7_4_eq,p7_5_eq,p7_6_eq,p7_7_eq,p7_8_eq,p7_9_eq,p7_10_eq,p7_11_eq,p7_12_eq,p7_13_eq,p7_14_eq,p7_15_eq,p7_16_eq]
  rfl
theorem g4_eq : g4=middle entries 4 := by
  rw [g4,p7_0_eq,p7_1_eq,p7_2_eq,p7_3_eq,p7_4_eq,p7_5_eq,p7_6_eq,p7_7_eq,p7_8_eq,p7_9_eq,p7_10_eq,p7_11_eq,p7_12_eq,p7_13_eq,p7_14_eq,p7_15_eq,p7_16_eq]
  rfl
theorem g5_eq : g5=middle entries 5 := by
  rw [g5,p7_0_eq,p7_1_eq,p7_2_eq,p7_3_eq,p7_4_eq,p7_5_eq,p7_6_eq,p7_7_eq,p7_8_eq,p7_9_eq,p7_10_eq,p7_11_eq,p7_12_eq,p7_13_eq,p7_14_eq,p7_15_eq,p7_16_eq]
  rfl
theorem g6_eq : g6=middle entries 6 := by
  rw [g6,p7_0_eq,p7_1_eq,p7_2_eq,p7_3_eq,p7_4_eq,p7_5_eq,p7_6_eq,p7_7_eq,p7_8_eq,p7_9_eq,p7_10_eq,p7_11_eq,p7_12_eq,p7_13_eq,p7_14_eq,p7_15_eq,p7_16_eq]
  rfl
theorem g7_eq : g7=middle entries 7 := by
  rw [g7,p7_0_eq,p7_1_eq,p7_2_eq,p7_3_eq,p7_4_eq,p7_5_eq,p7_6_eq,p7_7_eq,p7_8_eq,p7_9_eq,p7_10_eq,p7_11_eq,p7_12_eq,p7_13_eq,p7_14_eq,p7_15_eq,p7_16_eq]
  rfl
theorem g8_eq : g8=middle entries 8 := by
  rw [g8,p7_0_eq,p7_1_eq,p7_2_eq,p7_3_eq,p7_4_eq,p7_5_eq,p7_6_eq,p7_7_eq,p7_8_eq,p7_9_eq,p7_10_eq,p7_11_eq,p7_12_eq,p7_13_eq,p7_14_eq,p7_15_eq,p7_16_eq]
  rfl
theorem g9_eq : g9=middle entries 9 := by
  rw [g9,p7_0_eq,p7_1_eq,p7_2_eq,p7_3_eq,p7_4_eq,p7_5_eq,p7_6_eq,p7_7_eq,p7_8_eq,p7_9_eq,p7_10_eq,p7_11_eq,p7_12_eq,p7_13_eq,p7_14_eq,p7_15_eq,p7_16_eq]
  rfl
theorem h0_eq : h0=high entries 0 := by
  rw [h0,g0_eq,p3_0_eq]
  rfl
theorem h1_eq : h1=high entries 1 := by
  rw [h1,g0_eq,p3_1_eq,g1_eq,p3_0_eq]
  rfl
theorem h2_eq : h2=high entries 2 := by
  rw [h2,g0_eq,p3_2_eq,g1_eq,p3_1_eq,g2_eq,p3_0_eq]
  rfl
theorem h3_eq : h3=high entries 3 := by
  rw [h3,g0_eq,p3_3_eq,g1_eq,p3_2_eq,g2_eq,p3_1_eq,g3_eq,p3_0_eq]
  rfl
theorem h4_eq : h4=high entries 4 := by
  rw [h4,g0_eq,p3_4_eq,g1_eq,p3_3_eq,g2_eq,p3_2_eq,g3_eq,p3_1_eq,g4_eq,p3_0_eq]
  rfl
theorem h5_eq : h5=high entries 5 := by
  rw [h5,g0_eq,p3_5_eq,g1_eq,p3_4_eq,g2_eq,p3_3_eq,g3_eq,p3_2_eq,g4_eq,p3_1_eq,g5_eq,p3_0_eq]
  rfl
theorem h6_eq : h6=high entries 6 := by
  rw [h6,g0_eq,p3_6_eq,g1_eq,p3_5_eq,g2_eq,p3_4_eq,g3_eq,p3_3_eq,g4_eq,p3_2_eq,g5_eq,p3_1_eq,g6_eq,p3_0_eq]
  rfl
theorem h7_eq : h7=high entries 7 := by
  rw [h7,g0_eq,p3_7_eq,g1_eq,p3_6_eq,g2_eq,p3_5_eq,g3_eq,p3_4_eq,g4_eq,p3_3_eq,g5_eq,p3_2_eq,g6_eq,p3_1_eq,g7_eq,p3_0_eq]
  rfl
theorem h8_eq : h8=high entries 8 := by
  rw [h8,g0_eq,p3_8_eq,g1_eq,p3_7_eq,g2_eq,p3_6_eq,g3_eq,p3_5_eq,g4_eq,p3_4_eq,g5_eq,p3_3_eq,g6_eq,p3_2_eq,g7_eq,p3_1_eq,g8_eq,p3_0_eq]
  rfl
theorem h9_eq : h9=high entries 9 := by
  rw [h9,g0_eq,p3_9_eq,g1_eq,p3_8_eq,g2_eq,p3_7_eq,g3_eq,p3_6_eq,g4_eq,p3_5_eq,g5_eq,p3_4_eq,g6_eq,p3_3_eq,g7_eq,p3_2_eq,g8_eq,p3_1_eq,g9_eq,p3_0_eq]
  rfl
theorem l0_eq : l0=sqL entries 0 := by
  rw [l0,h0_eq]
  rfl
theorem l1_eq : l1=sqL entries 1 := by
  rw [l1,h0_eq,h1_eq]
  rfl
theorem l2_eq : l2=sqL entries 2 := by
  rw [l2,h0_eq,h1_eq,h2_eq]
  rfl
theorem l3_eq : l3=sqL entries 3 := by
  rw [l3,h0_eq,h1_eq,h2_eq,h3_eq]
  rfl
theorem l4_eq : l4=sqL entries 4 := by
  rw [l4,h0_eq,h1_eq,h2_eq,h3_eq]
  rfl
theorem l5_eq : l5=sqL entries 5 := by
  rw [l5,h0_eq,h1_eq,h2_eq,h3_eq]
  rfl
theorem p8_10_eq : p8_10=atPow entries 8 10 := by
  rw [p8_10,p7_10_eq,p7_9_eq,p7_8_eq,p7_7_eq,p7_6_eq,p7_5_eq,p7_4_eq,p7_3_eq]
  rfl
theorem p9_10_eq : p9_10=atPow entries 9 10 := by
  rw [p9_10,p8_10_eq,p8_9_eq,p8_8_eq,p8_7_eq,p8_6_eq,p8_5_eq,p8_4_eq,p8_3_eq]
  rfl
theorem p10_10_eq : p10_10=atPow entries 10 10 := by
  rw [p10_10,p9_10_eq,p9_9_eq,p9_8_eq,p9_7_eq,p9_6_eq,p9_5_eq,p9_4_eq,p9_3_eq]
  rfl
theorem j2_eq : j2=firstCol entries 2 := by rw [j2,p10_10_eq];rfl
theorem q2_eq : q2=thirdCol entries 2 := by
  rw [q2,l0_eq,p3_2_eq,l1_eq,p3_1_eq,l2_eq,p3_0_eq]
  rfl
theorem p8_11_eq : p8_11=atPow entries 8 11 := by
  rw [p8_11,p7_11_eq,p7_10_eq,p7_9_eq,p7_8_eq,p7_7_eq,p7_6_eq,p7_5_eq,p7_4_eq]
  rfl
theorem p9_11_eq : p9_11=atPow entries 9 11 := by
  rw [p9_11,p8_11_eq,p8_10_eq,p8_9_eq,p8_8_eq,p8_7_eq,p8_6_eq,p8_5_eq,p8_4_eq]
  rfl
theorem p10_11_eq : p10_11=atPow entries 10 11 := by
  rw [p10_11,p9_11_eq,p9_10_eq,p9_9_eq,p9_8_eq,p9_7_eq,p9_6_eq,p9_5_eq,p9_4_eq]
  rfl
theorem j3_eq : j3=firstCol entries 3 := by rw [j3,p10_11_eq];rfl
theorem q3_eq : q3=thirdCol entries 3 := by
  rw [q3,l0_eq,p3_3_eq,l1_eq,p3_2_eq,l2_eq,p3_1_eq,l3_eq,p3_0_eq]
  rfl
theorem p8_13_eq : p8_13=atPow entries 8 13 := by
  rw [p8_13,p7_13_eq,p7_12_eq,p7_11_eq,p7_10_eq,p7_9_eq,p7_8_eq,p7_7_eq,p7_6_eq]
  rfl
theorem p8_12_eq : p8_12=atPow entries 8 12 := by
  rw [p8_12,p7_12_eq,p7_11_eq,p7_10_eq,p7_9_eq,p7_8_eq,p7_7_eq,p7_6_eq,p7_5_eq]
  rfl
theorem p9_13_eq : p9_13=atPow entries 9 13 := by
  rw [p9_13,p8_13_eq,p8_12_eq,p8_11_eq,p8_10_eq,p8_9_eq,p8_8_eq,p8_7_eq,p8_6_eq]
  rfl
theorem p9_12_eq : p9_12=atPow entries 9 12 := by
  rw [p9_12,p8_12_eq,p8_11_eq,p8_10_eq,p8_9_eq,p8_8_eq,p8_7_eq,p8_6_eq,p8_5_eq]
  rfl
theorem p10_13_eq : p10_13=atPow entries 10 13 := by
  rw [p10_13,p9_13_eq,p9_12_eq,p9_11_eq,p9_10_eq,p9_9_eq,p9_8_eq,p9_7_eq,p9_6_eq]
  rfl
theorem j5_eq : j5=firstCol entries 5 := by rw [j5,p10_13_eq];rfl
theorem q5_eq : q5=thirdCol entries 5 := by
  rw [q5,l0_eq,p3_5_eq,l1_eq,p3_4_eq,l2_eq,p3_3_eq,l3_eq,p3_2_eq,l4_eq,p3_1_eq,l5_eq,p3_0_eq]
  rfl
theorem delta_eq : delta=determinant entries := by
  rw [delta,j2_eq,h6_eq,q2_eq,j3_eq,h7_eq,q3_eq,j5_eq,h9_eq,q5_eq]
  rfl
end MF01.Seven.Big
