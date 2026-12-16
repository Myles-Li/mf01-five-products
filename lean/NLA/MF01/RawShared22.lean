import NLA.MF01.Raw22

/-! Shared subexpressions with proofs by unfolding one recurrence level. -/
namespace MF01.Chart22
open Digits13 Digits13.Form
def q1_20 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q1_19 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q1_18 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q1_17 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q1_16 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q1_15 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q1_14 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q2_20 : Form := 0+den*q1_20+0*q1_19+X₁*den*q1_18+X₁*X₂*den*q1_17+X₁*X₃*den*q1_16+eForm*q1_15+fForm*q1_14
def q1_13 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q2_19 : Form := 0+den*q1_19+0*q1_18+X₁*den*q1_17+X₁*X₂*den*q1_16+X₁*X₃*den*q1_15+eForm*q1_14+fForm*q1_13
def q1_12 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q2_18 : Form := 0+den*q1_18+0*q1_17+X₁*den*q1_16+X₁*X₂*den*q1_15+X₁*X₃*den*q1_14+eForm*q1_13+fForm*q1_12
def q1_11 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q2_17 : Form := 0+den*q1_17+0*q1_16+X₁*den*q1_15+X₁*X₂*den*q1_14+X₁*X₃*den*q1_13+eForm*q1_12+fForm*q1_11
def q1_10 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q2_16 : Form := 0+den*q1_16+0*q1_15+X₁*den*q1_14+X₁*X₂*den*q1_13+X₁*X₃*den*q1_12+eForm*q1_11+fForm*q1_10
def q1_9 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q2_15 : Form := 0+den*q1_15+0*q1_14+X₁*den*q1_13+X₁*X₂*den*q1_12+X₁*X₃*den*q1_11+eForm*q1_10+fForm*q1_9
def q1_8 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q2_14 : Form := 0+den*q1_14+0*q1_13+X₁*den*q1_12+X₁*X₂*den*q1_11+X₁*X₃*den*q1_10+eForm*q1_9+fForm*q1_8
def q3_20 : Form := 0+den*q2_20+0*q2_19+X₁*den*q2_18+X₁*X₂*den*q2_17+X₁*X₃*den*q2_16+eForm*q2_15+fForm*q2_14
def q1_7 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*0
def q2_13 : Form := 0+den*q1_13+0*q1_12+X₁*den*q1_11+X₁*X₂*den*q1_10+X₁*X₃*den*q1_9+eForm*q1_8+fForm*q1_7
def q3_19 : Form := 0+den*q2_19+0*q2_18+X₁*den*q2_17+X₁*X₂*den*q2_16+X₁*X₃*den*q2_15+eForm*q2_14+fForm*q2_13
def q1_6 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*0+fForm*1
def q2_12 : Form := 0+den*q1_12+0*q1_11+X₁*den*q1_10+X₁*X₂*den*q1_9+X₁*X₃*den*q1_8+eForm*q1_7+fForm*q1_6
def q3_18 : Form := 0+den*q2_18+0*q2_17+X₁*den*q2_16+X₁*X₂*den*q2_15+X₁*X₃*den*q2_14+eForm*q2_13+fForm*q2_12
def q1_5 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*0+eForm*1
def q2_11 : Form := 0+den*q1_11+0*q1_10+X₁*den*q1_9+X₁*X₂*den*q1_8+X₁*X₃*den*q1_7+eForm*q1_6+fForm*q1_5
def q3_17 : Form := 0+den*q2_17+0*q2_16+X₁*den*q2_15+X₁*X₂*den*q2_14+X₁*X₃*den*q2_13+eForm*q2_12+fForm*q2_11
def q1_4 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*0+X₁*X₃*den*1
def q2_10 : Form := 0+den*q1_10+0*q1_9+X₁*den*q1_8+X₁*X₂*den*q1_7+X₁*X₃*den*q1_6+eForm*q1_5+fForm*q1_4
def q3_16 : Form := 0+den*q2_16+0*q2_15+X₁*den*q2_14+X₁*X₂*den*q2_13+X₁*X₃*den*q2_12+eForm*q2_11+fForm*q2_10
def q1_3 : Form := 0+den*0+0*0+X₁*den*0+X₁*X₂*den*1
def q2_9 : Form := 0+den*q1_9+0*q1_8+X₁*den*q1_7+X₁*X₂*den*q1_6+X₁*X₃*den*q1_5+eForm*q1_4+fForm*q1_3
def q3_15 : Form := 0+den*q2_15+0*q2_14+X₁*den*q2_13+X₁*X₂*den*q2_12+X₁*X₃*den*q2_11+eForm*q2_10+fForm*q2_9
def q1_2 : Form := 0+den*0+0*0+X₁*den*1
def q2_8 : Form := 0+den*q1_8+0*q1_7+X₁*den*q1_6+X₁*X₂*den*q1_5+X₁*X₃*den*q1_4+eForm*q1_3+fForm*q1_2
def q3_14 : Form := 0+den*q2_14+0*q2_13+X₁*den*q2_12+X₁*X₂*den*q2_11+X₁*X₃*den*q2_10+eForm*q2_9+fForm*q2_8
def q4_20 : Form := 0+den*q3_20+0*q3_19+X₁*den*q3_18+X₁*X₂*den*q3_17+X₁*X₃*den*q3_16+eForm*q3_15+fForm*q3_14
def q1_1 : Form := 0+den*0+0*1
def q2_7 : Form := 0+den*q1_7+0*q1_6+X₁*den*q1_5+X₁*X₂*den*q1_4+X₁*X₃*den*q1_3+eForm*q1_2+fForm*q1_1
def q3_13 : Form := 0+den*q2_13+0*q2_12+X₁*den*q2_11+X₁*X₂*den*q2_10+X₁*X₃*den*q2_9+eForm*q2_8+fForm*q2_7
def q4_19 : Form := 0+den*q3_19+0*q3_18+X₁*den*q3_17+X₁*X₂*den*q3_16+X₁*X₃*den*q3_15+eForm*q3_14+fForm*q3_13
def q1_0 : Form := 0+den*1
def q2_6 : Form := 0+den*q1_6+0*q1_5+X₁*den*q1_4+X₁*X₂*den*q1_3+X₁*X₃*den*q1_2+eForm*q1_1+fForm*q1_0
def q3_12 : Form := 0+den*q2_12+0*q2_11+X₁*den*q2_10+X₁*X₂*den*q2_9+X₁*X₃*den*q2_8+eForm*q2_7+fForm*q2_6
def q4_18 : Form := 0+den*q3_18+0*q3_17+X₁*den*q3_16+X₁*X₂*den*q3_15+X₁*X₃*den*q3_14+eForm*q3_13+fForm*q3_12
def q2_5 : Form := 0+den*q1_5+0*q1_4+X₁*den*q1_3+X₁*X₂*den*q1_2+X₁*X₃*den*q1_1+eForm*q1_0
def q3_11 : Form := 0+den*q2_11+0*q2_10+X₁*den*q2_9+X₁*X₂*den*q2_8+X₁*X₃*den*q2_7+eForm*q2_6+fForm*q2_5
def q4_17 : Form := 0+den*q3_17+0*q3_16+X₁*den*q3_15+X₁*X₂*den*q3_14+X₁*X₃*den*q3_13+eForm*q3_12+fForm*q3_11
def q2_4 : Form := 0+den*q1_4+0*q1_3+X₁*den*q1_2+X₁*X₂*den*q1_1+X₁*X₃*den*q1_0
def q3_10 : Form := 0+den*q2_10+0*q2_9+X₁*den*q2_8+X₁*X₂*den*q2_7+X₁*X₃*den*q2_6+eForm*q2_5+fForm*q2_4
def q4_16 : Form := 0+den*q3_16+0*q3_15+X₁*den*q3_14+X₁*X₂*den*q3_13+X₁*X₃*den*q3_12+eForm*q3_11+fForm*q3_10
def q2_3 : Form := 0+den*q1_3+0*q1_2+X₁*den*q1_1+X₁*X₂*den*q1_0
def q3_9 : Form := 0+den*q2_9+0*q2_8+X₁*den*q2_7+X₁*X₂*den*q2_6+X₁*X₃*den*q2_5+eForm*q2_4+fForm*q2_3
def q4_15 : Form := 0+den*q3_15+0*q3_14+X₁*den*q3_13+X₁*X₂*den*q3_12+X₁*X₃*den*q3_11+eForm*q3_10+fForm*q3_9
def q2_2 : Form := 0+den*q1_2+0*q1_1+X₁*den*q1_0
def q3_8 : Form := 0+den*q2_8+0*q2_7+X₁*den*q2_6+X₁*X₂*den*q2_5+X₁*X₃*den*q2_4+eForm*q2_3+fForm*q2_2
def q4_14 : Form := 0+den*q3_14+0*q3_13+X₁*den*q3_12+X₁*X₂*den*q3_11+X₁*X₃*den*q3_10+eForm*q3_9+fForm*q3_8
def q5_20 : Form := 0+den*q4_20+0*q4_19+X₁*den*q4_18+X₁*X₂*den*q4_17+X₁*X₃*den*q4_16+eForm*q4_15+fForm*q4_14
def q2_1 : Form := 0+den*q1_1+0*q1_0
def q3_7 : Form := 0+den*q2_7+0*q2_6+X₁*den*q2_5+X₁*X₂*den*q2_4+X₁*X₃*den*q2_3+eForm*q2_2+fForm*q2_1
def q4_13 : Form := 0+den*q3_13+0*q3_12+X₁*den*q3_11+X₁*X₂*den*q3_10+X₁*X₃*den*q3_9+eForm*q3_8+fForm*q3_7
def q5_19 : Form := 0+den*q4_19+0*q4_18+X₁*den*q4_17+X₁*X₂*den*q4_16+X₁*X₃*den*q4_15+eForm*q4_14+fForm*q4_13
def q2_0 : Form := 0+den*q1_0
def q3_6 : Form := 0+den*q2_6+0*q2_5+X₁*den*q2_4+X₁*X₂*den*q2_3+X₁*X₃*den*q2_2+eForm*q2_1+fForm*q2_0
def q4_12 : Form := 0+den*q3_12+0*q3_11+X₁*den*q3_10+X₁*X₂*den*q3_9+X₁*X₃*den*q3_8+eForm*q3_7+fForm*q3_6
def q5_18 : Form := 0+den*q4_18+0*q4_17+X₁*den*q4_16+X₁*X₂*den*q4_15+X₁*X₃*den*q4_14+eForm*q4_13+fForm*q4_12
def pf0 : Form := 6*q5_20+7*q5_19+X₁*q5_18
def q3_5 : Form := 0+den*q2_5+0*q2_4+X₁*den*q2_3+X₁*X₂*den*q2_2+X₁*X₃*den*q2_1+eForm*q2_0
def q4_11 : Form := 0+den*q3_11+0*q3_10+X₁*den*q3_9+X₁*X₂*den*q3_8+X₁*X₃*den*q3_7+eForm*q3_6+fForm*q3_5
def q5_17 : Form := 0+den*q4_17+0*q4_16+X₁*den*q4_15+X₁*X₂*den*q4_14+X₁*X₃*den*q4_13+eForm*q4_12+fForm*q4_11
def q3_4 : Form := 0+den*q2_4+0*q2_3+X₁*den*q2_2+X₁*X₂*den*q2_1+X₁*X₃*den*q2_0
def q4_10 : Form := 0+den*q3_10+0*q3_9+X₁*den*q3_8+X₁*X₂*den*q3_7+X₁*X₃*den*q3_6+eForm*q3_5+fForm*q3_4
def q5_16 : Form := 0+den*q4_16+0*q4_15+X₁*den*q4_14+X₁*X₂*den*q4_13+X₁*X₃*den*q4_12+eForm*q4_11+fForm*q4_10
def q3_3 : Form := 0+den*q2_3+0*q2_2+X₁*den*q2_1+X₁*X₂*den*q2_0
def q4_9 : Form := 0+den*q3_9+0*q3_8+X₁*den*q3_7+X₁*X₂*den*q3_6+X₁*X₃*den*q3_5+eForm*q3_4+fForm*q3_3
def q5_15 : Form := 0+den*q4_15+0*q4_14+X₁*den*q4_13+X₁*X₂*den*q4_12+X₁*X₃*den*q4_11+eForm*q4_10+fForm*q4_9
def q3_2 : Form := 0+den*q2_2+0*q2_1+X₁*den*q2_0
def q4_8 : Form := 0+den*q3_8+0*q3_7+X₁*den*q3_6+X₁*X₂*den*q3_5+X₁*X₃*den*q3_4+eForm*q3_3+fForm*q3_2
def q5_14 : Form := 0+den*q4_14+0*q4_13+X₁*den*q4_12+X₁*X₂*den*q4_11+X₁*X₃*den*q4_10+eForm*q4_9+fForm*q4_8
def q3_1 : Form := 0+den*q2_1+0*q2_0
def q4_7 : Form := 0+den*q3_7+0*q3_6+X₁*den*q3_5+X₁*X₂*den*q3_4+X₁*X₃*den*q3_3+eForm*q3_2+fForm*q3_1
def q5_13 : Form := 0+den*q4_13+0*q4_12+X₁*den*q4_11+X₁*X₂*den*q4_10+X₁*X₃*den*q4_9+eForm*q4_8+fForm*q4_7
def q3_0 : Form := 0+den*q2_0
def q4_6 : Form := 0+den*q3_6+0*q3_5+X₁*den*q3_4+X₁*X₂*den*q3_3+X₁*X₃*den*q3_2+eForm*q3_1+fForm*q3_0
def q5_12 : Form := 0+den*q4_12+0*q4_11+X₁*den*q4_10+X₁*X₂*den*q4_9+X₁*X₃*den*q4_8+eForm*q4_7+fForm*q4_6
def q4_5 : Form := 0+den*q3_5+0*q3_4+X₁*den*q3_3+X₁*X₂*den*q3_2+X₁*X₃*den*q3_1+eForm*q3_0
def q5_11 : Form := 0+den*q4_11+0*q4_10+X₁*den*q4_9+X₁*X₂*den*q4_8+X₁*X₃*den*q4_7+eForm*q4_6+fForm*q4_5
def q6_17 : Form := 0+den*q5_17+0*q5_16+X₁*den*q5_15+X₁*X₂*den*q5_14+X₁*X₃*den*q5_13+eForm*q5_12+fForm*q5_11
def q4_4 : Form := 0+den*q3_4+0*q3_3+X₁*den*q3_2+X₁*X₂*den*q3_1+X₁*X₃*den*q3_0
def q5_10 : Form := 0+den*q4_10+0*q4_9+X₁*den*q4_8+X₁*X₂*den*q4_7+X₁*X₃*den*q4_6+eForm*q4_5+fForm*q4_4
def q6_16 : Form := 0+den*q5_16+0*q5_15+X₁*den*q5_14+X₁*X₂*den*q5_13+X₁*X₃*den*q5_12+eForm*q5_11+fForm*q5_10
def q4_3 : Form := 0+den*q3_3+0*q3_2+X₁*den*q3_1+X₁*X₂*den*q3_0
def q5_9 : Form := 0+den*q4_9+0*q4_8+X₁*den*q4_7+X₁*X₂*den*q4_6+X₁*X₃*den*q4_5+eForm*q4_4+fForm*q4_3
def q6_15 : Form := 0+den*q5_15+0*q5_14+X₁*den*q5_13+X₁*X₂*den*q5_12+X₁*X₃*den*q5_11+eForm*q5_10+fForm*q5_9
def q4_2 : Form := 0+den*q3_2+0*q3_1+X₁*den*q3_0
def q5_8 : Form := 0+den*q4_8+0*q4_7+X₁*den*q4_6+X₁*X₂*den*q4_5+X₁*X₃*den*q4_4+eForm*q4_3+fForm*q4_2
def q6_14 : Form := 0+den*q5_14+0*q5_13+X₁*den*q5_12+X₁*X₂*den*q5_11+X₁*X₃*den*q5_10+eForm*q5_9+fForm*q5_8
def q4_1 : Form := 0+den*q3_1+0*q3_0
def q5_7 : Form := 0+den*q4_7+0*q4_6+X₁*den*q4_5+X₁*X₂*den*q4_4+X₁*X₃*den*q4_3+eForm*q4_2+fForm*q4_1
def q6_13 : Form := 0+den*q5_13+0*q5_12+X₁*den*q5_11+X₁*X₂*den*q5_10+X₁*X₃*den*q5_9+eForm*q5_8+fForm*q5_7
def q4_0 : Form := 0+den*q3_0
def q5_6 : Form := 0+den*q4_6+0*q4_5+X₁*den*q4_4+X₁*X₂*den*q4_3+X₁*X₃*den*q4_2+eForm*q4_1+fForm*q4_0
def q6_12 : Form := 0+den*q5_12+0*q5_11+X₁*den*q5_10+X₁*X₂*den*q5_9+X₁*X₃*den*q5_8+eForm*q5_7+fForm*q5_6
def q5_5 : Form := 0+den*q4_5+0*q4_4+X₁*den*q4_3+X₁*X₂*den*q4_2+X₁*X₃*den*q4_1+eForm*q4_0
def q6_11 : Form := 0+den*q5_11+0*q5_10+X₁*den*q5_9+X₁*X₂*den*q5_8+X₁*X₃*den*q5_7+eForm*q5_6+fForm*q5_5
def q7_17 : Form := 0+den*q6_17+0*q6_16+X₁*den*q6_15+X₁*X₂*den*q6_14+X₁*X₃*den*q6_13+eForm*q6_12+fForm*q6_11
def q5_4 : Form := 0+den*q4_4+0*q4_3+X₁*den*q4_2+X₁*X₂*den*q4_1+X₁*X₃*den*q4_0
def q5_3 : Form := 0+den*q4_3+0*q4_2+X₁*den*q4_1+X₁*X₂*den*q4_0
def q5_2 : Form := 0+den*q4_2+0*q4_1+X₁*den*q4_0
def q5_1 : Form := 0+den*q4_1+0*q4_0
def q5_0 : Form := 0+den*q4_0
def q6_5 : Form := 0+den*q5_5+0*q5_4+X₁*den*q5_3+X₁*X₂*den*q5_2+X₁*X₃*den*q5_1+eForm*q5_0
def q6_4 : Form := 0+den*q5_4+0*q5_3+X₁*den*q5_2+X₁*X₂*den*q5_1+X₁*X₃*den*q5_0
def q6_3 : Form := 0+den*q5_3+0*q5_2+X₁*den*q5_1+X₁*X₂*den*q5_0
def q6_2 : Form := 0+den*q5_2+0*q5_1+X₁*den*q5_0
def q6_1 : Form := 0+den*q5_1+0*q5_0
def q6_0 : Form := 0+den*q5_0
def q7_5 : Form := 0+den*q6_5+0*q6_4+X₁*den*q6_3+X₁*X₂*den*q6_2+X₁*X₃*den*q6_1+eForm*q6_0
def q6_18 : Form := 0+den*q5_18+0*q5_17+X₁*den*q5_16+X₁*X₂*den*q5_15+X₁*X₃*den*q5_14+eForm*q5_13+fForm*q5_12
def q7_18 : Form := 0+den*q6_18+0*q6_17+X₁*den*q6_16+X₁*X₂*den*q6_15+X₁*X₃*den*q6_14+eForm*q6_13+fForm*q6_12
def q7_4 : Form := 0+den*q6_4+0*q6_3+X₁*den*q6_2+X₁*X₂*den*q6_1+X₁*X₃*den*q6_0
def pf1 : Form := q7_17*q7_5-q7_18*q7_4
def q6_20 : Form := 0+den*q5_20+0*q5_19+X₁*den*q5_18+X₁*X₂*den*q5_17+X₁*X₃*den*q5_16+eForm*q5_15+fForm*q5_14
def q6_19 : Form := 0+den*q5_19+0*q5_18+X₁*den*q5_17+X₁*X₂*den*q5_16+X₁*X₃*den*q5_15+eForm*q5_14+fForm*q5_13
def q7_20 : Form := 0+den*q6_20+0*q6_19+X₁*den*q6_18+X₁*X₂*den*q6_17+X₁*X₃*den*q6_16+eForm*q6_15+fForm*q6_14
def q7_19 : Form := 0+den*q6_19+0*q6_18+X₁*den*q6_17+X₁*X₂*den*q6_16+X₁*X₃*den*q6_15+eForm*q6_14+fForm*q6_13
def q6_7 : Form := 0+den*q5_7+0*q5_6+X₁*den*q5_5+X₁*X₂*den*q5_4+X₁*X₃*den*q5_3+eForm*q5_2+fForm*q5_1
def q6_6 : Form := 0+den*q5_6+0*q5_5+X₁*den*q5_4+X₁*X₂*den*q5_3+X₁*X₃*den*q5_2+eForm*q5_1+fForm*q5_0
def q7_7 : Form := 0+den*q6_7+0*q6_6+X₁*den*q6_5+X₁*X₂*den*q6_4+X₁*X₃*den*q6_3+eForm*q6_2+fForm*q6_1
def q7_6 : Form := 0+den*q6_6+0*q6_5+X₁*den*q6_4+X₁*X₂*den*q6_3+X₁*X₃*den*q6_2+eForm*q6_1+fForm*q6_0
def pf2 : Form := (q7_20-q7_19)*q7_4-(q7_7-q7_6)*q7_17
def pf3 : Form := (q7_20-q7_19)*q7_5-(q7_7-q7_6)*q7_18

theorem q1_20_eq : q1_20=atPow values 1 20 := by rfl
theorem q1_19_eq : q1_19=atPow values 1 19 := by rfl
theorem q1_18_eq : q1_18=atPow values 1 18 := by rfl
theorem q1_17_eq : q1_17=atPow values 1 17 := by rfl
theorem q1_16_eq : q1_16=atPow values 1 16 := by rfl
theorem q1_15_eq : q1_15=atPow values 1 15 := by rfl
theorem q1_14_eq : q1_14=atPow values 1 14 := by rfl
theorem q2_20_eq : q2_20=atPow values 2 20 := by
  rw [q2_20,q1_20_eq,q1_19_eq,q1_18_eq,q1_17_eq,q1_16_eq,q1_15_eq,q1_14_eq]
  rfl
theorem q1_13_eq : q1_13=atPow values 1 13 := by rfl
theorem q2_19_eq : q2_19=atPow values 2 19 := by
  rw [q2_19,q1_19_eq,q1_18_eq,q1_17_eq,q1_16_eq,q1_15_eq,q1_14_eq,q1_13_eq]
  rfl
theorem q1_12_eq : q1_12=atPow values 1 12 := by rfl
theorem q2_18_eq : q2_18=atPow values 2 18 := by
  rw [q2_18,q1_18_eq,q1_17_eq,q1_16_eq,q1_15_eq,q1_14_eq,q1_13_eq,q1_12_eq]
  rfl
theorem q1_11_eq : q1_11=atPow values 1 11 := by rfl
theorem q2_17_eq : q2_17=atPow values 2 17 := by
  rw [q2_17,q1_17_eq,q1_16_eq,q1_15_eq,q1_14_eq,q1_13_eq,q1_12_eq,q1_11_eq]
  rfl
theorem q1_10_eq : q1_10=atPow values 1 10 := by rfl
theorem q2_16_eq : q2_16=atPow values 2 16 := by
  rw [q2_16,q1_16_eq,q1_15_eq,q1_14_eq,q1_13_eq,q1_12_eq,q1_11_eq,q1_10_eq]
  rfl
theorem q1_9_eq : q1_9=atPow values 1 9 := by rfl
theorem q2_15_eq : q2_15=atPow values 2 15 := by
  rw [q2_15,q1_15_eq,q1_14_eq,q1_13_eq,q1_12_eq,q1_11_eq,q1_10_eq,q1_9_eq]
  rfl
theorem q1_8_eq : q1_8=atPow values 1 8 := by rfl
theorem q2_14_eq : q2_14=atPow values 2 14 := by
  rw [q2_14,q1_14_eq,q1_13_eq,q1_12_eq,q1_11_eq,q1_10_eq,q1_9_eq,q1_8_eq]
  rfl
theorem q3_20_eq : q3_20=atPow values 3 20 := by
  rw [q3_20,q2_20_eq,q2_19_eq,q2_18_eq,q2_17_eq,q2_16_eq,q2_15_eq,q2_14_eq]
  rfl
theorem q1_7_eq : q1_7=atPow values 1 7 := by rfl
theorem q2_13_eq : q2_13=atPow values 2 13 := by
  rw [q2_13,q1_13_eq,q1_12_eq,q1_11_eq,q1_10_eq,q1_9_eq,q1_8_eq,q1_7_eq]
  rfl
theorem q3_19_eq : q3_19=atPow values 3 19 := by
  rw [q3_19,q2_19_eq,q2_18_eq,q2_17_eq,q2_16_eq,q2_15_eq,q2_14_eq,q2_13_eq]
  rfl
theorem q1_6_eq : q1_6=atPow values 1 6 := by rfl
theorem q2_12_eq : q2_12=atPow values 2 12 := by
  rw [q2_12,q1_12_eq,q1_11_eq,q1_10_eq,q1_9_eq,q1_8_eq,q1_7_eq,q1_6_eq]
  rfl
theorem q3_18_eq : q3_18=atPow values 3 18 := by
  rw [q3_18,q2_18_eq,q2_17_eq,q2_16_eq,q2_15_eq,q2_14_eq,q2_13_eq,q2_12_eq]
  rfl
theorem q1_5_eq : q1_5=atPow values 1 5 := by rfl
theorem q2_11_eq : q2_11=atPow values 2 11 := by
  rw [q2_11,q1_11_eq,q1_10_eq,q1_9_eq,q1_8_eq,q1_7_eq,q1_6_eq,q1_5_eq]
  rfl
theorem q3_17_eq : q3_17=atPow values 3 17 := by
  rw [q3_17,q2_17_eq,q2_16_eq,q2_15_eq,q2_14_eq,q2_13_eq,q2_12_eq,q2_11_eq]
  rfl
theorem q1_4_eq : q1_4=atPow values 1 4 := by rfl
theorem q2_10_eq : q2_10=atPow values 2 10 := by
  rw [q2_10,q1_10_eq,q1_9_eq,q1_8_eq,q1_7_eq,q1_6_eq,q1_5_eq,q1_4_eq]
  rfl
theorem q3_16_eq : q3_16=atPow values 3 16 := by
  rw [q3_16,q2_16_eq,q2_15_eq,q2_14_eq,q2_13_eq,q2_12_eq,q2_11_eq,q2_10_eq]
  rfl
theorem q1_3_eq : q1_3=atPow values 1 3 := by rfl
theorem q2_9_eq : q2_9=atPow values 2 9 := by
  rw [q2_9,q1_9_eq,q1_8_eq,q1_7_eq,q1_6_eq,q1_5_eq,q1_4_eq,q1_3_eq]
  rfl
theorem q3_15_eq : q3_15=atPow values 3 15 := by
  rw [q3_15,q2_15_eq,q2_14_eq,q2_13_eq,q2_12_eq,q2_11_eq,q2_10_eq,q2_9_eq]
  rfl
theorem q1_2_eq : q1_2=atPow values 1 2 := by rfl
theorem q2_8_eq : q2_8=atPow values 2 8 := by
  rw [q2_8,q1_8_eq,q1_7_eq,q1_6_eq,q1_5_eq,q1_4_eq,q1_3_eq,q1_2_eq]
  rfl
theorem q3_14_eq : q3_14=atPow values 3 14 := by
  rw [q3_14,q2_14_eq,q2_13_eq,q2_12_eq,q2_11_eq,q2_10_eq,q2_9_eq,q2_8_eq]
  rfl
theorem q4_20_eq : q4_20=atPow values 4 20 := by
  rw [q4_20,q3_20_eq,q3_19_eq,q3_18_eq,q3_17_eq,q3_16_eq,q3_15_eq,q3_14_eq]
  rfl
theorem q1_1_eq : q1_1=atPow values 1 1 := by rfl
theorem q2_7_eq : q2_7=atPow values 2 7 := by
  rw [q2_7,q1_7_eq,q1_6_eq,q1_5_eq,q1_4_eq,q1_3_eq,q1_2_eq,q1_1_eq]
  rfl
theorem q3_13_eq : q3_13=atPow values 3 13 := by
  rw [q3_13,q2_13_eq,q2_12_eq,q2_11_eq,q2_10_eq,q2_9_eq,q2_8_eq,q2_7_eq]
  rfl
theorem q4_19_eq : q4_19=atPow values 4 19 := by
  rw [q4_19,q3_19_eq,q3_18_eq,q3_17_eq,q3_16_eq,q3_15_eq,q3_14_eq,q3_13_eq]
  rfl
theorem q1_0_eq : q1_0=atPow values 1 0 := by rfl
theorem q2_6_eq : q2_6=atPow values 2 6 := by
  rw [q2_6,q1_6_eq,q1_5_eq,q1_4_eq,q1_3_eq,q1_2_eq,q1_1_eq,q1_0_eq]
  rfl
theorem q3_12_eq : q3_12=atPow values 3 12 := by
  rw [q3_12,q2_12_eq,q2_11_eq,q2_10_eq,q2_9_eq,q2_8_eq,q2_7_eq,q2_6_eq]
  rfl
theorem q4_18_eq : q4_18=atPow values 4 18 := by
  rw [q4_18,q3_18_eq,q3_17_eq,q3_16_eq,q3_15_eq,q3_14_eq,q3_13_eq,q3_12_eq]
  rfl
theorem q2_5_eq : q2_5=atPow values 2 5 := by
  rw [q2_5,q1_5_eq,q1_4_eq,q1_3_eq,q1_2_eq,q1_1_eq,q1_0_eq]
  rfl
theorem q3_11_eq : q3_11=atPow values 3 11 := by
  rw [q3_11,q2_11_eq,q2_10_eq,q2_9_eq,q2_8_eq,q2_7_eq,q2_6_eq,q2_5_eq]
  rfl
theorem q4_17_eq : q4_17=atPow values 4 17 := by
  rw [q4_17,q3_17_eq,q3_16_eq,q3_15_eq,q3_14_eq,q3_13_eq,q3_12_eq,q3_11_eq]
  rfl
theorem q2_4_eq : q2_4=atPow values 2 4 := by
  rw [q2_4,q1_4_eq,q1_3_eq,q1_2_eq,q1_1_eq,q1_0_eq]
  rfl
theorem q3_10_eq : q3_10=atPow values 3 10 := by
  rw [q3_10,q2_10_eq,q2_9_eq,q2_8_eq,q2_7_eq,q2_6_eq,q2_5_eq,q2_4_eq]
  rfl
theorem q4_16_eq : q4_16=atPow values 4 16 := by
  rw [q4_16,q3_16_eq,q3_15_eq,q3_14_eq,q3_13_eq,q3_12_eq,q3_11_eq,q3_10_eq]
  rfl
theorem q2_3_eq : q2_3=atPow values 2 3 := by
  rw [q2_3,q1_3_eq,q1_2_eq,q1_1_eq,q1_0_eq]
  rfl
theorem q3_9_eq : q3_9=atPow values 3 9 := by
  rw [q3_9,q2_9_eq,q2_8_eq,q2_7_eq,q2_6_eq,q2_5_eq,q2_4_eq,q2_3_eq]
  rfl
theorem q4_15_eq : q4_15=atPow values 4 15 := by
  rw [q4_15,q3_15_eq,q3_14_eq,q3_13_eq,q3_12_eq,q3_11_eq,q3_10_eq,q3_9_eq]
  rfl
theorem q2_2_eq : q2_2=atPow values 2 2 := by
  rw [q2_2,q1_2_eq,q1_1_eq,q1_0_eq]
  rfl
theorem q3_8_eq : q3_8=atPow values 3 8 := by
  rw [q3_8,q2_8_eq,q2_7_eq,q2_6_eq,q2_5_eq,q2_4_eq,q2_3_eq,q2_2_eq]
  rfl
theorem q4_14_eq : q4_14=atPow values 4 14 := by
  rw [q4_14,q3_14_eq,q3_13_eq,q3_12_eq,q3_11_eq,q3_10_eq,q3_9_eq,q3_8_eq]
  rfl
theorem q5_20_eq : q5_20=atPow values 5 20 := by
  rw [q5_20,q4_20_eq,q4_19_eq,q4_18_eq,q4_17_eq,q4_16_eq,q4_15_eq,q4_14_eq]
  rfl
theorem q2_1_eq : q2_1=atPow values 2 1 := by
  rw [q2_1,q1_1_eq,q1_0_eq]
  rfl
theorem q3_7_eq : q3_7=atPow values 3 7 := by
  rw [q3_7,q2_7_eq,q2_6_eq,q2_5_eq,q2_4_eq,q2_3_eq,q2_2_eq,q2_1_eq]
  rfl
theorem q4_13_eq : q4_13=atPow values 4 13 := by
  rw [q4_13,q3_13_eq,q3_12_eq,q3_11_eq,q3_10_eq,q3_9_eq,q3_8_eq,q3_7_eq]
  rfl
theorem q5_19_eq : q5_19=atPow values 5 19 := by
  rw [q5_19,q4_19_eq,q4_18_eq,q4_17_eq,q4_16_eq,q4_15_eq,q4_14_eq,q4_13_eq]
  rfl
theorem q2_0_eq : q2_0=atPow values 2 0 := by
  rw [q2_0,q1_0_eq]
  rfl
theorem q3_6_eq : q3_6=atPow values 3 6 := by
  rw [q3_6,q2_6_eq,q2_5_eq,q2_4_eq,q2_3_eq,q2_2_eq,q2_1_eq,q2_0_eq]
  rfl
theorem q4_12_eq : q4_12=atPow values 4 12 := by
  rw [q4_12,q3_12_eq,q3_11_eq,q3_10_eq,q3_9_eq,q3_8_eq,q3_7_eq,q3_6_eq]
  rfl
theorem q5_18_eq : q5_18=atPow values 5 18 := by
  rw [q5_18,q4_18_eq,q4_17_eq,q4_16_eq,q4_15_eq,q4_14_eq,q4_13_eq,q4_12_eq]
  rfl
theorem pf_eq0 : pf0=f0 := by
  rw [pf0,q5_20_eq,q5_19_eq,q5_18_eq]
  rfl
theorem q3_5_eq : q3_5=atPow values 3 5 := by
  rw [q3_5,q2_5_eq,q2_4_eq,q2_3_eq,q2_2_eq,q2_1_eq,q2_0_eq]
  rfl
theorem q4_11_eq : q4_11=atPow values 4 11 := by
  rw [q4_11,q3_11_eq,q3_10_eq,q3_9_eq,q3_8_eq,q3_7_eq,q3_6_eq,q3_5_eq]
  rfl
theorem q5_17_eq : q5_17=atPow values 5 17 := by
  rw [q5_17,q4_17_eq,q4_16_eq,q4_15_eq,q4_14_eq,q4_13_eq,q4_12_eq,q4_11_eq]
  rfl
theorem q3_4_eq : q3_4=atPow values 3 4 := by
  rw [q3_4,q2_4_eq,q2_3_eq,q2_2_eq,q2_1_eq,q2_0_eq]
  rfl
theorem q4_10_eq : q4_10=atPow values 4 10 := by
  rw [q4_10,q3_10_eq,q3_9_eq,q3_8_eq,q3_7_eq,q3_6_eq,q3_5_eq,q3_4_eq]
  rfl
theorem q5_16_eq : q5_16=atPow values 5 16 := by
  rw [q5_16,q4_16_eq,q4_15_eq,q4_14_eq,q4_13_eq,q4_12_eq,q4_11_eq,q4_10_eq]
  rfl
theorem q3_3_eq : q3_3=atPow values 3 3 := by
  rw [q3_3,q2_3_eq,q2_2_eq,q2_1_eq,q2_0_eq]
  rfl
theorem q4_9_eq : q4_9=atPow values 4 9 := by
  rw [q4_9,q3_9_eq,q3_8_eq,q3_7_eq,q3_6_eq,q3_5_eq,q3_4_eq,q3_3_eq]
  rfl
theorem q5_15_eq : q5_15=atPow values 5 15 := by
  rw [q5_15,q4_15_eq,q4_14_eq,q4_13_eq,q4_12_eq,q4_11_eq,q4_10_eq,q4_9_eq]
  rfl
theorem q3_2_eq : q3_2=atPow values 3 2 := by
  rw [q3_2,q2_2_eq,q2_1_eq,q2_0_eq]
  rfl
theorem q4_8_eq : q4_8=atPow values 4 8 := by
  rw [q4_8,q3_8_eq,q3_7_eq,q3_6_eq,q3_5_eq,q3_4_eq,q3_3_eq,q3_2_eq]
  rfl
theorem q5_14_eq : q5_14=atPow values 5 14 := by
  rw [q5_14,q4_14_eq,q4_13_eq,q4_12_eq,q4_11_eq,q4_10_eq,q4_9_eq,q4_8_eq]
  rfl
theorem q3_1_eq : q3_1=atPow values 3 1 := by
  rw [q3_1,q2_1_eq,q2_0_eq]
  rfl
theorem q4_7_eq : q4_7=atPow values 4 7 := by
  rw [q4_7,q3_7_eq,q3_6_eq,q3_5_eq,q3_4_eq,q3_3_eq,q3_2_eq,q3_1_eq]
  rfl
theorem q5_13_eq : q5_13=atPow values 5 13 := by
  rw [q5_13,q4_13_eq,q4_12_eq,q4_11_eq,q4_10_eq,q4_9_eq,q4_8_eq,q4_7_eq]
  rfl
theorem q3_0_eq : q3_0=atPow values 3 0 := by
  rw [q3_0,q2_0_eq]
  rfl
theorem q4_6_eq : q4_6=atPow values 4 6 := by
  rw [q4_6,q3_6_eq,q3_5_eq,q3_4_eq,q3_3_eq,q3_2_eq,q3_1_eq,q3_0_eq]
  rfl
theorem q5_12_eq : q5_12=atPow values 5 12 := by
  rw [q5_12,q4_12_eq,q4_11_eq,q4_10_eq,q4_9_eq,q4_8_eq,q4_7_eq,q4_6_eq]
  rfl
theorem q4_5_eq : q4_5=atPow values 4 5 := by
  rw [q4_5,q3_5_eq,q3_4_eq,q3_3_eq,q3_2_eq,q3_1_eq,q3_0_eq]
  rfl
theorem q5_11_eq : q5_11=atPow values 5 11 := by
  rw [q5_11,q4_11_eq,q4_10_eq,q4_9_eq,q4_8_eq,q4_7_eq,q4_6_eq,q4_5_eq]
  rfl
theorem q6_17_eq : q6_17=atPow values 6 17 := by
  rw [q6_17,q5_17_eq,q5_16_eq,q5_15_eq,q5_14_eq,q5_13_eq,q5_12_eq,q5_11_eq]
  rfl
theorem q4_4_eq : q4_4=atPow values 4 4 := by
  rw [q4_4,q3_4_eq,q3_3_eq,q3_2_eq,q3_1_eq,q3_0_eq]
  rfl
theorem q5_10_eq : q5_10=atPow values 5 10 := by
  rw [q5_10,q4_10_eq,q4_9_eq,q4_8_eq,q4_7_eq,q4_6_eq,q4_5_eq,q4_4_eq]
  rfl
theorem q6_16_eq : q6_16=atPow values 6 16 := by
  rw [q6_16,q5_16_eq,q5_15_eq,q5_14_eq,q5_13_eq,q5_12_eq,q5_11_eq,q5_10_eq]
  rfl
theorem q4_3_eq : q4_3=atPow values 4 3 := by
  rw [q4_3,q3_3_eq,q3_2_eq,q3_1_eq,q3_0_eq]
  rfl
theorem q5_9_eq : q5_9=atPow values 5 9 := by
  rw [q5_9,q4_9_eq,q4_8_eq,q4_7_eq,q4_6_eq,q4_5_eq,q4_4_eq,q4_3_eq]
  rfl
theorem q6_15_eq : q6_15=atPow values 6 15 := by
  rw [q6_15,q5_15_eq,q5_14_eq,q5_13_eq,q5_12_eq,q5_11_eq,q5_10_eq,q5_9_eq]
  rfl
theorem q4_2_eq : q4_2=atPow values 4 2 := by
  rw [q4_2,q3_2_eq,q3_1_eq,q3_0_eq]
  rfl
theorem q5_8_eq : q5_8=atPow values 5 8 := by
  rw [q5_8,q4_8_eq,q4_7_eq,q4_6_eq,q4_5_eq,q4_4_eq,q4_3_eq,q4_2_eq]
  rfl
theorem q6_14_eq : q6_14=atPow values 6 14 := by
  rw [q6_14,q5_14_eq,q5_13_eq,q5_12_eq,q5_11_eq,q5_10_eq,q5_9_eq,q5_8_eq]
  rfl
theorem q4_1_eq : q4_1=atPow values 4 1 := by
  rw [q4_1,q3_1_eq,q3_0_eq]
  rfl
theorem q5_7_eq : q5_7=atPow values 5 7 := by
  rw [q5_7,q4_7_eq,q4_6_eq,q4_5_eq,q4_4_eq,q4_3_eq,q4_2_eq,q4_1_eq]
  rfl
theorem q6_13_eq : q6_13=atPow values 6 13 := by
  rw [q6_13,q5_13_eq,q5_12_eq,q5_11_eq,q5_10_eq,q5_9_eq,q5_8_eq,q5_7_eq]
  rfl
theorem q4_0_eq : q4_0=atPow values 4 0 := by
  rw [q4_0,q3_0_eq]
  rfl
theorem q5_6_eq : q5_6=atPow values 5 6 := by
  rw [q5_6,q4_6_eq,q4_5_eq,q4_4_eq,q4_3_eq,q4_2_eq,q4_1_eq,q4_0_eq]
  rfl
theorem q6_12_eq : q6_12=atPow values 6 12 := by
  rw [q6_12,q5_12_eq,q5_11_eq,q5_10_eq,q5_9_eq,q5_8_eq,q5_7_eq,q5_6_eq]
  rfl
theorem q5_5_eq : q5_5=atPow values 5 5 := by
  rw [q5_5,q4_5_eq,q4_4_eq,q4_3_eq,q4_2_eq,q4_1_eq,q4_0_eq]
  rfl
theorem q6_11_eq : q6_11=atPow values 6 11 := by
  rw [q6_11,q5_11_eq,q5_10_eq,q5_9_eq,q5_8_eq,q5_7_eq,q5_6_eq,q5_5_eq]
  rfl
theorem q7_17_eq : q7_17=atPow values 7 17 := by
  rw [q7_17,q6_17_eq,q6_16_eq,q6_15_eq,q6_14_eq,q6_13_eq,q6_12_eq,q6_11_eq]
  rfl
theorem q5_4_eq : q5_4=atPow values 5 4 := by
  rw [q5_4,q4_4_eq,q4_3_eq,q4_2_eq,q4_1_eq,q4_0_eq]
  rfl
theorem q5_3_eq : q5_3=atPow values 5 3 := by
  rw [q5_3,q4_3_eq,q4_2_eq,q4_1_eq,q4_0_eq]
  rfl
theorem q5_2_eq : q5_2=atPow values 5 2 := by
  rw [q5_2,q4_2_eq,q4_1_eq,q4_0_eq]
  rfl
theorem q5_1_eq : q5_1=atPow values 5 1 := by
  rw [q5_1,q4_1_eq,q4_0_eq]
  rfl
theorem q5_0_eq : q5_0=atPow values 5 0 := by
  rw [q5_0,q4_0_eq]
  rfl
theorem q6_5_eq : q6_5=atPow values 6 5 := by
  rw [q6_5,q5_5_eq,q5_4_eq,q5_3_eq,q5_2_eq,q5_1_eq,q5_0_eq]
  rfl
theorem q6_4_eq : q6_4=atPow values 6 4 := by
  rw [q6_4,q5_4_eq,q5_3_eq,q5_2_eq,q5_1_eq,q5_0_eq]
  rfl
theorem q6_3_eq : q6_3=atPow values 6 3 := by
  rw [q6_3,q5_3_eq,q5_2_eq,q5_1_eq,q5_0_eq]
  rfl
theorem q6_2_eq : q6_2=atPow values 6 2 := by
  rw [q6_2,q5_2_eq,q5_1_eq,q5_0_eq]
  rfl
theorem q6_1_eq : q6_1=atPow values 6 1 := by
  rw [q6_1,q5_1_eq,q5_0_eq]
  rfl
theorem q6_0_eq : q6_0=atPow values 6 0 := by
  rw [q6_0,q5_0_eq]
  rfl
theorem q7_5_eq : q7_5=atPow values 7 5 := by
  rw [q7_5,q6_5_eq,q6_4_eq,q6_3_eq,q6_2_eq,q6_1_eq,q6_0_eq]
  rfl
theorem q6_18_eq : q6_18=atPow values 6 18 := by
  rw [q6_18,q5_18_eq,q5_17_eq,q5_16_eq,q5_15_eq,q5_14_eq,q5_13_eq,q5_12_eq]
  rfl
theorem q7_18_eq : q7_18=atPow values 7 18 := by
  rw [q7_18,q6_18_eq,q6_17_eq,q6_16_eq,q6_15_eq,q6_14_eq,q6_13_eq,q6_12_eq]
  rfl
theorem q7_4_eq : q7_4=atPow values 7 4 := by
  rw [q7_4,q6_4_eq,q6_3_eq,q6_2_eq,q6_1_eq,q6_0_eq]
  rfl
theorem pf_eq1 : pf1=f1 := by
  rw [pf1,q7_17_eq,q7_5_eq,q7_18_eq,q7_4_eq]
  rfl
theorem q6_20_eq : q6_20=atPow values 6 20 := by
  rw [q6_20,q5_20_eq,q5_19_eq,q5_18_eq,q5_17_eq,q5_16_eq,q5_15_eq,q5_14_eq]
  rfl
theorem q6_19_eq : q6_19=atPow values 6 19 := by
  rw [q6_19,q5_19_eq,q5_18_eq,q5_17_eq,q5_16_eq,q5_15_eq,q5_14_eq,q5_13_eq]
  rfl
theorem q7_20_eq : q7_20=atPow values 7 20 := by
  rw [q7_20,q6_20_eq,q6_19_eq,q6_18_eq,q6_17_eq,q6_16_eq,q6_15_eq,q6_14_eq]
  rfl
theorem q7_19_eq : q7_19=atPow values 7 19 := by
  rw [q7_19,q6_19_eq,q6_18_eq,q6_17_eq,q6_16_eq,q6_15_eq,q6_14_eq,q6_13_eq]
  rfl
theorem q6_7_eq : q6_7=atPow values 6 7 := by
  rw [q6_7,q5_7_eq,q5_6_eq,q5_5_eq,q5_4_eq,q5_3_eq,q5_2_eq,q5_1_eq]
  rfl
theorem q6_6_eq : q6_6=atPow values 6 6 := by
  rw [q6_6,q5_6_eq,q5_5_eq,q5_4_eq,q5_3_eq,q5_2_eq,q5_1_eq,q5_0_eq]
  rfl
theorem q7_7_eq : q7_7=atPow values 7 7 := by
  rw [q7_7,q6_7_eq,q6_6_eq,q6_5_eq,q6_4_eq,q6_3_eq,q6_2_eq,q6_1_eq]
  rfl
theorem q7_6_eq : q7_6=atPow values 7 6 := by
  rw [q7_6,q6_6_eq,q6_5_eq,q6_4_eq,q6_3_eq,q6_2_eq,q6_1_eq,q6_0_eq]
  rfl
theorem pf_eq2 : pf2=f2 := by
  rw [pf2,q7_20_eq,q7_19_eq,q7_4_eq,q7_7_eq,q7_6_eq,q7_17_eq]
  rfl
theorem pf_eq3 : pf3=f3 := by
  rw [pf3,q7_20_eq,q7_19_eq,q7_5_eq,q7_7_eq,q7_6_eq,q7_18_eq]
  rfl
end MF01.Chart22
