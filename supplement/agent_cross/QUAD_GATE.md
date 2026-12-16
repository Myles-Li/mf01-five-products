# 176 分二次商的末步低权条件

2026 年 12 月 15 日。使用 [权三子式](D3.md) 与 [末步边界排除](../ORDINARY27_EDGES.md)。在模 13 的普通图上，假定全部七个高式和 $\deg L=2$。本篇将末步参数改写为一组低权方程。有两个辅助量时，四条方程的权为 17、22、26、24。只留一个辅助量时，三条方程的权为 28、30、32。这里不需要预设 $J_6\ne0$，也不需要预设 $J_5-W_1J_6\ne0$。

## 1. 用多项式表示四个商和余式数据

取 [权三子式](D3.md) 的 $W,H,C,M,K,U,\gamma$，$k=2,\delta=K_4\ne0$。为计算到第十项，重新按 $M=(1-zy)^2W^5$ 取到第十次。令
$$
\widehat U_j=-\sum_{i=j+2}^{15}(i-j-1) z^{11+j-i}T_i,\quad 4\le j\le10.
$$
在本式中 $T=2(3-\theta)H$。置 $V_0=V_1=V_2=0$，
$$
V_3=-\sum_{j=4}^7 K_{7-j}\widehat U_j,\qquad
V_j=\delta\widehat U_j\quad(4\le j\le10).
$$
于是 $V=\delta z^{11}U\bmod y^{11}$，不含分母。由 $H^2=W\bmod y^{13}$ 与 $H f=(6W-\theta W)(1-R)-W\theta R$ 得
$$
M U=\frac{H(f-T)}{W^2}=(7-\theta)(R/W)\pmod {y^{11}}.
$$
第一等号用 $H/W^2=H^{-3}=H^{10}=W^5\bmod y^{11}$。令
$$
Y=W\sum_{\substack{0\le i\le10\\i\ne7}}
\frac{[y^i]M V}{7-i}y^i\pmod {y^{11}} .
$$
这里要保留七次项的任意性。有常数 $v$ 使 $\delta z^{11}R=Y+v y^7W\bmod y^{11}$。

令 $c_B=C_1/2,\ m=W_3-c_BW_2$。定义
$$
A=Y_3,\quad B_*=Y_4-C_1 A,\quad N=Y_5-C_1 B_*-C_2 A,\quad
P_*=Y-C(Ay^3+B_*y^4+Ny^5),
$$
$$
C_*= (P_*)_8-W_1(P_*)_7,\qquad
D_*=(P_*)_{10}-c_B(P_*)_9-m(P_*)_7.
$$
在 $R=y^{13}G(1/y)/\gamma$ 上作正次长除，原始未缩放的 $\eta=\pi(E)$。$v y^7W$ 只在余式向量中加入 $v(1,W_1,m)$，故
$$
(A,B_*,C_*,D_*)=\frac{\delta}{g z^2}
(L_2,L_1,\eta_2-W_1\eta_1,\eta_3-m\eta_1).
$$
所得四项在原始七变量中都是多项式，权依次为 17、18、22、24。$A\ne0$ 是因为已经排除低于二次的商。

## 2. 两个辅助量和一个辅助量

令 $j=\pi(J),\ \widetilde j_2=j_2-W_1j_1,\ \widetilde j_3=j_3-mj_1$，$Q_*=2B_*-c_B A$。二次商有
$$
q=\pi(L^2)=(0,0,L_2(2L_1-c_B L_2)).
$$
设 $s=L_2/(2w),\ t=w/(g z^2)$，分别赋权 6、8。原三行 $w^2 j-w\eta+q/4=0$ 等价于
$$
\begin{aligned}
2\delta s t&=A,\\
\delta t\widetilde j_2&=C_*,\\
g z^2 t j_1&=\eta_1,\\
\delta t\widetilde j_3-D_*+sQ_*/2&=0.
\end{aligned}
$$
实际从第一行知 $s,t$ 都非零，取 $w=g z^2 t$ 即可反代。第三行保留原始 $\eta_1$，所以没有遗漏前面未定的七次系数。

若只保留 $s$，等价条件为
$$
2s C_*=A\widetilde j_2,\qquad
2s D_*=A\widetilde j_3+s^2 Q_*,\qquad
2s\eta_1=L_2j_1.
$$
若 $s=0$，第一、三行给出 $j_1=j_2=0$，违反 [第四步余式条件](../ORDINARY27_HIGHJ.md)。因此可用 $t=A/(2\delta s)$ 回代。两种表述都覆盖 $j_1=0$ 的情形。它们与原题的联系仍须通过全部高式和实数提升，不能把辅助量当成自由的门参数。

## 3. 复算

从 MF-01 目录运行

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_cross/quad_gate.py
~~~

[核验程序](quad_gate.py) 构造四个多项式，核查低于七次的消去、七次任意量产生的平移、两个辅助量到一个辅助量的精确线性组合，以及全部权重。脚本不运行分层消元，不证明三个低权条件之间矛盾。
