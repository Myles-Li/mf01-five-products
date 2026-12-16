# 170 分四次商末步的两个二次方程

2026 年 12 月 15 日，特征 13 的代数闭域。本地推导与计算机辅助核验，未形式化。承接 [两参数投影](FOUR170.md) 和 [七阶系数条件](../agent_cross/D3.md)。此处要求 $L_4\ne0$，不沿用二次商中 $\pi(L^2)$ 前两项消失的化简。

**结论。** 引入两个非零量 $r=L_4/(gz^2)$、$t=w/(gz^2)$ 后，末步三式中的两式化为关于 $(r,t)$ 的两个二次方程。两式关于 $r^2$ 的系数在候选上不能同时为零，因此可用其中一式把另一式降到至多一次，覆盖平行列及退化情形。另外可改为 $s=r/(2t)$ 投影到至多四次的必要式，其线性恢复 $t$ 的分母至多在两个 $s$ 处例外。仍须检验真实 $L_4$、未使用的末步第一行及全部高行。

## 1. 从 $r$ 仿射地恢复两项商与两个余式差值

令 $\zeta=g z^2$，$\gamma=g z^{13}$，使用 $y=1/x$，并记
$$
 W=(1-zy)^4 Q^\vee+g y^6,\quad H=y^{16}S(1/y),\quad C=y^8B(1/y),\quad
 R=y^{13}G(1/y)/\gamma.
$$
取 $\theta=y\partial_y$，$Z=(1-zy)^3$，$V=C^3$，$M=ZW^5$，$I=\sum_{i=0}^6 V_i y^{i+1}/(i+1)$，$K=IM$，$T=2(3-\theta)H$。下标为 $y$ 的次数。由 [非零子式](../agent_cross/D3.md)，$\delta=K_4\ne0$。这里 $r$ 比该文的 $L_4/\gamma$ 多了一个 $z^{11}$ 因子。

写 $f$ 为 [微分恒等式](../ORDINARY27_ZERO.md) 中反转归一化后的多项式，$U=(f-T)/Z$。先置
$$
 u_0=u_3=0,\quad u_1=6r,\quad u_2=(W_1+5z)r,\quad
 u_j=\sum_{i=j+3}^{15}\binom{i-j-1}2 z^{11+j-i}T_i\quad(4\le j\le10).
$$
这是 $z^{11}U$ 在第三次项以外的前十一项。置 $v_j=\delta u_j$，但以 $v_3=-[y^7]Ku$ 替换第三次项。因为 $[y^7]K U=0$，$U_3$ 的系数为 $\delta$，故 $v=\delta z^{11} U\bmod y^{11}$。另需保留 $[y^7]MU=0$，不能凭此处的恢复任意指定 $r$。

由 $H^2=W\bmod y^{13}$、$Hf=(6W-\theta W)(1-R)-W\theta R$，有
$$
 MU=H(f-T)/W^2=(7-\theta)(R/W)\pmod{y^{11}}.
$$
其中 $H/W^2=H^{-3}=H^{10}=W^5\bmod y^{11}$。因此
$$
 Y=W\sum_{\substack{0\le i\le10\\i\ne7}}
 \frac{[y^i]Mv}{7-i} y^i\bmod y^{11},\qquad
 \delta z^{11}R=Y+\sigma y^7W\bmod y^{11}
$$
对某个 $\sigma$ 成立。保留 $\sigma$ 是因为 $7-i$ 在第七次为零。

置 $c_B=C_1/2,\ m=W_3-c_BW_2$。用 $Y/C$ 读出
$$
 Y/C=\delta r y+c_B\delta r y^2+A y^3+B_*y^4+N_*y^5+0y^6+O(y^7).
$$
令 $O=Y-C(\delta r y+c_B\delta r y^2+A y^3+B_*y^4+N_*y^5)$，并取
$$
 C_*=O_8-W_1O_7,\qquad D_*=O_{10}-c_BO_9-mO_7.
$$
对实际的 $r=L_4/\zeta$，由长除可得
$$
 (A,B_*,C_*,D_*)=\frac{\delta}{\zeta}(L_2,L_1,\eta_2-W_1\eta_1,\eta_3-m\eta_1),
 \qquad \eta=\pi(E).
$$
 $\sigma y^7W$ 仅改变余式向量的 $(1,W_1,m)$ 方向，因此两项差值不受影响。这四个恢复式均是 $r$ 的仿射函数。

## 2. 两个不同时退化的二次方程

置 $p=(C_2-c_B^2)/2,\ b_*=C_3/2-c_Bp,\ \rho_B=C_5-c_BC_4$。定义
$$
 \begin{aligned}
 Y_*&=A-p\delta r,& H_*&=B_*-b_*\delta r+(c_B-W_1)Y_*,\\
 K_*&=2B_*-c_B A,& Z_*&=-c_B^2 B_*-\delta r\rho_B/2-mY_*.
 \end{aligned}
$$
以上仍关于 $r$ 仿射。记 $j=\pi(J)$，$\widetilde j_2=j_2-W_1j_1,\ \widetilde j_3=j_3-mj_1$。由于 [末步边界排除](../ORDINARY27_EDGES.md)，$w$ 必须有限非零，取 $t=w/\zeta$。将末步第二、三行减去第一行的对应倍数，得到
$$
 \begin{aligned}
 F(r,t)&=2\delta\widetilde j_2t^2-2C_*t+rH_*=0,\\
 G(r,t)&=4\delta^2\widetilde j_3t^2-4\delta D_*t+A K_*+2\delta r Z_*=0.
 \end{aligned} \tag{1}
$$
这是因为 $q=\pi(L^2)$ 有
$$
 \delta q_1/\zeta^2=2rY_*,\quad
 \delta(q_2-W_1q_1)/\zeta^2=2rH_*,\quad
 \delta^2(q_3-mq_1)/\zeta^2=A K_*+2\delta r Z_* .
$$
在实际 $r$ 处，联立 (1) 与下式就等价于原来的三行
$$
 2\delta\zeta j_1t^2-2\delta\eta_1t+\zeta r Y_*=0. \tag{2}
$$
没有除以 $j_1,\widetilde j_2$ 或某个 $q_i$。

以下用 $(A_0,A_1)$ 表示 $A=A_0+r A_1$ 的常数和线性系数，$B_*,C_*,D_*,H_*,K_*,Z_*$ 也作同样的记号。这里 $C_0,C_1$ 专指 $C_*$ 的系数，不再指反向八次根。两式的 $r^2$ 系数分别为
$$
 H_1,\qquad N=A_1 K_1+2\delta Z_1.
$$
二者权为 6、11，**不可能同时为零**。将 $H_1=N=0$ 与原六式一起作 [分层消元](../SHIFT13.md)，上限 36，顺序 0605600。第一轮追加 1896 行，第二轮给出 $g=0$。见 [输入](k3_4lead.txt)、[日志](k3_4lead36.log)、[交叉复算](k3_4lead36cross.log)。

所以对给定的 $t$，至少有一式为真正的 $r$ 二次式。$NF-H_1G$ 至多一次。若其一次项非零，则 $r$ 唯一，再检验那条真二次式。若为非零常数则无解，若恒零则解该二次式即可。这里 $F,G$ 的系数是通过原多项式构造的，$r$ 仍须等于真实取值。

## 3. 投影到一个至多四次式

四次商时 $s=r/(2t)=L_4/(2w)\ne0$。代入 (1)，将第一式除以 $2t$，第二式按 $t$ 采集系数，有
$$
 \begin{aligned}
 \Gamma(s)t&=Y(s),&
 \Gamma(s)&=\delta\widetilde j_2-2s C_1+2s^2 H_1,&
 Y(s)&=C_0-sH_0,\\
 U+V(s)t+W_*(s)t^2&=0,&&&
 \end{aligned}
$$
其中
$$
 \begin{aligned}
 U&=A_0K_0,\\
 V(s)&=-4\delta D_0+2s(A_0K_1+A_1K_0+2\delta Z_0),\\
 W_*(s)&=4\delta^2\widetilde j_3-8s\delta D_1+4s^2 N .
 \end{aligned}
$$
若 $\Gamma$ 为零多项式，则 $\widetilde j_2=C_1=H_1=0$。三式与原六式作分层消元，权上限 34、顺序 0605600，第一轮即得到 $z^{31}=0$，矛盾。见 [输入](k3_4pivot.txt)、[日志](k3_4pivot34.log)、[交叉复算](k3_4pivot34cross.log)。

因此至多两个 $s$ 是线性恢复的例外值。其余 $s$ 必须满足
$$
 U\Gamma^2+VY\Gamma+W_*Y^2=0,\qquad t=Y/\Gamma .
$$
左端至多四次。若 $\Gamma=0$，必须另有 $Y=0$，再检查 $U+Vt+W_*t^2=0$，包括它恒零的情况。没有证明该四次必要式本身在所有点上非零，不能据此给 $s$ 宣布四个的上界。实际检查仍要保留 $t\ne0,\ r=2st=L_4/\zeta$ 和式 (2)。

## 4. 复算

从 MF-01 目录运行 [four170_gate.py](four170_gate.py)，使用 [分层程序](../SHIFT13.md) 的编译环境。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_five/four170_gate.py
python -B agent_five/four170_gate.py --rerun
python -B agent_five/four170_gate.py --cross
~~~

脚本从原六式重新开根，核实 $\delta$、第七次系数、商余式及各仿射系数的权。再用独立字母从 $L^2$ 卷积和 $\pi$ 的定义复核 (1)、(2) 与原三行的恒等变换。符号证明对所有扩域成立。两种分层复算共享降权逻辑。

