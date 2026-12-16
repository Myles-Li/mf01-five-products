# 169 分有限端点三重根，两个中心的移动首部相同

2026 年 12 月 15 日。接 [SHIFT169](SHIFT169.md) 的符号和五行。本篇限定 $m=1,\ \bar A=\bar D\ne0$，用尺度单位固定 $A=1$，$M_*=13$。不限制分歧和剩余扩域。局部推导，尚未外审或形式化。

## 1. 两侧的差

为避免与除数 $B$ 混淆，记
$$
 B_s^\circ=b_sR_s/13,\qquad p_s=a_s^2/b_s,\qquad C_s=a_s b_s.
$$
两侧 $B_s^\circ\equiv6$，$p_s$ 整且有公共首部 $p$，因为 $H=11-4p$。$I$ 表示 $(\delta,\Delta a,\Delta b,\Delta p)$ 的一个生成元。若 $I=0$，除去 $g$ 后输入为偶式，余式第 7 次对 $g$ 的单位偏导使 $g=0$，矛盾。下设 $I\ne0$。写 $U,V$ 分别生成 $(a_+,a_-),(b_+,b_-)$。

按前篇第 1.1 节分离 $\eta_*$ 和 $\xi_*$。普通奇项除以 13 后由 $I,\Delta B^\circ$ 控制，因为 $a^2R/13=pB^\circ$。在奇部四行，9、10 权和 $T_0,\Gamma$ 四列独立。故
$$
 \Delta h_9/(13t^2),\ \Delta h_{10}/(13t),\ k=t^2(\delta^{13}-\Delta\beta)/13,\ \gamma=-g/(13t^{11})
  =O(I,\Delta B^\circ).
$$
这里用奇部 9、10 权各一列。$\Delta h_9/13=10\Delta B^\circ+O(I)$，从而 $\Delta B^\circ=O(I)$。以下四式以 $o(I)$ 为误差。
$$
\begin{aligned}
 10\Delta B^\circ+6\delta+6\Delta a+7\Delta b&=0,\\
 8p\Delta B^\circ-4\Delta p+6\delta+2\Delta a+6\Delta b&=0,\\
 \Delta h_{11}/13&=6\delta+2\Delta a+2\Delta b,\\
 k&=-2\Delta h_{11}/13 .
\end{aligned}\tag{1}
$$
这些系数由前篇表直接相减。第三行中 $abR/13=aB^\circ$ 贡献 $6\Delta a$，与修正项的 $9\Delta a$ 合计为 $2\Delta a$。另由 $J_7=0$，
$$
 \Delta C=O(13 I,\ t(U^2,V) I)=o(V I).\tag{2}
$$
事实上 $p_s$ 整给 $U^2=O(V)$，$\nu V\le2/5$ 由 $bR\asymp13$ 及 $p$ 整得出。$d_6$ 差模 13 由 $(U^2,V)I$ 控制，7 至 9 权的所有混合项和直接项同样满足此界。13 倍修正的差带 $I$，而 $g=O(13t^{11}I)$。

## 2. 赋值与可能的单位根

单位中心一侧令 $u=\nu a,v=\nu b,c_s=u+v$。由 $bR\asymp13$ 得如下穷尽表，最后一列是 $\nu p_s$。

|范围|$u,v$|$c_s$|$\nu p_s$|
|---|---|---|---|
|$3u<2v$|$1/5\le u<2/9,\ v=1-3u$|$(5/9,3/5]$|$(3-5c_s)/2$|
|$3u=2v$|$u=2v/3,\ v\le1/3$|$(0,5/9]$|$c_s/5$|
|$3u>2v$|$u>2/9,\ v=1/3$|$(5/9,\infty]$|$2c_s-1$|

令 $c=\min c_s$。若 $c<2/3$，则两侧 $C_s$ 有相同首部，取 $C=C_+$。理由是 $td_{6,s}$ 晚于 $C$，表中 $3u,2v\ge\min(c_s,2/3)$，7 至 9 权的模 13 部分同样更晚。$g$ 除以 $t^5$ 后也更晚。故由第 9 式即得。于是 $j_6\sim-14 t^5 C$。

还要控制第 13 权的 $\beta$ 修正。若 $c\ge 5/9$，表中两侧 $u\ge1/5,v\ge1/3$，直接对 $\beta=6a^5b+4a^2 b^3$ 取差有 $\Delta\beta=O(13 I)$。若 $c<5/9$，两侧为表中第二行。令 $P_0=p_+$，则 $a_s\asymp P_0^2,\ b_s\asymp P_0^3$，写
$$
 r_s=a_s^3/b_s^2=3+13 B_s^\circ/b_s^3,\qquad
 \beta_s=p_s^{13} F(r_s),\qquad F(r)=6/r^7+4/r^8 .
$$
因 $\Delta B^\circ=O(I)$，有 $r_s-3=O(13/P_0^9)$，$\Delta r=O(13 I/P_0^{12})$。故 $\Delta\beta=F(3)\Delta(p^{13})+O(13 I)$，此处 $\Delta(p^{13})$ 表示 $p_+^{13}-p_-^{13}$。二项式展开得两种情况都有
$$
 \Delta\beta=O(I^{13},13 I).
$$

### 2.1 $k\asymp I$

此时 $\nu I\le\nu\delta$，$k=t^2(\delta^{13}-\Delta\beta)/13$，故 $2\ell+12\nu I\le1$ 且 $\nu I<1/12$。表中若 $c\ge2/3$，两侧 $a,b,p_s$ 都是 $o(I)$，(1) 第一、二行矛盾。因此 $c<2/3$。

先证 $\Delta a,\Delta b=o(I)$。除表中第二行外，$a,b$ 自身即满足。第二行时若 $\nu I<2c/5$ 也成立。否则 $p_s$ 赋值为 $c/5$，故两侧 $p_s$ 比值首部为 1。由 $a_s^3=C_s p_s$ 及 $C_s$ 首部相同，$a_s$ 首部比值为三次单位根。这里 $2c/5\le\nu I<1/12$，所以 $c<5/9$，$a_s^3\sim3b_s^2$，比值只能为 1。对 $a_s^3=C_s p_s$ 取差，得
$$
 \Delta a=O(a_+\Delta p/p_+,\Delta C/b_+)=o(I),\qquad
 \Delta b=O(b_+\Delta p/p_+,\Delta C/a_+)=o(I)
$$
由 (2) 即得。于是 (1) 给 $\delta\asymp I$，并且 $\ell<1/2$。

其次证
$$
 \Delta C=o(C I),\qquad \Delta d_6\asymp C I.\tag{3}
$$
写 $z_s=b_s/a_s$，则 $a_s^3=C_s p_s,\ b_s^2=C_s z_s$。若是表中第三行且两侧同型，$\nu p_s>1/9$，与 (1) 要求 $\Delta p\asymp I$ 冲突。若一侧第一行另一侧第三行，则 $c>5/9$，第一侧 $p_s$ 的赋值最小。由于 (1) 要求 $\Delta p\asymp I$，故 $\nu I=(3-5c)/2$。此时两侧 $z_s=o(I)$，因为 $2/3-c>(3-5c)/2$，第一侧更晚。若两侧均为第一行，$z_s=o(p_s)$，而 $\Delta z=O(I,\Delta C/C)$。这是因为若 $p_s=O(I)$ 可直接取界，否则由 $a_s^3=C_s p_s$ 取差商。此处 $\nu I<1/12$，即使 $p_s$ 早于 $I$，两侧 $a_s,b_s$ 的首部也须各自相同。确实 $C_s,p_s$ 同首部时 $a_s^3$ 同首部，$b_s a_s^3\sim13 B_s^\circ$ 使 $b_s$ 同首部。若两侧均为第二行，$p_s,z_s$ 同阶，按上段相同的比值论证或直接取界，同样有 $\Delta z=O(I,\Delta C/C)$。

故 $\Delta(a^3),\Delta(b^2)=O(C I,\Delta C)$。由第 9 式可把 (2) 加强至 $\Delta C=o(C I)$。具体地，6 至 9 权的单侧模 13 项全能用 $a^3,b^2,Ca$ 的倍数表示。混合项另有 $C$ 乘正权项，取差后也至多 $O(C I,\Delta C)$。这些项各带 $t$，而 $13=o(C)$，故可吸收。

若 $p=0$，(1) 直接给 $\Delta p\asymp I$。若 $p\ne0$，两侧均为第一行。由 $\Delta C=o(C I)$ 及 $a_s^3=C_s p_s$，在 $I$ 层
$$
 \Delta B^\circ/B_+^\circ=2\Delta p/(3p)=9\delta .
$$
此处 $b_s^3/13$ 是小量，差为 $o(I)$。故 $\Delta p/p=\delta/2$，(1) 第二行给 $p=7$，仍有 $\Delta p\asymp I$。两种情况均 $H\ne0$。

现 $\Delta d_6=C(3\Delta p+6\Delta z)+o(C I)$。若含第一行，则 $\Delta z=o(I)$，由上述差商及 $z=o(p_s)$ 或混合情形的直接界得到。若均为第二行，则 $c/5\le\nu I<1/12$，$a_s^3\sim3b_s^2$。在 $p_s\asymp I$ 时 $\Delta z\sim\Delta p/3$，合计系数为 5。若 $p_s$ 更早，差商给
$$
 \Delta z=(z_+/p_+)(-2/3)\Delta p+o(I),
$$
合计系数 $3-4/3$ 仍非零。这证明了 (3)。

据此，由前篇 (3)
$$
 j_o/j_6\asymp t I \ \text{且首方向为 } (1,-2).
$$
10 至 13 权的普通项仍按上述单侧单项式取差，第 13 权另有 $t^{13}\delta^{13}$。若 $c\ge5/9$，这是 $O(13t^{11}I)$。若 $c<5/9$，$\Delta p\asymp I$ 给 $\nu I\ge c/5$，故 $\delta^{13}=o(C I)$。这两种情形它都更晚。另一方面，由前篇 (1)、(2)，
$$
 q_6\asymp t,\quad q_o/q_6\asymp I,\qquad
 e_6\asymp t^3/13,\quad e_o/e_6=c_0 D_0(1,1)+o(D_0,tI)
$$
其中 $D_0=\delta^{13}-\Delta\beta=13 k/t^2$ 且 $c_0$ 为单位。确实 $A+D$ 是单位，低次 $M$ 的奇部是 $O(13t I,t^2 I)$，普通 13 权余项取奇部后在此归一化下为 $O(13 I)$，且 $13=o(t)$。因此 $D_0=o(I)$，无需假设 $\delta^{13}$ 和 $\Delta\beta$ 的首部不抵消。

在 $4w^2j-4we+q=0$ 的偶坐标中 $j_6 q_6/e_6^2\asymp13^2 C$ 是小量。故只有两种平衡。
* $w\asymp q_6/e_6$ 时，$e_o/e_6$ 必须与 $q_o/q_6$ 有相同首部，然而前者为 $o(I)$。
* $w\asymp e_6/j_6$ 时，$e_o/e_6$ 必须与 $j_o/j_6$ 有相同首部，因为 $13^2 C I=o(t I)$。若 $D_0$ 早于、同阶或晚于 $t I$，由前式均不可能。

### 2.2 $k=o(I)$

若 $p=0$，(1) 给 $\Delta p=\Delta b+o(I)$。若 $c\ge2/3$，由表均在第三行且 $U=O(V)$。两侧 $b$ 首部比是三次单位根。若不同，则 $\nu I\le1/3$，若严格更小，(1) 第三行迫使 $\delta=o(I)$，矛盾。故 $\nu I=1/3$。由 (2)，两侧 $C$ 相差 $o(V^2)$，故 $p_s=C_s^2/b_s^3$ 的差是 $o(I)$，与 $\Delta p=\Delta b+o(I)$ 冲突。若 $b$ 首部相同，用
$$
 \Delta(b^3)/13=(\Delta(b a^3)/13-\Delta B^\circ)/3
$$
得 $\Delta b=O(V I)$。此处 $U=O(V),V^3\asymp13$。由 (2) 得 $\Delta a=o(I)$，(1) 随即给各差全为 $o(I)$，矛盾。

以下 $c<2/3$，两侧 $C_s$ 首部相同。若表中第一行同第三行混合，$p=0$ 且 $\Delta p$ 早于两侧 $a,b$，则 (1) 的 $\Delta p=\Delta b+o(I)$ 及第三行矛盾。故两侧同型。此时 $p_s$ 比两侧 $a_s$ 早，$a_s$ 又比 $b_s$ 早。若 $\nu I<\nu U$，则 $\Delta a,\Delta b=o(I)$。若 $\nu I\ge\nu U$，两侧 $p_s$ 首部相同，$a_s^3=C_s p_s$ 使 $a_s$ 的首部比为三次单位根。若比为 1，同第 2.1 节的差商和 (2) 给 $\Delta a,\Delta b=o(I)$。

凡 $\Delta a,\Delta b=o(I)$ 的情形，(1) 第三行给 $\delta=o(I)$，第一行给 $\Delta B^\circ=o(I)$，第二行给 $\Delta p=o(I)$，与 $I$ 定义冲突。故只剩非平凡三次单位根。第一行时 $b_s a_s^3$ 首部相同会使 $b_s$ 首部相同。第二行时若 $v<1/3$，$a_s^3\sim 3 b_s^2$ 也迫使比值为 1。若 $v=1/3$，由 $b_s^3$ 和 $13 B_s^\circ$ 的首部两侧分别相同，$b_sa_s^3$ 的首部同样必须相同。因此只有第三行可能，即
$$
 2/9<u<1/3,\quad v=1/3,\quad
 I\asymp\Delta a\asymp U\asymp\delta,\quad \Delta b\asymp V .\tag{4}
$$
此处 $\delta\asymp I$ 还用了 (1) 的第三行。

## 3. 非平凡三次单位根

此处重新取 $\eta_*=t^{13}\delta^{13},\xi_*=\xi^{13}$。因 $u>2/9,\ v=1/3$，第 13 权以上的普通模 13 齐次项都晚于 $13I$。事实上 $13/9>1+u$。因此可直接不加 $\beta$ 修正，$k$ 也相应指 $t^2\delta^{13}/13$。这里 $H=11$, $l_4\equiv1$，$(l_2+2l_4)/t\equiv3$。用前篇 (1)、(3)，
$$
 q_6/t\equiv6,\quad e_6\sim\Sigma\asymp t^3/13,\quad
 j_o/j_6\asymp tV/U\ \text{且首方向为 } (1,-2).
$$
确实 $\Delta d_6\sim6\Delta(b^2)$，$3u>2v$。7 至 12 权的模 13 项赋值都大于 $2/3$，另两项 $g,t^{13}\delta^{13}$ 至多为 $O(13 t^{11} I)$。由 $\nu\delta>2/9$，有 $k=o(t I)$。普通 13 权以上奇部由第 1 节估计，故 $\gamma=O(k,t^2 I)$。具体地，余式第 7 次从 13 权开始，提取 $13 I$ 后才有普通奇余项。依 (1) 的最后一行保留下一整权，$\Delta h_{11}/13=O(t I)$。解 11、12 权得 $l_1=O(t^2 I)$。而
$$
 B_5\sim t^2\Delta a/2,\qquad B_3+2B_5=o(t^3 I).
$$
第二式因二阶的 $Y^4/(X-1)^2$ 在该组合精确消失，三阶含 $\Delta b=o(I)$。故
$$
 q_o=O(t^2 I),\qquad q_3+2q_5=O(t^3 I).\tag{5}
$$

### 3.1 消去整个第 13 权

取 $\rho=-10/3\equiv1$，则
$$
 (e_3-\rho e_5)/e_6=2t^2\Delta a+O(13t I)+o(t^2 I).\tag{6}
$$
此处保留 $\rho$ 的精确值。将 $\rho$ 强行取为 1 可能在 $\ell$ 很大时丢失精度。以下给出精度理由。

* 首先分离 $\xi^{13}M,\eta^{13}X^{13}M$ 两项。前者除以 $N$ 后贡献 $\Sigma\pi(M)$，$M_5=O(13t I)$，$M_3=2t^2\Delta a+O(13t I)+o(t^2 I)$。后者在除 $t^{13}$ 后，只需保留 $\delta^{13} X^{13}Y^3$ 模 $Y^8$ 的余式，误差 $O(t\delta^{13})=o(13t I)$。$g/t^{13}=O(\delta^{13},13I)=O(13I)$。对 $g$ 的响应取 $-\Psi$ 模 $Y^4$，其中 $\Psi$ 可以使用真实值。$S,B$ 的变化带 $t^2$，$g$ 的高阶变化也满足所需界。
* 普通项在 $G$ 中权 9 至 12 的溢出被 $Y^4$ 整除，至 13 权被 $Y^3$ 整除。说明后者时，用 $G$ 等于平方根负幂尾乘 $-2S$ 的多项式部分。若溢出项总权为 $i\ge9$，在任一端极点阶至多 $i-8$，配对的 $S$ 项权 $j\le13-i$，零点阶至少 $8-j$。乘积无极点且两端零点阶都至少为 3。加回例外项只在 13 权增加 $X^{13}Y^3,Y^3$ 的同型项。
* 计算除以 $B$ 的余式时，可先用 $h_9/(13t)$ 整把第 9 权记作有效第 10 权。$G/(13t^{10})$ 普通项的第 0、1 层分别被 $Y^6,Y^5$ 整除，故完整商对应被 $Y^2,Y$ 整除。$B$ 的二阶、三阶变化被 $Y^2,Y$ 整除。因此扣去除数修正后，至第 12 权的余式为零，13 权的余式仍被 $Y^3$ 整除。普通项的奇差在第 14 权起为 $O(13t^{14} I)$，因为 $\Delta h_9/(13t)=O(t I)$，$B$ 的奇扰动带 $I$，其余项用第 1 节整除性即得。
* 于是第 13 权除以 $t^{13}$，所有上述奇部在模 $Y^4$ 后都落在 $X Y^3$ 和 $\Psi$ 奇部生成的两列内，误差至多 $O(13t I)$。后一列第 7 次为单位，用之消去前一列第 7 次。由于 $g/t^{13}=O(13 I)$，$\Psi$ 可换成相差 $O(t)$ 的 $H_1$，其中 $H'_1=13Y^{12},H_1(0)=0$。仿射坐标的缩放与平移分别是 $1+O(t),O(t)$。$H_1$ 模 $Y^4$ 的余式等于 $H_1(1)(35X-35X^3+21X^5-5X^7)/16$，因为两端的值和前三阶导数相同。$H_1(1)$ 是单位。消去 $XY^3$ 中的第 7 次后精确得到 $6X^5/5-4X^3+6X$。取第 3 次减 $-10/3$ 倍第 5 次后只剩第一条中的低六次式和余项，得到 (6)。

### 3.2 末步矛盾

仍有 $j_6 q_6/e_6^2\asymp13^2 C$。若 $w\asymp e_6/j_6$，则由 (5)，$e_o/e_6$ 必须与 $j_o/j_6$ 有相同首部，因为 $13^2 C\cdot t I=o(tV/U)$。然而其第 3 次减 $\rho$ 倍第 5 次由 (6) 是 $o(tV/U)$，与 $(1,-2)$ 首方向不合。故 $w\asymp q_6/e_6$。从偶坐标和奇坐标得到
$$
 \frac{e_o}{e_6}=\frac{q_o}{q_6}+O(13^2 C\cdot t V/U)
                 =\frac{q_o}{q_6}+o(13t I).
$$
由 (5)、(6) 和 $\rho+2$ 是单位，
$$
 q_5/t^2=O(t I,13 I).\tag{7}
$$

若 $\ell<1/2$，则 $13=o(t^2)$，故 $(e_3+2 e_5)/e_6$ 的首部需要再看 $e_5$。由前篇 (2) 的精度，$e_5/e_6=O(\delta^{13},13I,13t I)+o(t^2 I)=o(t^2 I)$，因为 $\delta^{13}=o(13 I)$。所以
$$
 (q_3+2 q_5)/q_6\sim 2 t^2\Delta a .
$$
但 (7) 给 $l_1\sim t^2\Delta a/4$。代入 $q_3+2q_5=2(l_2+2l_4)l_1-l_4^2(B_3+2B_5)$，左边比值应为 $t^2\Delta a/4$ 的首部，矛盾。

若 $\ell\ge1/2$，则 $tI,13 I,I^2,p_s I$ 都是 $o(V)$。最后一项用 $3u-v>v$。单侧表给
$$
\begin{aligned}
 6\delta+2\Delta a+2\Delta b&=o(V),\\
 \Delta h_{12}/13 &=6\delta+12\Delta a+4\Delta b+o(V).
\end{aligned}\tag{8}
$$
第一行用 $\Delta h_{11}/13=O(t I)$。第二行的 $4$ 来自 $9-3\cdot6$，因 $(-6a^3-3b^2)R/13=(-6a p_s-3b)B_s^\circ$，其中 $a p_s=o(V)$。

与前篇 (8) 相同方法，记 $W=\Delta h_{11}/(13t),\ T=\Delta h_{12}/13$。在 $H=11$ 时输入 $-2P_{11},-2P_{12},C_H$ 的 $k/t,l_1/t^2$ 响应分别为 $(11,9),(3,5),(0,7)$。故
$$
 k/t=11W+3T+o(V),\quad l_1/t^2=9W+5T+7\Delta a+o(V).
$$
精度理由是 $W=O(I)$，$H$ 的实际偏差 $h_{10,s}/13-11=O(p_s,U,V,13)$，乘 $I$ 后晚于 $V$。其余高权奇修正为 $O(t I)$，13 倍系数误差为 $O(13 I)$。又 $k/t=o(V)$，故消去 $W$，以 $l_4\equiv1$ 得
$$
 q_5/t^2=11 T+7\Delta a+o(V)=9\Delta b+o(V).
$$
最后一步用 (8)。该项恰在 $V$ 层，违反 (7)。这完成了 (4) 的排除。

## 4. 核验与范围

[shift169.py](shift169.py) 以有理数、模 169 和特征 13 三种算术核对局部系数、交叉修正和特殊位置。运行日志见 [shift169.log](shift169.log)。在 MF-01 目录运行

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_gate/shift169.py
~~~

连同[前篇](SHIFT169.md)，本地推导已覆盖 169 分有限端点三重根的纯中心移动方向。脚本只核对代数系数，赋值推理及整个覆盖仍待独立审读。
