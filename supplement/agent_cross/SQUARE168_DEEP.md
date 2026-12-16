# 168 分偶平方内层，两个非零端点再次相合

2026 年 12 月 15 日。接 [SQUARE168](SQUARE168.md) 第 3 节第三行。在当前的内层取尺度使 $a=1,\ k=1-\delta$，$\delta\ne0$ 是小量，$\bar T=0,\ \bar U=\bar\Gamma=0$。故 $\bar N=X^2,\ \bar W=X^{14}-X$。本篇不借用低端 13 阶条件。

## 1. 再次缩放

令 $Y=X-1,\ M(Y)=N(1+Y)$，$m_0=M(0)$ 为单位。减去一个常数后
$$
 \Psi=Y^{14}(Y+\delta)^{12}M(Y)+\Gamma K_*(Y),\qquad
 K_*=K_\delta-Y^{13}(Y+\delta)^{12},\quad
 K_\delta'=13 Y^{12}(Y+\delta)^{12},\quad K_\delta(0)=0.
$$
这是 [SQUARE168 式 (1)](SQUARE168.md) 的直接代入，因 $U+\Gamma=-\delta m_0$。取 $\xi$ 赋值为 $\min(\nu\delta,\nu\Gamma)$，令
$$
 y=Y/\xi,\quad d=\delta/\xi,\quad \tau=\Gamma/(\xi m_0),\quad
 \mathcal M=M(\xi y)/m_0,\quad
 \mathcal W=W(1+\xi y)/(\sqrt{m_0}\xi^{13}),\quad
 \Phi=\Psi/(m_0\xi^{26}).
$$
平方根取使 $\mathcal W_{13}\equiv1$ 的符号。则
$$
 \Phi=y^{14}(y+d)^{12}\mathcal M+\tau\big(K_d-y^{13}(y+d)^{12}\big),\qquad
 f=\mathcal W^2-\Phi,\quad [Y^j]F=m_0\xi^{26-j}f_j . \tag{1}
$$
$\mathcal W$ 整。写 $W(1+Y)=Y^{13}D_*+B$，$\deg B\le12,\ \bar D_*=1+Y$。按 13 至 25 次有
$$
 2D_* B\equiv\sum_{j=0}^{12}[Y^{13+j}](\Psi-B^2)\,Y^j\pmod {Y^{13}}.
$$
从零迭代，保持 $[Y^j]B=O(\xi^{13-j})$，因为 $\Psi$ 的对应系数有同一下界，$B^2$ 的项亦然。右侧对 $B$ 的差商是小量，迭代收敛到实际小解。故 (1) 合法。$F_{11},D_9$ 仍按 $X$ 的幂次，$Y$ 平移到 $X$ 对 3 至 12 次是整三角可逆运算。在 3 至 12 次有非零首部时，因 $b_3,b_5$ 为小量，首部的 $X^{11},X^9$ 系数必须为零。

若 $\nu\Gamma<\nu\delta$，取 $\xi=\Gamma/m_0$，则 $\bar\Phi=y^{26}-y^{25}$。13 至 26 次给唯一的首一 13 次根，$f_{12}\equiv7$。回缩后只有 $Y^{12}$ 到达首层，第 11 次非零，矛盾。所以 $\nu\Gamma\ge\nu\delta$。以下取 $\xi=\delta$，令 $\zeta=\nu\delta$。模 13 时，除去 $\mathcal M-1$ 的小量，有
$$
 \bar\Phi=y^{14}(y+1)^{12}+\bar\tau y^{13}(1-(y+1)^{12}).
$$
由开根计算，
$$
 \bar f_{12}=7\tau^{14}+7\tau^{13}+6\tau^2+6\tau,\qquad
 \gcd(\bar f_{12},\bar f_{11})=\tau(\tau+1)^2.
$$
若二者不同时为零，回缩只可能有 $Y^{12},Y^{11}$ 两列。它们的 $X^{11},X^9$ 行独立，矛盾。故 $\bar\tau=0,-1$。

## 2. $\tau$ 是小量

把 $\mathcal M_1,\mathcal M_2,\mathcal M_3,\tau$ 作为独立的解析参数，$\mathcal M_0=1$。在 $\bar\tau=0$ 时，$\overline{\mathcal W}=y^7(y+1)^6$。由 $\mathcal W^2-\Phi$ 的 13 至 32 次方程唯一解出 $\mathcal M_4,\mathcal M_5,\mathcal M_6$ 以及 $\mathcal W$ 的 17 项。雅可比先用 30 至 32 次解三项，再取乘 $2y^7(y+1)^6$ 的 13 至 29 次，均三角可逆。令 $\tau=0$，取首三项给出的平方根截断 $D=\sqrt{\mathcal M}\bmod y^4$，则 $\mathcal M=D^2,\ \mathcal W=y^7(y+1)^6D$ 是精确解。所以所有 $f_j$ 都含 $\tau$。而 $f_{12}/\tau$ 在原点降为 6。上述导数可从第 1 节多项式读取，因 $\mathcal M_1,\ldots,\mathcal M_3$ 为零时首一 13 次根和 $\mathcal M=1$ 已给出高式的解析解。故首层只有 $Y^{12}$，仍不可能。

## 3. $\tau\equiv-1$ 的新矩阵

写 $q=-1-\tau$，则
$$
 \Phi=y^{13}(y+1)^{13}\mathcal M+q y^{13}(y+1)^{12}-(1+q)K_1 .
$$
设 $\epsilon=\min(1,\nu q)>0$。令 $A=13,\ B=-q/2,\ C=\delta$，并令
$$
 v_i=(-1)^{i-1}(A/i+B),\quad
 L_j=\sum_{i=1}^{j-1} v_i v_{j-i}+2C v_{j-1},\qquad 3\le j\le12 .
$$
将 $f_j$ 回缩至 $Y$，有
$$
 \frac{[Y^j]F}{m_0}=\delta^{26-j} L_j+
 \delta^{26} [Y^j]\frac{1}{4(1+Y)^2}
 +o_\nu\!\left(\min\{(26-j)\zeta+\epsilon+\min(\epsilon,\zeta),\,26\zeta\}\right). \tag{2}
$$

证明这一精度如下。写 $\mathcal W=y^{13}D+E$，$\deg E\le12$。有 $\bar D=1$，$[y^i]D=O(\delta^i)$，并且 $D(Y/\delta)$ 降为 $1+Y$。先固定实际的 $D,\mathcal M$。13 至 25 次对 $E$ 的方程线性主部为乘 $2D$ 后模 $y^{13}$，余下是 $E^2$ 的高项。作形式计算时将 $\mathcal M_i,D_i$ 赋权 $i$，其中 $\mathcal M_0=1,\ D_0$ 为单位。在模 $(13,q)$ 时，
$$
 E\equiv(\mathcal M-1)/(2D)\pmod {y^{13}}
$$
到权 12 为止。因为右边每个 $y^i$ 的系数至少有 $i$ 权，平方的高项至少有 13 权。除去这部分，$E_i$ 关于 $(13,q)$ 的一次项在其余参数取剩余基点后正是 $v_i$，$1\le i\le12$。确实
$$
 [y^{13+i}]\Phi\big|_{\mathcal M=1}=
 \binom{13}i-\frac{13}{13+i}\binom{12}i
 +q\left(1-\frac{13}{13+i}\right)\binom{12}i .
$$
常数 $E_0$ 的对应一次项为零。

因此 $E_i$ 可写成 $[(\mathcal M-1)/(2D)]_i+v_i$ 加 $O(\delta^{13})+o_\nu(\epsilon)$，约定 $v_0=0$。$f_j=[y^j]E^2$，因 $\Phi$ 无低项。两个 $v_i$ 相乘给 (2) 的和式。混合项中只有 $i=1$ 的几何项 $\delta(1+o(1))$ 能贡献，给 $2Cv_{j-1}$。两个几何项相乘回缩后为 $\delta^{26}$ 乘
$$
 \frac{((1+Y)^2-1)^2}{4(1+Y)^2}
$$
的系数，3 次起正是 (2) 中所列。所有误差均严格高于所用层。

在 $\epsilon+\min(\epsilon,\zeta)$ 层，$L_{12},L_{11},L_{10}$ 的形式为
$$
 \begin{pmatrix}
 12&2&11&2&11\\
 5&11&8&10&3\\
 6&2&6&8&9
 \end{pmatrix}
 \begin{pmatrix}CA\\ CB\\ A^2\\ AB\\ B^2\end{pmatrix}. \tag{3}
$$
若 $\zeta<\epsilon$，前两列在前两行已可逆，故前两行有非零。若 $\zeta\ge\epsilon$，三行也不能同为零。在共同尺度上 $A,B$ 不全零。若 $A=0$，取 $B=1$，前两行对 $C$ 无共同根。若 $A=1$，第一行与另两行对 $C$ 的结式关于 $B$ 互素。这些检查见 [sq168deep.py](sq168deep.py)。

## 4. 平移后的两种三列组

取 (3) 首个非零行的下标 $j_0$。若 $j_0\ge11$，则根据 (2)，在 3 至 12 次的共同首层只用
$$
 a_0=Y^{12},\qquad b_0=Y^{11},\qquad
 V_0=(1+Y)^{-2}\bmod Y^{13}\equiv X^{11}.
$$
因为低于 $j_0$ 的 $L_j$ 项回缩后至少多 $\zeta$。更高幂的行即使在表中消去也可保留；此时保留它们的实际系数，不能假设它们的误差也晚于 $j_0$。若 $j_0=10$，则 $\epsilon\le\zeta$，所以 $2\epsilon+16\zeta<26\zeta$，首层只用 $a_0,b_0,c_0=Y^{10}$。两组的列在所用范围内各自独立，故所取首部非零。等价地，若 $j>j_0$，在 (2) 中可先把这些项从完整系数里减去 $V_0$ 方向，再保留剩余的实际值。

按 $X^{11},X^9$ 取行，列 $a_0,b_0,c_0,V_0$ 分别给 $(1,1),(1,3),(0,3),(1,0)$。两组的核分别由 $-3a_0+b_0+2V_0$ 和 $3a_0-3b_0+2c_0$ 张成。按 [SQUARE168 第 1 节](SQUARE168.md) 的归一，这两个方向的 $i,l$ 都非零，$jl-2in$ 依次为 9、4。因 $\bar W=X^{14}-X$，该文式 (4) 适用，两者均矛盾。故这张图没有解。

在 MF-01 目录运行 python -B agent_cross/sq168deep.py 可复算第 1、3、4 节的剩余式与冲突。
