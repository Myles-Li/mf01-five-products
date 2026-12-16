# 169 分无穷远偶平方，内层两根同时撞上端点

2026 年 12 月 15 日。本地推导和精确计算，未外审或形式化。接 [内层 25 次项](SQUARE169_OUTER.md) 和 [两根分离](SQUARE169_COMB.md)。本篇证明在这个位置必有 $\bar T=0$。参数 $g$ 只要求非零及前篇的赋值条件。方法借鉴 [有限图的平方根截断](agent_cross/DROP_C169.md)，这里多了高次尾和独立的缩放，需另证。

## 1. 坐标和截断

若 $T$ 是单位，前篇给出 $\overline{T+z^2}=0,\bar H=0$。改取 $\rho=Z$ 使 $z=1$。写 $s=\rho^2,\ Y=X^2-1$。于是
$$
 \Psi=((X-H)^2-1)^{13}N+\gamma H_1(X-H),\quad
 \bar N=Y,\quad \bar W=Y^7,\qquad \nu\gamma>0,\quad\gamma\ne0 .
$$
$\nu(13)=1$，$O_a$ 指各项赋值至少为 $a$，$o_a$ 指严格更高。$F=W^2-\Psi$ 至多 12 次，$F_{11}=0$，且
$$
 F_9/2=sF_7-(B_3/\rho)F_{10}+(B_3-B_5)F_{12}/\rho^3 .\tag{1}
$$
这里的 $B_3,B_5$ 是外层八次根的降幂系数。$W_{16}=s,W_{15}=0,W_{14}=1$，还有 $W_{13}=s\mathcal A$。如 [外层第 3 节](SQUARE169_OUTER.md)，由 $J_7=0$ 解出 $\mathcal A$，它是整解析函数，反射 $X\mapsto-X$ 时变号，故若 $W$ 的其他奇项为 $O_a$，则 $\mathcal A,B_3/\rho^3,B_5/\rho^3$ 也为 $O_a$。

在给定剩余点取局部参数
$$
 N=B D^2+R_5X^5+R_6X^6,\quad B=X^2+rX-C,\quad D=d_0+d_1X+d_2X^2 .
$$
$\bar C=\bar d_0=1$，其余参数降为零。七个微分列为 $X,-1,2Y,2XY,2X^2Y,X^5,X^6$，可逆。记
$$
 k=r+2H,\quad d=1-H^2-C,\quad A=d+kX,\quad (X-H)^2-1=B-A .
$$
固定 $s,k,d$，用 $H=(k-r)/2,C=1-H^2-d$。取
$$
 \widehat W=D\sum_{a=0}^7 b_a A^a B^{7-a},\qquad
 b_a=(-1)^a\binom{13/2}{a},\quad U=W-\widehat W .
$$
$b_1,\ldots,b_7$ 都含 13。恒等地
$$
 \Psi-\widehat W^2=
 D^2\sum_{a=8}^{14} e_a A^a B^{14-a}+
 (R_5X^5+R_6X^6)(B-A)^{13}+\gamma H_1(X-H),\tag{2}
$$
其中 $e_a=(-1)^a\binom{13}a-\sum_{j=0}^7 b_j b_{a-j}$，越界 $b_j$ 记零。$e_8,\ldots,e_{14}$ 模 169 分别为 $104,130,117,91,13,168,0$。末项只用到被 169 整除。

## 2. 同时控制偶部与奇部

以 $U$ 的 17 个系数和 $R_5,R_6,\gamma,r,d_0,d_1,d_2$ 为未知数，用 $F_{13},\ldots,F_{32}=0$ 及 $W_{13},\ldots,W_{16}$ 的四条规定，共 24 式。剩余雅可比可逆。先由 31、32 次项恢复 $R_5,R_6$ 的变化，再由 14 至 30 次项借乘 $2Y^7$ 恢复 $U$，第 13 次项恢复 $\gamma$，最后四列取 $7XY^6,Y^7,XY^7,X^2Y^7$ 在 13 至 16 次的系数。故在完备赋值域中局部解唯一。若 $k=0$，反射使 $\gamma$ 变号，必为零，矛盾。

令
$$
 \begin{gathered}
 m=\nu k<\infty,\quad n=\nu d,\quad t=\min(m,n),\quad
 A_0=1+8t,\quad C_0=1+7t+m,\quad D_0=13m,\\
 \beta=1+m,\quad \omega=\min(C_0,D_0),\quad
 \eta=\min(\beta,\omega),\quad \lambda=\min(A_0,\omega+\eta).
 \end{gathered}
$$
允许 $n=\infty$。有
$$
 r,d_1=O_\eta,\qquad \gamma,R_5,U_{\rm odd}=O_\omega,\qquad
 R_6,U_{\rm ev}=O_\lambda .\tag{3}
$$

为证明 (3)，在此范围内估计方程。$\lambda+\eta>\omega,\ \omega+\eta\ge\lambda,\ 13n+\eta>\omega$，这些由 $A_0+\beta>C_0$ 以及定义直接得出。$H=O_m$，$\widehat W$ 奇部为 $O_\eta$。在 (2) 中先减掉 $e_{13} d^{13}BD^2$，这至多六次，不进 24 式。其余部分偶部为 $O_\lambda$，奇部为 $O_\omega$。具体说，第 8 到 12 项中 $A^a$ 的奇部为 $O_{(a-1)t+m}$，$A^{13}$ 的混合项多一个 13，第 14 项系数含 $13^2$。$(B-A)^{13}$ 的奇部至少为 $\min(1+m,13m)\ge\eta$ 阶，$H_1(X-H)$ 的偶部也有此界，因其模 13 是 $(X-H)^{13}$。$2\widehat W U+U^2$ 也满足上述偶、奇界。

因此前二十行的误差按偶奇为 $O_\lambda,O_\omega$，最后四行的奇误差为 $O_\eta$，偶误差只需是小量。取 $s=k=d=0$ 的特征零基点的雅可比作为固定迭代矩阵。前二十行中关于 $r,d_0,d_1,d_2$ 的导数精确为零，且整个矩阵按奇偶分块。故其逆保持所需各界。由零修正开始作固定雅可比迭代，保留 (3)，收敛到局部唯一解。特别地 $W_{\rm odd}=O_\eta$，$W_{13}/s=O_\eta$。

## 3. 第一个奇层

取 $B_e=X^2-C,\ D_e=d_0+d_2X^2$。因 $F$ 至多 12 次，模 $B_e^7$ 取余正好得到 $F$ 本身。看奇部至 $\omega$ 阶，可以丢掉 $2\widehat W U+U^2$。事实上 $\widehat W-D_e B_e^7$ 的偶部为小量，奇部为 $O_\eta$，与 $U$ 的乘积奇部为 $o_\omega$。同理 (2) 中 $R_5,R_6$ 所乘的 $(B-A)^{13}$ 可换成 $B_e^{13}$，取余后消失。低项 $e_{13}d^{13}BD^2$ 的奇部也为 $o_\omega$。首一除法全程保整，且 $B_e$ 保持奇偶。

写 $A^a\bmod B_e=\alpha_a+\zeta_a X$。由 (2) 在 $\omega$ 阶，$-F$ 奇部只剩下列三列的余式，系数依次为 $e_8\zeta_8,e_{13}k^{13},\gamma$ 在该阶的值，
$$
 XY^6,\qquad X^{13}Y,\qquad X^{13}\quad\bmod Y^7 .
$$
这里第八项另有 $B_e^6$，故只需 $A^8$ 模 $B_e$ 的余式。$F_{12},F_{10}$ 为 $O_\lambda$，由 (1) 知 $F_9=o_\omega$。第 13、11、9 次三行分别为 $(1,6,1),(7,5,0),(2,9,0)$，矩阵可逆。故
$$
 D_0>C_0,\qquad \nu\zeta_8>7t+m,\qquad \nu\gamma>\omega .
$$
若 $n<m$，$\zeta_8$ 的首项为 $8d^7 k$，矛盾。因此 $n\ge m$，$m>1/5$，$\lambda=\omega=A_0=1+8m,\ \eta=\beta$。设 $u=\overline{d/k}$。因 $\bar C=1$，
$$
 (u+1)^8=(u-1)^8\ne0,\qquad
 \overline{\alpha_8/k^8}=\overline{\zeta_9/k^9}=(u+1)^8 .\tag{4}
$$
在 $A_0$ 阶，$-F$ 偶部即 $e_8\alpha_8 Y^6$ 的首层。这里 $13n>A_0$，连低项也不出现，$R_6$ 列仍被取余消去。因此 $\nu F_{12}=A_0,\ \overline{F_{10}/F_{12}}=-6=7$。

## 4. 第九项

令 $\omega'=\min(1+9m,13m)$。到此精度有 $A_0+\beta>\omega',\ 2A_0>\omega'$。现在 $\widehat W-D_e B_e^7$ 和 $(B-A)^{13}-B_e^{13}$ 全部为 $O_\beta$。按第 3 节仍能消去 $U,R_5,R_6$。保留实际 $B_e,D_e$ 做整除，不能先把 $C$ 换成 1。第八、九项先把 $B,D$ 换成 $B_e,D_e$，误差严格更高，再分别将 $D_e^2 A^8,D_e^2 A^9$ 模 $B_e,B_e^2$ 取余。故 $-F$ 奇部模 $B_e^7$ 至此层只有四列
$$
 XB_e^6,\quad XB_e^5,\quad X^{13}B_e D_e^2,\quad H_1(X-H)_{\rm odd}.
$$
系数分别为 $h_6,\ h_5=e_9(d_0+d_2 C)^2\zeta_9,\ e_{13}k^{13},\ \gamma$。$h_6$ 含两项的贡献。第 10 至 12 项和第 13 项的混合项都严格更高，$e_{13}d^{13}BD^2$ 的奇部也一样。

取这四个系数的最小赋值 $\theta$。由 (4) 知 $A_0\le\theta\le\omega'$，且 $F$ 奇部为 $O_\theta$。再用 (1) 有 $F_9=o_\theta$。在 $\theta$ 阶按 13、11、9、7、5、3 次取四列，
$$
 \begin{pmatrix}
 1&0&6&1\\7&1&5&0\\2&8&9&0\\6&10&4&0\\2&3&8&0\\7&5&6&0
 \end{pmatrix}.
$$
前三行的核由 $(10,2,9,1)$ 张成。后面三行对它的值为 $(12,7,4)$。每个坐标都非零，故 $\theta=1+9m=13m$，即 $m=1/4$，且 $(F_7,F_5)$ 在 $\theta$ 阶正比于 $(12,7)$，比例非零。

## 5. 与末步不符

令 $\nu\pi=A_0$，将 $F$ 和 [前篇](SQUARE169_COMB.md) 中的末步参数 $o$ 同除以 $\pi$。这样做合法，因为末步三式对 $F,o$ 同次二次，(1) 为齐次一次。以下 $(i,j,l,n_5)$ 代表除后 $F_{12},F_{10},F_7,F_5$，$o$ 也指除后的参数。$i$ 是单位，$j/i\equiv7$。令 $\nu\mu=m$。新 $F$ 整，奇部为 $O_m$，$l/\mu$ 为单位，$W$ 的奇部以及 $W_{13}/s$ 都为 $o_m$。

这里 $c=W_{11}$ 可很小，需略改前篇第 2 节的证明。沿用 $P,Q,R$ 三行，$\mathcal C=Q+2R$，下标为 $s$ 次数。第一行常数项为 $-(4i-o)(12i-7o)/32$，二次系数是单位，所以 $o$ 整且 $\bar o=4\bar i$ 或 $12\bar i/7$。按 [有理数展开](verify_square169_collision.py) 有
$$
 \begin{aligned}
 Q_0&=-c(4i-5o)(4i-o)/80,\qquad Q_1=(4i-o)l+o_m,\\
 \mathcal C_0&=-c(4i-o)(20i-17o)/80,\quad
 \mathcal C_1=o_m,\qquad\mathcal C_2=8jl-4n_5 o+o_m .
 \end{aligned}
$$
奇行其余各层均为 $O_m$，因每项含奇系数。若取第二根，$\mathcal C_0$ 中 $c$ 的系数为单位，故 $c=o_{m+\nu s}$。此时 $Q$ 中 $s(4i-o)l$ 不能抵消。只剩第一根。由 $P$ 的单位导数得
$$
 o=4i+(16bi-8j)s+O_{2\nu s},\qquad b=W_{12}.
$$
将它代入 $\mathcal C_0+s\mathcal C_1$，常数和一次项精确抵消，余项为 $o_{m+2\nu s}$，因为 $\mathcal C_0,\mathcal C_1$ 的每项都含 $W$ 的奇系数。于是 $jl-2in_5=o_m$。这要求 $7\cdot12-2\cdot7=0$ 于特征 13，实际为 5，矛盾。

综上 $\bar T=0$。本篇未排除 $\bar H$ 或 $\bar z$ 为单位而 $\bar T=0$ 的情况。在 MF-01 目录运行 python -B verify_square169_collision.py 可重算两个雅可比、二项式系数、余式矩阵、末步恒等式与最后矛盾。
