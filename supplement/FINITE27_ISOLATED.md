# 180 分孤立三次式 $D=(X^2-1)(X+3)$

2026 年 12 月 15 日。本地推导，未外审或形式化。沿用 [FINITE27_REGULAR 第 3 节](FINITE27_REGULAR.md) 的记号，$\lambda=\lambda_1$，$T=X+1$。此处 $D(0)\ne0$，$D(1)=0$ 是单根，故 $\gamma=O(13,\lambda)$。写
$$
 S=X^{13}\widehat D+U,\qquad W=T^{12},\qquad K=(W_{-1}D^2)\bmod X^{13}.
$$
$K,W$ 在商及余式的两条线性行分别为 $(11,9),(0,0)$。因 $\gamma^2$ 更晚，故 $\lambda$ 严格早于 13，$\kappa=13/\lambda$ 为小量。由前篇估计 $U,M-\widehat D^2=O(\lambda)$。

## 1. 一个额外的一阶条件

设 $U/\lambda,(M-\widehat D^2)/\lambda,\gamma/\lambda$ 的剩余值依次为 $V,R,c$。比较 $S^2=P$ 在 13 次及以上的系数，并用 $(X^{26}-1)/T=(X^{13}-1)W$ 模 13，得
$$
 2DV=X^{13}R+c+W.
$$
在 1 代入有 $R(1)=-c-2$。又由端点一次条件得 $\widehat D(1)=O(\lambda)$，故常数条件给 $R(1)+1/2+c/2=0$，即 $c=-3$。模 $X^{13}$ 求逆得 $V$，再有 $R=2X^2+9X+4$。

## 2. 五个小量没有共同方向

取 $\widehat D-D$ 的三个系数、$\lambda,\kappa$ 的最早层，记其首向量为 $(d_0,d_1,d_2,h,k)$，写 $d=d_0+d_1X+d_2X^2$。因为 $\lambda\kappa=13$，所有纯 13 倍项严格更晚。设 $S_*=X^{13}D,\ B_*=\lfloor\sqrt{S_*}\rfloor$。开方的两个一次变化为
$$
 S_1=X^{13}d+hV,\qquad B_1=\lfloor S_1/(2B_*)\rfloor .
$$
在 7 至 12 次上，$G/\lambda$ 的基点为 $W$ 的相应段，一次变化为
$$
 G_1=hV^2-kK\bmod X^{13}.
$$
理由是低 13 项中 $S^2$ 仅有 $U^2$，$-P$ 给出 $-13K+\lambda W$，$M$ 及常数不在这一段。$13\gamma/\lambda$ 及含额外小量的 $\kappa$ 项均更晚。

取未缩放的余式投影 $\eta$，其基点是 $\pi(D^2)$，一次变化来自
$$
 2Dd+h R+h(W\bmod B_*)
$$
及投影中 $[X^7]B/2$ 的变化。取商时则按 $G/\lambda$，其基点为 $W/B_*$ 的商，一次变化由 $G_1-\lfloor W/B_*\rfloor B_1$ 除以 $B_*$ 给出。只在对商平方作投影时去掉商常数。$\bar j$ 与 $\bar\eta$ 不平行，故 $q=\pi((L/\lambda)^2)$ 与 $\eta$ 的平行式误差为 $O(\lambda^2)$，可用于当前层。

端点一次条件、$J_7$、归一化后的两条线性行、$q_2\eta_1-\eta_2 q_1,\ q_3\eta_1-\eta_3q_1$ 的矩阵依次为
$$
 \begin{pmatrix}
 3&3&3&3&0\\6&7&1&0&0\\0&0&9&12&2\\
 10&3&8&3&4\\5&8&9&9&6\\0&0&4&8&4
 \end{pmatrix}.
$$
秩为 5，与首向量非零矛盾。核对见 [verify_finite27_isolated.py](verify_finite27_isolated.py)。
