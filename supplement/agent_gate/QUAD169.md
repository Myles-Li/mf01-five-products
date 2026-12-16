# 169 分原点二重根，内层偶二次式与非整的端点系数

2026 年 12 月 15 日。本地推导，未外审或形式化。沿用 [内层二重根](INNER169.md) 的符号。

**结论。** 该文第三种可能也被排除。结合 [两端单根的内层](PAIR169.md)，当 $\bar M=x^2(x^2+x+b_0)^2,\ b_0=6,10$ 时，必须有 $\bar z=0$，$\bar N$ 为常数项非零的二次平方。本篇不对剩余域次数和分歧指数加限制。

## 1. 坐标与三层大小

反设 $\bar z=0,\ \bar N=X^2+t,\ t\ne0$。内层归一化的 $\gamma$ 非整，$13\gamma,\gamma z^{12}$ 都是小量。对 $\rho$ 乘单位、对 $m_2$ 也乘一个剩余为 1 的单位后，可设
$$
 N=A D^2+R_5X^5+R_6X^6,\quad
 A=X^2+rX+1,\quad D=1+sX+k X^2.
$$
此处用于缩放的 $m_2$ 改记 $m$，其平方根为 $d$，$\bar d=b_0$，$N=M(\rho X)/(m\rho^2)$，$\gamma=g/(m\rho^3)$。理由是先将 $A$ 的常数、$D$ 的常数作为自由参数，基点切向量为 $1,X,2(X^2+t)(1,X,X^2),X^5,X^6$，线性无关。再用两个单位将常数各自规范为 1。各坐标 $r,s,k,R_5,R_6$ 仍都是小量。原式三次和四次系数给
$$
 s\sim \rho/b_0,\qquad \nu k\ge2\lambda,\qquad \lambda=\nu\rho .
$$
具体地，第 4 项为 $2k+s^2+2rsk+k^2$，第 3 项为 $2s+r(2k+s^2)+2sk$。先由第 4 项得 $\nu k\ge\min(2\lambda,2\nu s)$，第 3 项再给出结论。

写
$$
 v=13\gamma/25,\qquad \tau=\nu v\in(0,1),\qquad h=13/v.
$$
第一根记为 $Y$，仍有 $F=Y^2-\Phi$，$F_{13},\ldots,F_{32}$ 为零。把 $F$ 中的低次方向单独扣出，
$$
 F_*=F-(1+z^{26})N .
$$
取近似根 $Y_*=A^7 D$。同 [两端单根](PAIR169.md) 的第 1 节，用 14 至 30 次的方程解实际根减去近似根的差，在首层按 $(X^2+1)^7$ 取余。取
$$
 \mu=\min(13\nu r,\tau,\nu(\gamma z^{12}),\nu R_5,\nu R_6).
$$
确实，$Y_*^2=A^{13}A D^2$ 且 $A^{13}\equiv X^{26}+r^{13}X^{13}+1\bmod13$。$\mu<1$，因此乘法误差在 $\mu$ 层只有三种低方向和 $R_5,R_6$ 所给的高次方向。第 32、31 项迫使 $R_6,R_5$ 都晚于本层，$F_*$ 的本层便为
$$
 r^{13} X^{13} C - v X^{25} - \gamma z^{12} X^{13}\pmod{C^7},\quad C=X^2+1 ,
$$
这里和下文取层都表示将各项先除以同一个赋值为该层的尺度再降模。

第 11 项必须为零，而 $X^{13}C,X^{25}$ 除以 $C^7$ 的余式第 11 项分别为 5、7。第 13 项也为零，故 $r^{13},v$ 必同时在本层，$r^{13}/v\equiv4$。由
$$
 (4X^{13} C-X^{25})\bmod C^7=X^{13}+8X^9+7X^7+11X^5+3X^3+2X
$$
知 $\gamma z^{12}/v\equiv1$。因此
$$
 \nu z=1/12,\quad \nu r=\tau/13,\quad
 \theta=\min(\nu r,\nu s,\nu h)=\min(\tau/13,\lambda,1-\tau)\le1/14 .
$$

## 2. 取下一层的偶系数

以下 $o_\nu(a)$ 指赋值严格高于 $a$。除以 $v$ 后，$F_*$ 在各偶次上的下一层系数如下。
$$
 \begin{pmatrix} F_{12}\\ F_{10}\\ F_8\end{pmatrix}/v
 =
 \begin{pmatrix}6&12&5\\3&0&7\\6&9&3\end{pmatrix}
 \begin{pmatrix}r\\s\\h\end{pmatrix}
 +o_\nu(\theta). \tag{1}
$$
逐项核对的方法如下。

- 除以 $v$ 后，来自 $vX^{25}$ 的其余项至少含 $z^2$，故严格晚于 $\theta$。第 13 项的例外本身是奇式，且不影响 14 至 30 次的开方。$(X^2-z^2)^{13}$ 的中间项同样足够高。$A^{13}$ 的含 13 项仅需在 $r=0$ 保留。$Y-Y_*$ 的平方因 $\tau>\theta$ 也不影响计算。
- 基点除数是 $C^7$。置 $P_*=4X^{13}C-X^{25}$，$B_*=P_*\operatorname{div} C^7$，其中 $\operatorname{div}$ 表示普通多项式商。按 $r,s,h$ 一阶变动，偶部来自以下三列除以 $C^7$ 的余式，
$$
 4X^{14}-7X C^6 B_*,\qquad
 8X^{14} C-X C^7 B_*,\qquad
 C\sum_{i=1}^{12}\frac{\binom{13}i}{13}X^{2i}.
$$
前两列保留了除数 $A^7D$ 的变动。$r^{13}/v-4$ 是小量，其单独贡献为奇式，乘以 $r,s,h$ 时已严格晚于 $\theta$。
- 第 32、31 项仍迫使 $R_6,R_5$ 的赋值严格超过 $\tau+\theta$。更明确地，$Y-Y_*$ 在 $\tau$ 层是 $-v B_*/2$，次数至多 11。乘以 $Y_*-C^7$ 只在 $\theta$ 层及以后有贡献，在该层次数至多 $11+15$。其余未知变动乘 $C^7$ 后次数至多 30，因此第 32、31 项只能先由 $R_6,R_5$ 贡献。这也覆盖系数赋值严格介于两层之间的情形。

由前篇的 $F_{12}\in\rho^2(F_{10},F_9,F_8,F_7)$ 得
$$
 6r+12s+5h=o_\nu(\theta). \tag{2}
$$
若 $\lambda>\theta$，则 $\nu r=\nu h=\theta=1/14,\ \tau=13/14,\ r/h\equiv10$，并且 $F_{10}/(vh)\equiv11$。


## 3. 外层 $b_0=6$

仍允许单位缩放使实际 $S_{15}=1$。记
$$
 G'=G-\rho^{26}(1+z^{26})M,\qquad G'_i=m\rho^{28-i} F_{*i}.
$$
由 $F_{*9}/v\equiv8$，$G'_9$ 早于更低次项。令 $H$ 为 $G'_{10},G'_9$ 中较早的尺度。外层两条高行按 $G'_{10},\ldots,G'_7$ 恢复 $G'_{12},G'_{11}$，矩阵行列式 $p\equiv2$。如前篇，第 12 至 9 项不能包含 $G$ 的整个首层，故 $\nu H\ge26\lambda$。

### 3.1 将 $M$ 的方向消去

取 $\nu H$ 层，在 $G'_{10}$ 也达到该层时令 $y=G'_9/G'_{10}$，并预留 $y=\infty$。将 $G'$ 除以 $G'_{10}$，再乘回 $p$。对这样得到的多项式取投影列 $e,Q$，$j$ 保持不变。记
$$
 [A,B]=\det(A,B,\pi(M)),\qquad
 \mathcal R=[j,Q]^2-4[j,e][e,Q].
$$
在特征零即有 $\mathcal R=0$。在 $\nu H>26\lambda$ 时，实际 $\pi(G-BL)$ 的首层由 $\pi(M)$ 给出，三列行列式为零还要求 $[j,Q]$ 的赋值至少为 $\nu H-26\lambda$。在 $\nu H$ 层，只保留第 12 至 9 项，代入 $\bar S=x^{14}(x^2+x+6)$ 给
$$
 \begin{aligned}
 [j,Q]&=7y^2+3y+5,& [j,e]&=11y+12,\\
 [e,Q]&=8y+10,& \mathcal R&=10y^4+3y^3+12y .
 \end{aligned}
$$
此处均写出非齐次形式，恢复齐次时依次为 2、1、3、4 次。$\mathcal R$ 的最高次项非零，所以 $y=\infty$ 不可能。$\mathcal R$ 与 $[j,Q]$ 的最大公因式为 $y-2$。

### 3.2 $\lambda>\theta$

由第 2 节末句，$\nu H=1+18\lambda$ 且 $\nu y=\lambda-\theta>0$。此时 $[j,Q]$ 为单位，所以 $\nu H=26\lambda$，即 $\lambda=1/8$。现在把 $\mathcal R$ 算到 $\lambda-\theta$ 层。$G'_8/G'_{10}$ 及更低项的比例都严格晚于这一层。由 $Y$ 整知 $S_{13}$ 及更低次项的赋值至少是 $\lambda$。第 9 式对 $S_{14}$ 的偏导为 2，故 $S_{14}=6+o_\nu(\lambda-\theta)$。由 $S^2=P$ 在 26 至 32 次的方程知 $M=\bar M+o_\nu(\lambda-\theta)$，这里取自然的整数代表。因此只需原表的线性项，
$$
 \mathcal R=12y+o_\nu(\lambda-\theta)\ne0.
$$

### 3.3 $\lambda=\theta$

此时 $\nu H=\tau+19\lambda>26\lambda$，故 $\bar y=2$。由 $y=\rho F_9/F_{10}$、$s\sim\rho/6$，得 $3r+7h=11s+o_\nu(\lambda)$，结合 (2) 得
$$
 r/s\equiv4,\qquad h/s\equiv11 .
$$
所以 $\lambda=\nu r=\nu h=1/14,\ \tau=13/14$，$\nu H-26\lambda=6\lambda$。于是 $[j,Q]$ 至少有 $6\lambda$ 阶，$[j,e]$ 为单位，$\mathcal R=0$ 又迫使 $[e,Q]$ 至少有 $12\lambda$ 阶。

为同时检验它们，记 $T=\rho^2,\ R=\rho r=5T+o_\nu(2\lambda)$。由 (1) 与 $F_7/v\equiv7$，得
$$
 G'_8/G'_{10}=6T+o_\nu(2\lambda),\qquad
 G'_7/G'_{10}=5T+o_\nu(2\lambda).
$$
更低次项的比例晚于 $2\lambda$。在这个精度下回到原坐标，
$$
 M=(x^2+Rx+T)D_*^2,\qquad
 S=(x^2+Rx+T)^7D_*,\qquad D_*=x^2+(1-7R)x+B .
$$
理由是 $Y-Y_*$ 至少 $13\lambda$ 阶，返回外层在第 16 次至多损失 $2\lambda$，$R_5,R_6$ 的误差也至多损失 $4\lambda$。所以 $D_*=dD(x/\rho)$ 可直接用 $S_{16},S_{15}$ 固定前两项，常数 $B\equiv6$。

第 9 式对 $B$ 的偏导为 2，$[j,Q]$ 对 $y$ 的偏导为 5，故 $B-6,y-2$ 至少有 $2\lambda$ 阶。写 $B=6+bT,\ y=2+cT$。按 $T$ 的一次系数提取第 9 式、$[j,Q]$、$[e,Q]$，得到
$$
 5+2\bar b=0,\qquad
 2+5\bar b+5\bar c=0,\qquad
 12-5\bar c=0 .
$$
第一、三式给 $\bar b=4,\bar c=5$，第二式剩余为 8，矛盾。


## 4. 内层 $b_0=10$

使用 [内层二重根](INNER169.md) 第 2 节内层的 $K,U,l$ 和三列 $j,e,Q$，只把 $m_2$ 换成 $m$。记 $\eta=K_8=\rho/d_2,\ d_2^2=d,\ \bar d_2=1/2$。有
$$
 K_0^*=X^7-3X^5+6X^3-10X=\bar K,\qquad
 \bar j_6=9,\quad \nu j_5\ge\theta.
$$
这是由 $Y_*=A^7D$ 和第二次开方直接得到的，$K-K_0^*$ 至少有 $\theta$ 阶。用第 1 节首层的多项式除以 $K_0^*$ 得
$$
 \bar{(U/v)}=8X^2+5,\qquad
 \overline{(F_*-KU)/v}=4X^5+X^3 .
$$
上式对所有次数成立，因 $F_{13}=0$ 已消去 $X^{13}$。故 $Q_4\sim(8v)^2$，其他两项严格较高。$\pi$ 的三个内层坐标始终以 $6,5,4$ 标号。注意 $e$ 还应加回 $(1+z^{26})N$ 的投影。由于 $N_i\sim\binom4{i-2}\eta^{i-2}$ 对 $3\le i\le6$ 成立，有
$$
 \begin{aligned}
 e_4&=-2\eta^2+o_\nu(2\lambda)+o_\nu(\tau),\\
 e_5&=4\eta^3+4v+o_\nu(\min(3\lambda,\tau)),\\
 e_6&=\eta^4+o_\nu(4\lambda)+o_\nu(\tau).
 \end{aligned} \tag{3}
$$

若 $2\lambda\ge\tau$，将 $e$ 除以 $v$、$Q$ 除以 $v^2$ 后，首层第 6 坐标只剩 $j_6$，第 4 坐标的 $Q_4$ 非零，射影公共根不存在。以下设 $2\lambda<\tau$。$e$ 首层只有第 4 坐标，$j$ 首层方向不同，末步只能有
$$
 e=w j+Q/(4w),\qquad \nu w=2\tau-2\lambda.
$$
特别地 $\nu(w/e_4)=2\tau-4\lambda>0$。

记 $a=U_3/U_2$。由 $F_{10}=K_7 U_3+\eta U_2+K_6l U_3$ 及 (1)，
$$
 a=(3r+7h)/8-\eta+o_\nu(\theta),\qquad \nu a\ge\theta .
$$
其余 $U_i$ 均被 $v$ 整除，$U_4=lU_3$。因此
$$
 Q_5/Q_4=2a+o_\nu(\theta),\qquad
 Q_6/Q_4=a^2+4\eta a+o_\nu(2\theta). \tag{4}
$$
这里第二式中的 $4\eta a$ 来自 $2U_4U_2$，须保留。$U_4^2 K/\eta$ 的贡献已晚于 $2\theta$。由 $j_5$ 的下界，
$$
 e_5/e_4=2a+o_\nu(\theta).
 \tag{5}
$$

若 $\lambda=\theta$，则 $\tau\ge13\lambda$。(3) 与 (5) 给 $a\sim-\eta$。此时 $w/e_4$ 晚于 $2\theta$，于是 $e_6/e_4$ 必与 $Q_6/Q_4$ 在 $2\theta$ 层一致。前者是 $-\eta^2/2$，后者是 $-3\eta^2$，矛盾。

若 $\lambda>\theta$，则 $\tau=13\theta,\ r\sim10h,\ a\sim3h$。由 (3) 与 (5)，必须 $\tau-2\lambda=\theta$，即 $\lambda=6\theta$，而且 $v/\eta^2\sim-3h$。据此 $w\sim-8v^2/\eta^2\sim24hv$。在第 6 坐标，(4) 及 $j_6\equiv9$ 给出
$$
 \overline{e_6/(hv)}=9\cdot24+6=1 .
$$

直接长除得到的却是 3。为复核，$K$ 在 $r$ 方向的一阶变化为
$$
 K_r=(7X C^6)\operatorname{div}(2K_0^*) .
$$
此处 $\eta,s$ 晚于 $\theta$，而 $Y-Y_*$ 至少有 $\tau$ 阶。$F_*/v$ 的偶部除以 $h$ 后的剩余为
$$
 11X^{10}+11X^8+X^6+12X^4+4X^2+5 .
$$
这是第 2 节三列按 $10,0,1$ 组合的结果。减去 $10K_r(8X^2+5)$ 后，按 $K_0^*$ 取余为 $3X^6+10X^4+12X^2+8$。因为首层商是偶式、除数是奇式，奇部高阶修正不影响此处偶部余式，$U_4=lU_3$ 的贡献也严格更晚。加回的 $N_6$ 晚于 $\tau+\theta$。因此 $\overline{e_6/(hv)}=3$，矛盾。

## 5. 复核

[系数与两个外层检验](quad169.py) 从普通多项式除法计算内层三列、$b_0=10$ 的末步矛盾，并从 [三次平方与二次因子乘平方的公式](../frob_square.py) 重建 $b_0=6$ 时两个精度的检验。以 MF-01 目录运行

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_gate/quad169.py
~~~
