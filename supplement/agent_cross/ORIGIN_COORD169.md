# 原点六重根的共用坐标

有限图 $Z=1$，$\bar M=x^6$。目标只用 $g\ne0$ 独立，绝无 14 阶端点关系。以下小写 $a,\ldots,f$ 指**缩放后**六次式的系数。

## 1. 首次放大

设原式 $M=x^6+\sum_{i=1}^6 m_i x^{6-i}$，取
$$
       \tau=\min_{i=1,\ldots,6}\nu(m_i)/i,\quad \nu(\rho)=\tau .
$$
必有 $0<\tau\le1/18$。先证上界。比较 $G_{13}$ 可知当 $\tau>1/18$ 时 $\nu(g)>1$。具体地，不含 $g$ 时 $G_{13}$ 在降幂编号 19，纯 $m_i$ 项的权重 19，对应阶 $>1$。含 13 的修正是奇式，仍多一项小量。$g$ 的主元是 $-\binom{12}6\equiv-1$，其余作用都另含 13。故 $G_{14}$ 的纯 $m_i$ 项高于 1 阶，13 倍的项仅须算 $M=x^6,g=0$。直接项 $-\binom{13}9(-1)^9=715$ 除 13 余 3，平方根平方的该项只能来自两小量相乘，矛盾。这也排除 $m_i$ 全零。

令 $x=\rho X$，全式除以 $\rho^{32}$，然后再记 $X$ 为 $x$。记
$$
 M=x^6+a x^5+b x^4+c x^3+d x^2+e x+f,\quad Z=1/\rho,\quad
 z=Z^{-2},\quad \gamma=g_{\rm orig}/\rho^{19}.
$$
这样 $M$ 整且有某个非首项系数为单位，允许单位缩放。采用
$$
 E=\nu z=2\tau,\quad \lambda=13Z^{24},\quad\mu=\lambda z,\quad
 \theta=\lambda z^2,\quad \delta=\lambda z^3,\quad D=\nu\delta=1-18\tau\ge0.
$$
$E$ 在本篇单独指赋值。由原始 $H_Z$，输入精确为
$$
 P=x^{26}M-z^{-13}M+\lambda\sum_{i=1}^{12} r_i z^{i-1} x^{2i}M+
 \gamma\left[\binom{12}6 x^{13}+
 \sum_{\substack{0\le j\le12\\j\ne6}}\frac{13\binom{12}j(-1)^{12-j}}{2j+1}z^{j-6} x^{2j+1}\right],\tag{1}
$$
其中 $r_i=(-1)^{13-i}\binom{13}i/13\equiv1/i$。方括号中非 $x^{13}$ 项都至少有 $1-12\tau=D+3E$ 阶。$\gamma$ 是整元。不含 $g$ 的 $G_{13}$ 在原尺度至少为 $19\tau$ 阶，因纯 $m_i$ 项的权重 19，含 13 的奇项至少为 $1+\tau$ 阶。$g$ 的系数是单位，其他影响另含 13，故 $\nu g_{\rm orig}\ge19\tau$。

## 2. 末步分成两个根

写 $P'=P+z^{-13}M$。低次项 $-z^{-13}M$ 不影响高行和 $L$，只使第二投影满足
$$
            e^\natural=z^{13}e_{\rm gate}=\pi(M)+z^{13} e' ,
            \qquad \pi(M)=(1,a,c-B_7 b/2).
$$
记 $j=\pi(J),Q=\pi(L^2)$，末步参数换为 $w_0=z^{13}w$。于是
$$
            4w_0^2 j-4w_0 e^\natural + z^{26} Q=0 .
$$
$e^\natural_1$ 是单位。只要 $0<\tau\le1/24$，$P'$ 整，所有正规形中间量都整。此时仅有两种可能。

- 大根 $\nu w_0\le0$。必有 $\bar j$ 与 $\pi(\bar M)$ 平行，因为 $z^{26}Q$ 是小量。更精确地，$j_i-j_1 e_i^\natural/e_1^\natural=O_{\ge26E}$。
- 小根 $\nu w_0>0$ 或 $w_0=0$。第一行给 $\nu w_0\ge26E$，故 $Q_i-Q_1 e_i^\natural/e_1^\natural=O_{\ge26E}$。可把 $e_i^\natural/e_1^\natural$ 换成 $\pi(M)_i$，误差为 $O_{\ge13E}$。当 $L=0$ 可取 $w_0=0$。否则实际 $w_0\ne0$，故 $Q_1\ne0$ 并有 $L_4\ne0$，此时可除去 $L_4$ 后再降模。高行 $L_3=B_7 L_4/2$ 给额外必要式
$$
     2L_1+(B_7-2a)L_2+\left(a(B_6-B_7^2/4)-B_5\right)L_4=O_{\ge13E}.
$$
若 $L=0$ 此式自动成立。若需更高精度，请保留实际 $e^\natural$ 与 $w_0$，不宜将 $13E$ 当作总比 $\nu\lambda$ 大的量。

## 3. 低区间 $\tau<1/24$

此时 $\lambda$ 为小量。降模输入用于高行和 $L$ 时恰为 $P'_*=x^{26}\bar M+\bar\gamma x^{13}$，第二投影的替代列为 $\pi(\bar M)$。由第 2 节，$\bar j$ 或 $\bar Q$ 与 $\pi(\bar M)$ 平行，故 [FROB13](../FROB13.md) 第 2 节的二元结式 $\mathcal R=0$。第 3 节代数证书只用该结式和五条高行，推出 $\bar\gamma=0$。该文第 4 节随即给出原三族分类。列 $\pi(\bar M)$ 相当于在第 2 节做投影后消掉，不能在全部三行直接用小尺度的 $e'$ 代替它。

故 **非偶** 剩余位置只有
$$
 \bar M=(x^3+A x^2+B x+C)^2\quad\text{或}\quad
 \bar M=(x^2+t)(x^2+A x+B)^2,\quad tA\ne0 .
$$
这里非偶指降模后 $\bar M(-x)\ne\bar M(x)$。二次因子碰撞、$t=0$ 重叠到平方族、平方中 $C=0$ 的位置也要包括。精度至 $\lambda$ 时，除 $\gamma$ 的 $x^{13}$ 外，只有 $+\lambda x^2 M$ 修正，且这一项在六个高行中只影响最后的 $F_{25}$，贡献为 $-3\lambda a/4$；不影响 $L$。若 $\gamma$ 需要很高精度，直接把 $\binom{12}6\gamma$ 当作未知量。下一层分别有 $\mu x^4 M/2,\theta x^6 M/3,\delta x^8 M/4$。旧 [CROSS13](../CROSS13.md)、[CROSSQ13](../CROSSQ13.md)、[QUARTIC13](../QUARTIC13.md) 可作局部坐标和开方参考，但那些文件的 $Z$ 为单位，其列值和结论不能直接套用。

## 4. 分支衔接

据下列各篇的本地推导，有限图中原点六重根没有可行提升。结论以各篇的证明和计算证书为前提，尚未外审或形式化。

|参数范围|覆盖位置|证明与复核|
|---|---|---|
|$1/24<\tau\le1/18$|全部|[较大尺度](ORIGIN_OUTER169.md)、[三重根](ORIGIN_TRIPLE169.md)、[核验日志](verify_axis169.log)|
|$\tau=1/24$|全部|[交界](ORIGIN_EDGE169.md)、[核验日志](verify_axisedge169.log)|
|$0<\tau<1/24$|放大后偶式|[低区间偶式](ORIGIN_INNER169.md)、[三重根补证](ORIGIN_TRIPLE_LOW169.md)、[核验日志](verify_axisinner169.log)|
|$0<\tau<1/24$|放大后非偶式|[独立的非偶分支](../agent_five/ORIGIN169.md)|

区间按实际根尺度划分，$\tau=1/24$ 时不能沿用低区间的 $\bar\gamma=0$，交界篇始终保留其对 $G_{13}$ 的贡献。高区间也不预设该剩余值为零。复算前三行时，在 MF-01 目录运行

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_cross/verify_axis169.py
python -B agent_cross/verify_axisedge169.py
python -B agent_cross/verify_axisinner169.py
~~~
