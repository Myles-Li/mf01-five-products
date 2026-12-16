# 168 分有限图 $(2,1)$，二次参数相同但归一中心不同

沿用 [PAIR168_10](PAIR168_10.md) 与 [PAIR168_DIFF](PAIR168_DIFF.md)。本篇假设 $H=8,\ \bar e=0,\ \bar b=1$，故 $\bar c=\bar C_*=0$。记 $A=\bar a,D$ 为两端中心偏移的剩余值，$D=0,\pm5$。本篇排除 $A\ne D$，不限制 $\ell=\nu t>0$。以下 $\Delta$ 仍指正侧减负侧，$\mathcal F(V)=4V_6+V_3$。

## 1. 保留四次参数的中心响应

改用
$$
 W_+=W_0(a,b,c)+\eta z^4(1-az)^{12},\qquad
 W_0(a,b,c)=(1-az)^{13}\big(1+13az+(b+91a^2)z^2+(c+13ab+455a^3)z^3\big).
$$
正侧新参数 $\eta$ 是小量，等于前篇 $e$ 减去 $W_0$ 的四次项。负侧仍是 $W_0$，满足原端点关系。本文的 $g$ 仍独立。

用 [APEQ169](APEQ169.md) 第 1 节的对称参考族，$16A_*+8tA_*^2+t=0,\ b_*=1,\ c_*=-560A_*^3-14A_*$。参考输入两侧同取 $W_0(A_*,1,c_*)$。其 $J,\mathbf e,\mathbf Q$ 的三个投影都精确为零。调整 $t$ 的单位部分，令 $h_{10,-}=h_{10,*}$ 精确成立（不再强制负侧 $B_*=1$ 精确成立）。这是唯一的近 1 调整，因偏导 $10H$ 是单位。

令 $T=A^{13}-D^{13}\ne0$，$\mathfrak m=(13,t^2),\ \mathfrak n=(13,t^2,\eta)$ 表示各自的共同最低层。高行可直接在 $h_{9,+},h_{9,-},h_{10,+}$ 上用第 15、14、13 次的三个单位主元。$h_9,h_{10}$ 对 $c,b$ 的首部偏导为 $\operatorname{diag}(10,1)$。因此
$$
 h_{9,s}-h_{9,*}=O(t^2\mathfrak n),\qquad h_{10,+}-h_{10,*}=O(t\mathfrak n).
$$
具体地，先减去参考输入，9、10 权以外的单侧项最早来自 11 权差，且 13 权前的局部差由 $\eta,13$ 及二、三次参数差控制。13 权开始的任意有界差多带 $t^2$，而 $g=O(t^{13})$。二、三次参数差又由 $\eta,13$ 和上式左端的差控制，乘上正权后可以移到左边。三个主元由 [TRIPLE13](../TRIPLE13.md) 的前 3 行和第 1、2、3 列直接核对，换负侧符号不改可逆性。

还需要
$$
 \Delta d_5+2t\Delta d_6=o(t^2),\qquad
 \Delta h_{11}+5t\Delta h_{12}=6t^2T+o(t^2).\tag{1}
$$
第一式中 7 权的单侧差及 5 权与对侧 2 权的乘积差均为小量。第二式用 $Y^2\sqrt P$ 留数，两侧第 11 权开始溢出，第 12 列系数比为 5。13 权的修正只取剩余值，故由两端 13 次幂差和 $g$ 决定，读取如下。

### 1.1 五行与三列

令 $P_{s,i}=-2Y^{16}/u_s^i$ 对 $Y^8$ 取余，$U=(x^{13}+1)Y^3$。$\Psi$ 的首层模 $Y^8$ 只需 $x^{13}$ 和常数。单侧 13 次幂变化对 $G$ 在 $t^{13}$ 层给 $TU+2D^{13}Y^3$。后一项完全是低次偶式。在 $U$ 上依次加入
$$
 5P_{+,9}+3P_{-,9}+6P_{+,10}+6P_{+,11}+11x^{13}
$$
五个高行即全零，完整商和余式分别为
$$
 10x^2+2x+3,\qquad x^6+9x^5+10x^4+9x^3+3x^2+6x+12.
$$
五个主元列独立。此表在一般情形只用于读取 (1) 的 $6T$ 修正，以及奇、偶投影中相应的 13 权项。理由是低于 13 权的 $P_{s,i}$（$i\le12$）均被 $Y^4$ 整除，且 $Y^2\sqrt P$ 直接读取 11、12 权，$g$ 由第 7 次余式给出。若 $\mathfrak n=O(t^2)$，则 12 权差更晚，11 权的负侧变化在 $D=0$ 时是 $o(t^2)$，可直接用整张表。

记 $\delta_6=\Delta d_6,\ \delta_Q=\Delta(h_{12}+4d_2)$，$\mathbf q=\mathbf Q/t^{20}$。由前篇局部余式法
$$
 \mathbf e/t^{13}\equiv (A^{13}+D^{13},9T,9T),\qquad
 \mathbf j=o(t^5),\quad \mathbf q=o(t).
$$
因中项的平方早于首末的乘积，末步实际等式要求 $\mathbf e$ 首方向必须与 $\mathbf j$ 或 $\mathbf q$ 的首方向平行。若某一列精确为零，则只考虑另一列。以下将同时排除这两种平行。

### 1.2 可复用的投影公式

由 [PAIR168_10](PAIR168_10.md) 第 2 节，把 13 权后产生的修正也计入，得到
$$
\begin{aligned}
 \mathbf q_o/t^2
 &=\big(8\delta_Q+10tT+O(13\mathfrak n)\big)(1,-2)+o(t),\\
 \mathcal F(\mathbf q)
 &= -72\cdot13t\psi(D)+11t^3T+o(13t,t^3).
\end{aligned}\tag{2}
$$
$\psi(D)$ 为下节的负侧响应。$D=0$ 时第二式误差可取 $o(t^3)$。说明如下。

* $l_1=L_1/t^{10}$ 的低阶值为 $-t^2\Delta(h_{12}+8d_2)$，13 权列补入 $2t^3T$。这一步到 $o(t^3)$ 时，尚需把 $-1,8$ 等剩余数换成精确常数。$h_{10,*}=7/256+O(t^2)$，$l_4=-56+O(t^2,t\mathfrak n)$，$h_{10,+}-h_{10,-}=O(t\mathfrak n)$。用精确常数代替剩余值只改变 $O(13\mathfrak n)$ 内沿 $(1,-2)$ 的系数。$B_3+2B_5=o(t^3)$，因 $d_3$ 是小量，$l_2+2l_4=o(t)$。故另一奇方向的误差确为 $o(t)$。$h_{11}$ 或 $d_3$ 乘上对侧二阶项的 13 权响应也都有小量因子。
* 计算 $\mathcal F$ 时，只读负侧商在 $u_-^1$ 的导数 $m_-$ 及 $d_{2,-}$，公式为 $4l_4 m_--8 l_4^2 d_{2,-}t^2+o(t^3)$。参考背景的精确抵消见 [PAIR168_DIFF](PAIR168_DIFF.md) 第 3.1 节。负侧 $h_{11}$ 的 $13\psi(D)$ 修正给 $-72\cdot13t\psi(D)$。上表商的修正给 $11t^3 T$，因为 $4\cdot9(20-2)=11$ 模 13。$D=0$ 时实际负侧中心 $O(t)$，$h_9$ 已固定到 $O(t^2\mathfrak n)$，负侧非参考形状对第 11 项的影响只有 $O(13t^3,t^2\mathfrak n)=o(t^2)$，对第 12、2 项为 $O(t^2)$，故余误差为 $o(t^3)$。

对 $\mathbf j$ 沿用 [APEQ169](APEQ169.md) 的第 5 至 7 列。第 7 次系数为零先消掉 $d_{5,+}$，得
$$
 \mathbf j_o/t^6=\delta_6(1,-2)+O(t\mathfrak n,13\delta_6),\qquad
 \mathcal F(\mathbf j)/t^5=4\cdot13\phi(D)+o(13)+O(t^2\mathfrak n).
 \tag{3}
$$
更精细地，若 $D=0,\ \mathfrak n=O(t^2)$，
$$
\begin{aligned}
 \mathbf j_o/t^6&=\delta_6(1,-2)+t\Delta d_7(9,10)+o(t^3),\\
 \mathcal F(\mathbf j)/t^5&=4Tt^4+t^2\Delta d_7+o(t^4).
\end{aligned}\tag{4}
$$
为避免漏掉均匀背景，所有项先与精确参考族相减。第 5、6、7 权的三组单侧列分别为 $-2Y^8/u_s^i$ 模 $Y^4$。消去正侧 5 列后，负 5、负 6、正 6、正 7 列在 $\mathcal F$ 上分别为 $4,12,0,1$。$D=0$ 时，负侧 $h_{9,-}$ 相对参考值的变化由五行表给 $3Tt^4+o(t^4)$，故 $d_{5,-}$ 的变化为 $Tt^4+o(t^4)$（偏导比为 $-1/10$）。实际负侧中心 $O(t)$，固定 $h_9,h_{10}$ 后 $d_5$ 的未计入误差为 $O(13t^3)$，$d_6$ 的变化为 $O(t^4)$。7 权交叉项含 $d_5$ 乘对侧 2 权变化或 $d_5$ 的变化乘对侧 2 权。取 $\mathcal F$ 只须注意后一项正侧的 $d_5$ 已在 5 行消去，其实际变化由 (1) 和第 9 式为 $O(t\mathfrak n)$，两种乘积都更晚。$\mathbf j_o$ 的 $13\delta_6$ 误差为 $O(t^4)$。这给出 (4)。

## 2. $A\ne0$

把 $h_9,h_{10}$ 固定在参考层，用 $c,b$ 解去。第 5、11、6、7 个所需系数分别指 $d_5,h_{11},d_6,d_7$。前三项在 $13$ 方向的响应为
$$
 \phi=7a^9+11a^7+4a^3,\quad
 \psi=10a^{11}+2a^9+7a^7+a^5+11a^3,\quad
 v=5a^{10}+8a^8+3a^4 .
$$
在 $\eta$ 方向的四个响应为
$$
 f=2a^5+12a^3+a,\qquad h=7a^7+a^5+2a^3+6a,\qquad
 q=af,\qquad r=8a^5+6a^3+2a .
$$
这里 $h$ 不带下标表示响应多项式。$\eta$ 的响应直接对前篇 $W_+$ 模 13 求导，$13$ 响应用模 169 并先固定 $h_9,h_{10}$。由 (1) 得
$$
 13\Delta\phi+\eta f(A)=o(\mathfrak n),\qquad
 13\Delta\psi+\eta h(A)=6t^2T+o(\mathfrak n).
 \tag{5}
$$
其中 $\Delta\phi=\phi(A)-\phi(D)$，其余同理。因 $\gcd(f,h)=a$，有 $\eta=O(\mathfrak m)$。

先排除 $\mathbf q$。若 $D=0$，(2) 第二式给 $\mathcal F(\mathbf q)$ 赋值 $3\ell$，而 $\mathcal F(\mathbf e/t^{13})\equiv0$。若 $\mathbf q$ 更早则其奇部不是 $(1,1)$ 方向，仍矛盾。若 $D\ne0$ 且 $\ell>1/2$，$\mathbf q$ 的首部纯偶，因为 $t^2\delta_Q=O(13t^2)$。若 $\ell\le1/2$，(2) 给 $\mathbf q_o/t^3\equiv10T(1,-2)$，故也不平行。

再排除 $\mathbf j$。若 $D\ne0$ 且 $\ell\ge1/2$，(3) 显示 $\mathbf j$ 首部纯偶。若 $D=0,\ell>1/2$，由 (5) 必有 $f\psi-h\phi=0$。又 $\delta_6=13(v-A\phi)+o(13)$，而
$$
 \gcd(f\psi-h\phi,v-a\phi)=a^4 .
$$
故 (3) 的奇部首方向不符。余下只需 $\mathfrak n=O(t^2)$。

若 $\ell<1/2$，(5) 给 $f(A)=0,\ U=\overline{\eta/t^2}=6T/h(A)$。因 $q=af$，(1) 还能把 $\delta_6$ 提到 $O(13,t^3)$。详见下段。故当 $D\ne0,\ 1/3\le\ell<1/2$ 时，(3) 的纯偶 $\phi(D)$ 响应仍早于奇部，矛盾。

若 $\ell<1/3$，$13=o(t^3)$。固定 $h_9,h_{10}$ 到 $t=0$ 处，沿参考 $c=9t+o(t)$ 的一阶变化，对 $f,q$ 的 $\eta$ 响应再求一次导数得
$$
 f_1=4a^6+11a^4+12a^2+9,\qquad q_1=3a^5+9a^3.
$$
实际 $h_{10,+}$ 相对参考值的 $6t^3T$ 由五行表给，产生 $9\cdot6t^3 T$ 的 $d_6$ 修正。因 $\delta_6=o(t^2)$，第 9 式给 $\Delta d_5=o(t^3)$。在计算 $\delta_6$ 前减去实际 $a$ 乘 $\Delta d_5$，即消去 $\eta f(a)$ 在任何中间尺度的偏差。故
$$
 \delta_6/t^3\equiv (q_1-A f_1)U+54T,\qquad
 \Delta d_7/t^2\equiv rU.
$$
同一做法不省去 $13$ 时就给出上段的 $O(13,t^3)$。此处 (4) 的奇部公式在 $D\ne0$ 时也成立，因 $13=o(t^3)$。要与 $(1,1)$ 平行，5、3 次坐标之差应为零，要求
$$
 6(q_1-A f_1)+54h-2r=0 .
$$
左端与 $f$ 的公因子只有 $a$。

最后 $D=0,\ 1/3\le\ell\le1/2$。由 (4)，要与 $\mathbf e$ 平行，必有 $\delta_6=O(t^3)$，故 $\mathbf j_o=O(t^9)$。又 $\mathcal F(\mathbf e/t^{13})\equiv0$，故
$$
 4T+r\,\overline{\eta/t^2}=0 .
$$
若 $\ell<1/2$ 即要求 $4h+6r=0$，但其与 $f$ 的公因子只有 $a$。若 $\ell=1/2$，则 $v-a\phi=0$，$f\ne0$（$\gcd(f,\phi)=a$）。由 (5) 又要 $4(f\psi-h\phi)-6\phi r=0$，其与 $v-a\phi$ 公因子只有 $a^4$。至此 $A\ne0$ 排除。

## 3. $A=0,\ D=\pm5$

此处 $a$ 是小量，仍用实际值。由 $f=a+O(a^3), h=6a+O(a^3)$，利用 $a=0$ 时 $\eta$ 扰动为偶项，(1) 首先给
$$
 a\eta=O(\mathfrak m,t\eta),\qquad
 \delta_6,\delta_Q=O(13,t^2,t\eta,a^2\eta,\eta^2).
$$
第二条使用固定 $h_9,h_{10}$ 后 $d_6$、$h_{12}+4d_2$ 的 $\eta$ 偏导分别为 $af,ah$，均被 $a^2$ 整除。第一条也可直接将 $W_+$ 里的 $\eta$ 部分对奇偶性展开，每个导致奇项的乘积都含 $a$ 或一个已有奇系数。高行的 $h_9,h_{10}$ 相对参考值变化为 $O(t^2\mathfrak n),O(t\mathfrak n)$，后者影响低奇项时另带小量。

若 $t\eta=O(\mathfrak m)$，则 $t\delta_6,t\delta_Q=o(\mathfrak m)$，且有
$$
 -13(\psi(D)-6\phi(D))=6t^2T+o(\mathfrak m).\tag{6}
$$
说明 (6) 的计算。两条奇式的响应分别为 $a\eta+9t\eta$ 及 $6a\eta+2t\eta$，$2=6\cdot9$ 模 13，故消去。数值的取得是先以 $h_{10}$ 和 $h_9$ 解去二、三项在 $a=0$ 的变化，分别为 $3\eta,3t\eta$，再取 $\Delta d_5+2t\Delta d_6$ 及 $\Delta h_{11}+5t\Delta h_{12}$。$13$ 项在正侧为零首部。这给 (6)。其两项系数非零，故 $\ell=1/2$。此时 (3) 的 $\phi(D)$ 使 $\mathbf j$ 首部纯偶，而 $\delta_Q=O(t^2)$，(2) 的 $\mathbf q_o/t^3\equiv10T(1,-2)$ 也矛盾。

现在令 $t\eta$ 严格早于 $\mathfrak m$。同一响应给 $a/t\equiv-9$，$\eta$ 严格早于 $t$。于是
$$
 \delta_6/\eta^2\equiv7,\qquad \delta_Q/\eta^2\equiv3 .
$$
实算时 $b=1+3\eta+8\eta^2+o(\eta^2)$ 来自固定 $h_{10}$。$a=O(t)$，故在此精度下求偶系数只须用 $1+bz^2+\eta z^4$。由 (3)，$\mathbf j$ 的奇方向不可能平行。若 $\eta^2$ 比 $t$ 早或晚，(2) 的奇方向也不可能平行。

若 $\eta^2\asymp t$，(6) 仍成立。需额外核对 $t\eta^2$ 层。沿 $a/t=-9+\alpha\eta,\ c/t=9+\chi\eta+\beta\eta^2$ 展开 $h_{9,+}/t+1$ 与上述两条奇式除 $t$。忽略已单列的 $13$ 及 $T$ 响应，所得为
$$
\begin{aligned}
 10\chi\eta+(\alpha+10\beta+\chi)\eta^2,\\
 12\chi\eta+(10\alpha+12\beta+10\chi+7)\eta^2,\\
 \chi\eta+(10\alpha+\beta+3\chi+3)\eta^2 .
\end{aligned}
$$
若 $13$ 早于 $t^2$，此二次层晚于 $\mathfrak m$，仍直接得 (6)。否则第一式先得 $\chi=0$，再以实际 $\beta$ 表示后续项，前两条奇式的一阶主元给 $a/t+9=O(\eta)$。第一式给 $\beta=-4\alpha$，后两式化成 $\alpha+7,6\alpha+3$，仍成 6 倍。这里先比较共同最低层即可得到上述界，不假定域中每个小量都能按 $\eta$ 整幂展开。因此 (6) 迫使 $\ell=1/2$，若 $\mathbf q_o$ 的 $t^3$ 层抵消，(2) 中
$$
 \mathcal F(\mathbf q)/t^3\equiv
 11T-72\psi(D)\frac{6T}{6\phi(D)-\psi(D)}
$$
仍非零。$\mathbf q$ 只能有非零纯偶首部，矛盾。

## 4. 检查与范围

[复算程序](pair168_centers.py) 和 [日志](pair168_centers.log) 核对五行、投影、模 169 的响应、偏导、二阶消去及所需公因子。此文只排除 $A\ne D$，不把低层相等当作精确相等。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_gate/pair168_centers.py
~~~
