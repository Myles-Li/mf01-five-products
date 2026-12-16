# 168 分有限图，14 端三重根

接 [MULTIPLE168](MULTIPLE168.md)。本篇排除其中的 $(0,3)$，即 14 端的剩余根全聚在该端，端值差非零且 $\bar g=0$。本地稿，包含任意分歧和剩余扩域。另一个 $(2,1)$ 不在本篇结论内。

## 1. 归一与两个层次

令 14 端为 $x=0$，12 端为 $x=1$，记 $y=x-1$。仍写
$$
 P=x^{14}y^{12}M+gH,\quad H(0)=0,\quad H(1)\text{ 是单位},\quad \bar M=x^6 .
$$
若 $M=x^6$，前篇第 2 节的单一 $g$ 列不在核中，直接矛盾。否则取 $t$ 为权尺度，$\hat M(X)=t^{-6}M(tX)$ 整且降模后不是 $X^6$。用 $h_i,d_i$ 表示归一后 $\hat M$ 在无穷远的平方根、四次根去掉首项幂后的第 $i$ 个系数。物理坐标中相应系数为 $t^i h_i,t^i d_i$。令
$$
 A=\lfloor\sqrt{x^{14}M}\rfloor,\quad C=\lfloor\sqrt[4]{x^{14}M}\rfloor,\quad
 T=A^2-x^{14}M,\qquad \hat T(X)=t^{-20}T(tX).
$$
帽记号均指 $x=tX$ 后再按原定权除去 $t$ 的幂。全局 $S,B,G,L,\mathbf j,\mathbf e,\mathbf Q$ 沿用[正规形](../NORMAL_FORM.md)。

设 $\rho$ 取 $g,t^i h_i$（$11\le i\le16$）的最低层。前篇的 $G+gH(1)$ 除 $\rho$ 后首部是
$$
 y^6\left((12u+8v)\sum_{i=0}^6\binom{5+i}{i}x^i+(2u+10v)x^4+ux^5+vx^6\right)
$$
其中 $(u,v)\ne(0,0)$。在模 $x^{10}$ 下减去常数项并除 $y^{12}$，得
$$
 \big(-2t^i h_i/\rho\big)_{i=11}^{16}
 \equiv (11u+v,3u+3v,2u+2v,9u+3v,8v,2u+10v).\tag{1}
$$
这里及下文 $\equiv$ 表示相应整量的剩余值相等。因此 $\rho$ 由 $t^{15}h_{15},t^{16}h_{16}$ 决定。令 $\delta$ 取 $h_{15},h_{16}$ 的共同最低层，$\sigma=t^{16}\delta$。则
$$
 t\rho=O(\sigma),\qquad \sigma=O(\rho),\qquad \rho=O(t^{15}),\qquad h_{11},\ldots,h_{14}=o(\delta).
$$
$\hat T/\delta$ 首部为次数至多 5 的非零多项式 $\Theta$，有
$$
 \Theta_5=\overline{-2h_{15}/\delta},\qquad
 \Theta_4=\overline{-2(h_{16}+h_1h_{15})/\delta}.
$$
这些式子直接由平方展开得到。前篇微分递推也表明 $h_{17},\ldots,h_{20}=O(\delta)$，因为 $i=17$ 起只涉及 $i-j\ge11$ 的前项。

## 2. 由末步强制一个新的低权条件

记 $R=G\bmod B$，因第 25 式有 $\deg R\le6$，$\mathbf e=\pi(R)$。令
$$
 D_*=\Theta_4-\bar d_1\Theta_5.
$$
我们证明
$$
 \bar d_6=0,\qquad D_*=0\quad\text{或}\quad\bar d_7=\bar d_8=0 .\tag{2}
$$

先有 $S=y^6 A+O(\rho)$，$B=y^3 C+O(t^6)$。第 9 式按四次根的 $x^{-1}$ 项读取，等价于
$$
 d_6=3td_7-3t^2d_8+t^3d_9+O(g/t^6).\tag{3}
$$
故 $\bar d_6=0$。又有
$$
 G=y^{12}T+2y^6 A(S-y^6A)+(S-y^6A)^2-gH .
$$
由 $A_i=O(t^{10-i})$（此处为 $x^i$ 的系数）和 $H$ 在 0 处的阶数知
$$
 G_i=o(\sigma)\ (i\le3),\quad
 G_4/\sigma\equiv\Theta_4,\quad
 G_5/(t^{15}\delta)\equiv\Theta_5.
$$

把 $G$ 除以 $B$ 的完整商记作 $L+\lambda$。商各系数都是 $O(\rho)$，故 $R_i=o(\sigma)$ 对 $i\le3$ 成立，而 $R_4=O(\sigma)$。模 $y^3$，$R$ 等于常数 $-gH(1)$，误差 $O(\rho^2,t^6\rho)=o(\sigma)$。因此 $R'(1),R''(1)$ 都是 $o(\sigma)$，此两式对 $R_5,R_6$ 的系数行列式为 30，是单位，故 $R_5,R_6$ 也为 $O(\sigma)$。由 $R_5=G_5-\lambda B_5+O(t\rho)$ 得 $-\lambda/(t^{15}\delta)\equiv\Theta_5$，于是
$$
 R_4/\sigma\equiv D_*,\qquad
 \mathbf e/\sigma\equiv D_*(10,2,3)/2.
$$
这里用 $R_5/\sigma\equiv D_*$、$R_6/\sigma\equiv5D_*$ 与 $B_7\equiv-3$。

另一方面，前述 $G$ 的高次首部给出
$$
 L/\rho\equiv(6u+5v,4u+12v,10u+3v,12u+5v),\qquad
 \mathbf Q/\rho^2\equiv(2u^2+8v^2,10uv+4v^2,u^2+9v^2).
$$
$L$ 非零，且 $\mathbf Q/\rho^2$ 的首部永不平行于 $(10,2,3)$，因叉积三式的首一公因子为 1。

若 $D_*\ne0$，取 $\omega=w\sigma/\rho^2$，实际末步条件成为
$$
 4\omega^2(\rho/\sigma)^2\mathbf j-4\omega\mathbf e/\sigma+\mathbf Q/\rho^2=0.
$$
因 $\mathbf j=O(t^7)$，其系数向量 $(\rho/\sigma)^2\mathbf j$ 为小量，故 $\omega$ 非整，$\mathbf j$ 的第一个非零方向必须平行于 $(10,2,3)$。四次根的负幂尾在第 9 式消去 $x^{-1}$ 后，前两项经投影给
$$
 J_7=(1,-3,-1+9/2),\qquad J_8=(0,1,3-9/2).
$$
确切地说，$-2x^5y^3$ 乘两个尾项 $x^{-2},x^{-3}$ 再投影就得这两列的 $-2$ 倍。尾项系数从 $t^7d_7,t^8d_8$ 到这两列的主块是三角且对角为单位，其他误差 $O(t^9,g)$，投影本身可取首部。$(10,2,3)\cdot(J_7\times J_8)=3$。故必有 $t^7d_7,t^8d_8=O(t^9)$，这就得 (2)。

## 3. 对缩放后的六次式分类

### 3.1 非平方

若 $\overline{\hat M}$ 非平方，$\delta$ 是单位。否则 $h_{11},\ldots,h_{16}$ 全部降为零，从 $\Theta$ 的构造可见 $\overline{\hat T}=0$，故 $\overline{\hat M}$ 为平方。

在剩余域取 $d_1,\ldots,d_5$ 为变量，置 $d_6=0$。用 $d_0=h_0=1$，先由 $h_i=\sum_{j=0}^i d_jd_{i-j}$ 取 $i\le6$，再由
$$
 h_i=-\tfrac12\sum_{j=1}^{i-1} h_jh_{i-j},\qquad
 d_i=\tfrac12\left(h_i-\sum_{j=1}^{i-1}d_jd_{i-j}\right)\quad(i\ge7)
$$
递推。由 (2)，必要条件为 $h_{11}=\cdots=h_{14}=0$，再加 $h_{16}+d_1h_{15}=0$ 或 $d_7=d_8=0$。

[短理想计算](triple168_ideal.py) 在两套方程的每一套中分别验证了以下恒等式的理想归属。对 $j=1,2,3,4$，先令 $d_1,\ldots,d_{j-1}$ 为零，则
$$
 h_{15}d_j^{\lfloor27/j\rfloor},\quad h_{16}d_j^{\lfloor26/j\rfloor}
$$
都属于该套方程生成的理想。程序只用输入式的单项式倍数、两式差、非零首项系数归一及这些操作产生的式子做精确约化，直接检查每个目标约成零，不依赖得到完整 Gröbner 基。所有权不超过 42。[日志](triple168_ideal.log) 记录了 16 次成功约化。因 $h_{15},h_{16}$ 至少一个是单位，逐次得 $d_1=\cdots=d_4=0$。故仅余
$$
 \overline{\hat M}=X^6+4\bar d_5 X,\qquad \bar d_5\ne0 .
$$
该方向在第 4 节排除。

### 3.2 平方

设 $\overline{\hat M}=D^2$，$D$ 为首一三次且不等于 $X^3$。若 $D(0)\ne0$，配方 $\hat M=D_0^2+R_0$，以 $X^7D_0$ 为参考平方根。$R_0$ 非零时 $\hat T$ 第一层为 $-X^{14}R_0$ 模 $X^7D$ 的余式，除公因尺度后非零，因为 $D$ 与 $X$ 互素且 $\deg R_0<3$。它被 $X^7$ 整除，与 $\deg\Theta\le5$ 矛盾。$R_0=0$ 也不可能，因 $\hat T\ne0$。

若 $D(0)=0$，写 $D=X D_2,\ D_2=X^2+a X+b$。$\bar d_6$ 为 $(1+a z+b z^2)^{1/2}$ 的第 6 项，即
$$
 9b^3+2a^2b^2+a^4b+7a^6.
$$
它为零迫使 $ab\ne0$。此时可用 [SQUARE168](SQUARE168.md) 第 2.1 节于归一后的 0 点。即分解
$$
 \hat M=((X+\alpha)^2+\beta)(D_0^2+R_0),\quad \bar D_0=D_2,\quad \deg R_0\le1,
$$
并以 $k_i$ 表示该二次因子的平方根尾。$\hat T$ 首层由 $k_9,k_{10},k_{13},R_0$ 给出。在 $X^8$ 下初始余式为
$$
 -2D_2^2(k_9 X^7+k_{10}X^6+k_{13}X^3)
$$
（按共同尺度取剩余值）。若该层全为零，先由三角性迫使三个 $k_i$ 均更晚，再在外点模 $D_2$ 迫使 $R_0$ 更晚，矛盾。因此该尺度与 $\delta$ 同层。$\deg\Theta\le5$ 迫使 $k_{13}$ 参与首部，于是 $\Theta_4,\Theta_5$ 分别等于 $2ab,a^2+2b$ 乘同一非零常数。由 $\bar d_1=a/2$，$D_*$ 是 $a(b-a^2/2)$ 的非零倍数，必不为零，因为 $b=a^2/2$ 时上式 $\bar d_6=a^6\ne0$。

因而 (2) 给 $\bar d_7=0$。在变量 $b/a^2$ 下，$d_6,d_7$ 的剩余多项式公因子为 $b/a^2+3$，故 $D_2=(X-r)^2$，$r\ne0$。配方 $D_0=(X-s)^2+\lambda$，$\bar s=r$。$k_{13}$ 参与首部说明 $\alpha$ 非零且 $\beta/\alpha^2\equiv-1$，参考 [FOURTH168](FOURTH168.md) 第 1、2 节，或直接看 $k_9,k_{10}$ 的两个多项式。于是 $\delta\asymp\alpha^{13}$，该二次式的四次根第 5 项 $\kappa_5\asymp\alpha^5$。

令 $\eta$ 取 $\lambda,\kappa_5$ 的共同最低层。$\hat M$ 对应的归一四次根在该层只有
$$
 \left(\kappa_5 (X-s)/X+\frac{\lambda X^4}{2(X-s)}\right)_-
$$
对负幂尾有贡献。故 $d_i=O(\eta)$ 对 $i\ge6$ 成立，且 $d_6,d_7$ 至少一个达到该层，因两列的前两项行列式为 $-r^6/2\ne0$。此时 $g=O(t^{15}\delta)$，故 (3) 给 $d_6=o(\eta)$，于是 $d_7$ 达到该层。第 2 节中 $\mathbf j$ 的首部方向就是 $J_7$，与 $D_*\ne0$ 矛盾，平方情形全部排除。

## 4. 唯一非平方余例的精细展开

更换 $t$，使原四次根第 5 项恰为 $t^5$，即 $d_5=1$，必要时取五次根扩域。现在 $\hat M\equiv X^6+4X$，$h_{15}\equiv4$，取 $\rho=t^{15}$，故 (1) 给 $(u,v)=(5,-1)$。于是
$$
 h_{11}/t^4\equiv-1,\quad p=h_{12}/t^3\equiv7,\quad
 q=h_{13}/t^2\equiv9,\quad r=h_{14}/t\equiv5 .
$$

设 $d_1=a,d_2=b,d_3=c,d_4=e,d_6=f$，均为小量。第 3 节的递推现用特征零，$f$ 不再置零。对 $b,c,e,f$ 用以下四式
$$
 h_{12}=t^3p,\quad h_{13}=t^2q,\quad h_{14}=tr,\quad
 f=3td_7-3t^2d_8+t^3d_9+O(t^9).
$$
最后误差来自 $g/t^6$。在 $a,t,b,c,e,f$ 零点，前三式对 $b,c,e$ 的雅可比阵为 $12I$，最后一式对 $f$ 的偏导为 1。因而可以把 $p,q,r$ 看作整常系数，用 $a,t$ 的整幂级数求 $b,c,e,f$，误差仍为 $O(t^9)$。

记 $\hat R=\hat T\bmod\hat C$。给 $a,t$ 分别权 1、2，在有理数上截到权 10。脚本从零起把前三个误差分别除 12 回代，最后用右端回代，至截断恒等为止。所得式中
$$
 h_{11}=-\tfrac{308}{3} a^6+t^4 F(p,q,r)+\text{权大于 8 的项},\qquad
 F(7,9,5)\equiv4.
$$
所有分母在 13 处均为单位。先比较 $\nu a$ 与 $\nu t/2$，若前者较小或相等，上式 $a^6$ 独占首部，与 $h_{11}=O(t^4)$ 矛盾。故 $\nu a>\nu t/2$，所有权大于 8 的项都是 $o(t^4)$，再读出 $a^6/t^4\equiv6$。同一展开给出
$$
 \left(d_i/t^{10-i}\right)_{i=6}^{10}\equiv (6,3,6,2,5),\qquad
 \left(\hat R_i/t^i\right)_{i=4,3,2,1,0}\equiv(7,2,12,7,12).
$$
各项的整性与系数见 [日志](triple168_pure.log)。脚本以精确有理系数截断，未把 $p,q,r$ 的未定偏移当成零，只在读取最低非零权时降模。

### 4.1 读取末步

负幂尾的首层给
$$
 J/t^{10}\equiv -2y^3\left(y^3(6x^4+3x^3+6x^2+2x+5)\bmod x^5\right).
$$
这里 $J=B^2-S$，其中 $B=y^3 C+O(t^{10})$，$g$ 更晚。故 $\mathbf j/t^{10}\equiv (11,10,10)$。

求 $R=G\bmod B$ 时，$\deg G\le12$ 且 $G=O(t^{15})$，所以把除数换成 $y^3 C$ 的误差是 $O(t^{25})$。第 2 节中 $A=C^2+O(t^{10})$，故 $2y^6 A(S-y^6A)$ 在此取余后也是 $O(t^{25})$。从而
$$
 R\equiv y^{12}T-gH\pmod{y^3 C}
$$
到 $o(t^{20})$ 精度。模 $C$ 时，$T$ 的余式为 $t^{20}\hat R(x/t)$，除 $t^{20}$ 后降模为 $7x^4+2x^3+12x^2+7x+12$。而 $H$ 有因子 $x^{14}$，对此除数余式为 $O(t^{10})$，故 $gH$ 在这里可略去。模 $y^3$ 时仍只有常数 $-gH(1)$。

因 $\deg R\le6$，模 $C$ 的余式连同 $R'(1),R''(1)$ 唯一确定 $R$，其系数矩阵在剩余域上的行列式为 30。故 $R=O(t^{20})$，解得
$$
 R/t^{20}\equiv 8x^6+3x^5+x^4+7x^3+5x^2+6x+12,\qquad
 \mathbf e/t^{20}\equiv (8,3,2).
$$
第 2 节已给 $\mathbf Q/t^{30}\equiv(6,6,8)$。三列归一后行列式为 3，违反 $\Delta=0$，故最后余例不成立。

## 5. 核验材料

[线性首部和平方分支](triple168.py)、[日志](triple168.log)，[理想计算](triple168_ideal.py)、[日志](triple168_ideal.log)，[非平方方向的有理数展开](triple168_pure.py)、[日志](triple168_pure.log)。在 MF-01 目录下运行，保持 Python 断言开启。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_gate/triple168.py
python -B agent_gate/triple168_ideal.py
python -B agent_gate/triple168_pure.py
~~~
