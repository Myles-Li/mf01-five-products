# 三档共同的长除恢复公式

2026 年 12 月 15 日。特征 13 的代数闭域。这里同时处理 180、176、170 分的二次商与四次商，不需要第四步余式的某个指定坐标非零。起点是 [176 分的低端恢复](agent_cross/FOUR_MERGE.md) 和 [三档递推](ORDINARY27_HIGHJ.md)。本篇延长到第 18 项，解决原递推不能确定的第 7 项。本地证明，未外审或形式化。

## 1. 目标和记号

采用 [三档端点](ORDINARY27_PROJECTION.md) 的 $k=1,2,3$，有 $z e g\ne0$。下标指反转后 $y$ 的幂次，$G_i,L_i$ 则仍按原变量 $x$ 的幂次。置
$$
 y=1/x,\quad\theta=y\,d/dy,\quad v=z^{13},\quad\gamma=gv,\quad
 W=(1-zy)^{1+k}y^5 Q(1/y)+g y^6,\quad
 H=y^{16}S(1/y),\quad C=y^8 B(1/y).
$$
取 $R=y^{13}G(1/y)$，这里没有除以 $\gamma$。因高六式，
$$
 R_0=0,\quad \deg R\le13,\quad R_1=r=L_4,\quad R_2=3C_1r/2,\quad
 [y^6](R/C)=0,\quad H^2=(1-vy^{13})W+y^{19}(R-\gamma).
$$
以前可从前六项出发递推，但 $y^7$ 的系数会乘零。下面先解 $r$，再用 $W_{6+k}=(-z)^{1+k}e\ne0$ 恢复这个缺失项。

## 2. 源项和延长

记
$$
 F=y^{-19}\big((\theta W)H-2W\theta H\big),\qquad
 V=F-2\gamma(3-\theta)H.
$$
$F$ 即 [微分恒等式](ORDINARY27_ZERO.md) 的 $\gamma f$，至多 $3+k$ 次。由 $H^2$ 的公式和乘积法则，有
$$
 W^2(7-\theta)(R/W)=HF-\gamma(6-\theta)W .
$$
在模 $y^{19}$ 下代入 $V$，由 $(6-\theta)H^2\equiv(1-v y^{13})(6-\theta)W$ 得
$$
 (7-\theta)(R/W)\equiv
 U V+\gamma v y^{13}(7-\theta)(1/W),\qquad
 U=W^5\big(1-(W_1^{13}+v)y^{13}/2\big).
$$
这里 $U\equiv H/W^2$，因为 $W^{13}\equiv1+W_1^{13}y^{13}$ 且 $H$ 常数项为 1。若略去 $W_1^{13}$，第 14 项起会产生错误。

前面三个系数给出 $V_0=0,V_1=6r,V_2=W_1r$。从第 3 项起直接展开定义，
$$
 V_i=2(i-3)\gamma H_i+
 \sum_{j=i+3}^{6+k}(3j-2(i+19)) W_j H_{i+19-j}
 \quad(3\le i\le18).
$$
越界的 $H_i$ 取零。求和在 $i=3,j=6$ 的乘数是 $-26=0$，其余 $j\ge7$ 对应的 $W_j$ 都有 $z^2$ 因子。所以有 $V=V^{(0)}+r V^{(1)}$，$V^{(1)}=6y+W_1y^2$，$V^{(0)}$ 每项均含 $z^2$。

## 3. 两个分母与一个确定的补项

对 $i=0,1$ 记
$$
 Y^{(i)}= W\sum_{0\le n\le18,\ n\ne7}
 \frac{[y^n]UV^{(i)}}{7-n}y^n\bmod y^{19}.
$$
取 $A=Y^{(0)}+\gamma v y^{13}$，$B_*=Y^{(1)}$。在 $0,\ldots,18$ 中，$7-n$ 仅在 7 处为零。因此
$$
 R=A+r B_*+\sigma y^7W\bmod y^{19}.
$$
另有两个一次条件 $K_i+D_i r=0$，其中
$$
 (K_6,D_6)=[y^6](A/C,B_*/C),\quad
 (K_7,D_7)=[y^7](UV^{(0)},UV^{(1)}).
$$
第一式来自长除，第二式来自刚才无法用除法处理的第七行。

**$D_6,D_7$ 不会同时为零。** 在原六式中加这两个量，权上限 36，顺序 0605600，按 [分层程序](SHIFT13.md) 计算。三个 $k$ 的第一轮分别加入 1260、1348、1376 行。下一轮先后得到 $eg=0,eg=0,g=0$，均矛盾。两套系数储存和本层运算路径分别重算通过。

由此在任一非零行取 $r=-K_i/D_i$。因 $13+k>13$，真实 $R$ 的这一项必为零。唯一恢复式为
$$
 \boxed{\displaystyle
 \sigma=-\frac{A_{13+k}+r (B_*)_{13+k}}{(-z)^{1+k}e}} .
$$
故 $G_6=A_7+r (B_*)_7+\sigma$。另有 $14\le n\le18$ 的全部检查
$$
 A_n+r(B_*)_n+\sigma W_{n-7}=0 .
$$
其中 $n>13+k$ 的行完全没有 $\sigma$。必须保留两个一次条件和真实高六行，公式本身不是充分性结论。

## 4. 对末步的作用

记 $c_B=C_1/2,\ p=(C_2-c_B^2)/2,\ h=C_3/2-c_Bp,\ \Theta=\partial_g J_7$。置 $\alpha=[y^3]A/C,\beta=[y^4]A/C$，均指取商之后的系数。由前四项，三档统一有
$$
 L_2=\alpha+p r,\qquad L_1=\beta+(h-2\Theta)r.
$$
展开 $q=\pi(L^2)$，前两行是
$$
 q_1=2r\alpha,\qquad q_2=2r(\beta+c_B\alpha)-4\Theta r^2.
$$
第三行的 $r^2$ 系数为
$$
 N=p(2h-4\Theta-c_Bp)-2c_B^2(h-2\Theta)-C_5+c_B C_4
   =2D_6+\Theta T,
$$
$$
 T=3a^2+5b+2(k+1)za+\epsilon_k z^2,\qquad
 (\epsilon_1,\epsilon_2,\epsilon_3)=(4,3,0).
$$
所以 $q_3+T q_2/4-2r(K_6+D_6r)$ 至多一次。由第 3 节，$\eta=\pi(E)$ 三行也均可按仿射函数算出。第二行的 $r^2$ 项还可用任一非零的 $D_i$ 化为一次。于是只需保留原来一个 $w$ 的三个二次方程，所有线性恢复在 $r=0$ 也合法。这个结果没有排除孤立点。

## 5. 复算

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B verify_ordinary27_recover.py
python -B verify_ordinary27_recover.py --cross
~~~

[脚本](verify_ordinary27_recover.py) 在原七个符号变量上计算两行、验明分母、$z^2$ 整除及第 4 节的恒等式。另以四个实际通过高六式的素域输入为种子，逐一作 12 种缩放，将前 19 项与直接开方平方相减比较。170 分的两个种子分别有 $e=0$ 或 $g=0$，只在 $e\ne0$ 时测试除法。这些样例不用于证明所有扩域的结论。
