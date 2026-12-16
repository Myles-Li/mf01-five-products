# 168 分第二类覆盖索引

本地证明稿。处理两端至少 $(12,14)$ 阶，作 13 进规范后端点距离为单位，实际端值不同而降模后相同。允许任意有限分歧和剩余扩域，必要时可再扩域。以下只陈述从端点形状进入本类各篇的接口与覆盖。没有假设端点重数恰好为 12、14，或末步射影根必为单位。

## 1. 三类的分界

以 [正规形](../NORMAL_FORM.md) 的首一 32 次输出为起点，保留六高行及末步公共射影根。按 [INF168 第 1 节](../agent_cross/INF168.md) 将高端置于 0，低端置于 $-z$，减去高端值，写成
$$
 P=x^{13}(x+z)^{13}M_*+u_*x^{13}(x+z)^{12}+g_*K,\qquad
 K'=13x^{12}(x+z)^{12},\quad K(0)=0 .
$$
此处 $g_*\ne0$，$u_*+g_*=-zM_*(0)$。$v_*=u_*+13g_*/25$ 是 $x^{25}$ 的系数。用
$$
 \min\bigl(\nu z,\ \min_{1\le i\le6}\nu([x^{6-i}]M_*)/i,\ \nu v_*/7\bigr)
$$
作共同尺度，按权伸缩后继续沿用这些符号。因 $g_*=-25(v_*+zM_*(0))/12$，$u_*,g_*$ 亦整，先前可能的负赋值已覆盖。

* $\bar z\ne0,\bar g_*\ne0$ 归第一类。
* $\bar z\ne0,\bar g_*=0$ 即本类。因 $K(-z)/z^{25}$ 为单位，等价于端点距离为单位且端值差降零。
* $\bar z=0$ 归[第三类](../agent_cross/INF168_INDEX.md)。

## 2. 先按原六次式分流

在本类将低端置于 0，高端置于 $d$，减去低端值。原式整，$d$ 为单位。由 [FINITE168 第 1 节](FINITE168.md) 写成
$$
 P=y^{12}(y-d)^{14}M+\lambda H_{12},\qquad
 H_{12}'=y^{11}(y-d)^{13},\quad H_{12}(0)=0 .
$$
$H_{12}(d)$ 为单位，故 $\lambda\ne0,\bar\lambda=0$，长除得首一整六次 $M$。降模后 $\bar P$ 为平方当且仅当 $\bar M$ 为平方。令
$$
 A=(y-d)\bar M,\qquad v=A(0)=-\bar d\,\bar M(0)
$$
均按剩余域解释。这里的 $v$ 是 [FINITE168](FINITE168.md) 的 $F(0)$ 的剩余值。

|条件|去向|
|---|---|
|$\bar M$ 平方，$v$ 任意|[平方族索引](FINITE168_SQUARE_INDEX.md)，按 $\sqrt{\bar M}$ 在低、高端的重数共十对分流|
|$v\ne0$|[UNIT](../agent_cross/FINITE168_UNIT.md) 由微分恒等式和多项式消元强迫 $\bar M$ 平方，再进上一行|
|$v=0,\bar M$ 非平方|以下第 3、4 节|

特别是 UNIT 的结论只给平方性，排除平方的提升还须用首行。两处降模都取低端值为零，以免常数改变平方性。

## 3. 低端额外有根时的换元

置 $x=2y/d-1$，恢复输出首一。将原六次式同步换元，记作 $\widetilde M(x)=(2/d)^6M(d(x+1)/2)$。低端为 $-1$，高端为 1。令 $Y=x^2-1$，忽略常数，精确写
$$
 P=Y^{13}N+u(x-1)Y^{12}+gH,\qquad H'=13Y^{12},\quad H(0)=0.
$$
因 $\bar H=x^{13}$，由端值差唯一确定 $g$，且 $g\ne0,\bar g=0$。减去 $gH$ 并调整常数使两端均为零，除以 $(x-1)Y^{12}$ 后是整首一七次式，再除以 $x+1$ 得商 $N$ 和余数 $u$。高端第 13 项为零给出
$$
 u+g=-2N(1).
$$
降模时上述七次式为 $(x-1)\overline{\widetilde M}$，所以 $\bar u=-2\overline{\widetilde M}(-1)=0$，并且
$$
 \bar N(1)=0,\qquad
 \bar N=\frac{x-1}{x+1}\overline{\widetilde M},\qquad
 \bar P=(x^{26}-1)\bar N .
$$
这三式使用的是剩余域，在特征零中须保留独立的 $u$ 和 $g$。若实际 $u=0$，各篇按 $\nu0=\infty$ 处理，只有首部强迫某量非零后才除以它。

按 [FROB13 第 1、4 节](../FROB13.md) 取 $Z=1,\gamma=0$，得到 A、B、C 三族的并。该判据只用剩余多项式、六高行和射影共根。选择末步射影坐标时令至少一个为单位。若实际商 $L=0$，可取 $(0:1)$。

## 4. 三族与交点

以下 $\bar N$ 的系数都在剩余域。允许重复覆盖。

### A. $\bar N=D^2$，$D=x^3+a x^2+b x+c$

由 $D(1)=0$，$\overline{\widetilde M}=Y(D/(x-1))^2$，在两端根重数均为奇数，所以这里原六次式非平方。

|条件|排除位置|
|---|---|
|$c\ne0$，首层矩阵正常秩|[A 第 2、3 节](../agent_cross/FINITE168_A.md)，四条参数曲线、八个不可约因子，含二重因子|
|$c\ne0$，降秩|[A 第 4 节](../agent_cross/FINITE168_A.md)，唯一位置 $D=Y(x+3)$|
|$c=0,b\ne0$|第 9 式迫使 $a=0,-3,5,-2$。$a=0$ 即 $D=xY$，进 [E](../agent_cross/FINITE168_E.md) 的 $t=0$。其余由 [A 第 5 节](../agent_cross/FINITE168_A.md) 排除，含 $\bar j=0$|
|$b=c=0$|$D=x^2(x-1)$，见 [A 第 6 节](../agent_cross/FINITE168_A.md)|

### B. $\bar N=(x^2+t)D^2$，$D$ 首一二次

* $t=0$ 回到 A，$t=-1$ 给 $\overline{\widetilde M}=(x+1)^2D^2$，归[平方族](FINITE168_SQUARE_INDEX.md)。
* 其余 $t$ 有 $D(1)=0$，写 $D=x^2+a x-1-a$。若 $a=0$ 归 [E](../agent_cross/FINITE168_E.md) 的 $t\ne0,-1$。
* 若 $a\ne0$，按 $t+(a+1)^2$ 非零、为零分别归 [B 第 2、3 节](../agent_cross/FINITE168_B.md)，包括碰撞后三根全等和判别式为零的情形。

### C. $\bar N$ 偶，满足 FROB13 的第三族关系

用 $\bar N(1)=0$ 写成 $Y^3+XY^2+VY$。第三族关系化成 $X(X^2+2V)=0$。此时
$$
 \overline{\widetilde M}=(x+1)^2(Y^2+XY+V).
$$
若括号内是平方，首一平方根的 $x$ 项必为零，故 $X^2-4V=0$。与第三族关系合用得 $X=V=0$，即 $\bar N=Y^3$，归[平方族](FINITE168_SQUARE_INDEX.md)。余下 $X=0,V\ne0$ 为 C1，$X\ne0,V=-X^2/2$ 为 C2，见 [C](FINITE168_C.md)。该篇第 1 节的 $M$ 对应此处的 $N$。

## 5. 核查范围

[平方族独立复核](../agent_cross/AUDIT_FINITE168_SQUARE.md)、[三重根复核](../agent_cross/AUDIT_TRIPLE168.md)、[A、B、E、UNIT 独立复核](AUDIT_FINITE168_NONSQUARE.md) 分列计算与精度检查。C 的复核另由主线负责。以上索引不依赖 [FINITE168 第 4 节](FINITE168.md) 的一次剩余域枚举，亦不由本类单独推出所有分数的结论。
