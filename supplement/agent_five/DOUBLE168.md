# 168 分有限图，排除四次商且平方投影前两项为零

2026 年 12 月 15 日。本地计算机辅助证明，尚未形式化。使用 [有限图规范](../UNIT168_PIVOT.md) 第 1 节和 [正规形](../NORMAL_FORM.md) 的六条高行、末步齐次二次式有公共射影根。下文在特征 13 的任意扩域中计算。

**结论。** 若端点距离、端点值差降模后均非零，$L$ 为四次商，则
$$
       (Q_1,Q_2)\ne(0,0),\qquad Q=\pi(L^2).
$$
结合 [一次商排除](../LINEAR168.md)，这张图里 $Q_1=Q_2=0$ 当且仅当商次数为 2。本文不涉及一般四次商或二次商的排除，也没有使用 169 分的末步精度论证。

## 1. 四次商只余一个参数

仍记低端为 $0$，高端为 $d_0$，
$$
 P=x^{12}(x-d_0)^{13}A(x)-\gamma x^{13},\quad
 u=d_0^{13}\ne0,\quad\gamma=d_0^{12}A(d_0)\ne0,\quad v=A(0)\ne0 .
$$
$A$ 首一七次。$v\ne0$ 只借用 [有限图规范](../UNIT168_PIVOT.md) 中由 [FROB13](../FROB13.md) 排除 $A(0)=0$ 的一步。之后把 $u,\gamma$ 当作独立变量，未用其余端点等式。设 $S=\lfloor\sqrt P\rfloor,\ B=\lfloor\sqrt S\rfloor,\ G=S^2-P,\ J=B^2-S$，$L$ 为 $G/B$ 的正次商，$E=G-BL$。在这一坐标，六条高行保证
$$
 \deg G\le12,\qquad J_7=0,\qquad L_3=(B_7/2)L_4,\qquad E_7=B_7 E_8 .
$$
按 $x$ 的实际次数作下标。改记 $y=1/x$，写
$$
 W=y^7 A(1/y),\qquad H=y^{16}S(1/y),\qquad
 b=y^8B(1/y),\qquad R=y^{13}G(1/y)/\gamma .
$$
用 $h_i,b_i,R_i$ 表示 $y^i$ 系数。特别地 $W_0=h_0=b_0=1,\ W_7=v$，$p=R_1=L_4/\gamma\ne0$。设
$$
 q=b_1/2,\qquad r=(b_2-q^2)/2,\qquad s=(b_3-2qr)/2 .
$$
假设 $Q_1=Q_2=0$。由 $L^2-L_4^2 B$ 的六、五次项为零，
$$
      L=\gamma p(x^4+qx^3+rx^2+sx).
$$
这里用到 $p\ne0$，这也是后面唯一要约去的 1 权变量。于是
$$
 Q_3=(\gamma p)^2 K,\qquad K=2rs-qr^2-2q^2s-b_5+qb_4 .
$$
定义
$$
 T=p(1+qy+ry^2+sy^3),\qquad
 D=yb(T+k y^4),\qquad k=E_8/\gamma .
$$
则 $R-D$ 在 0 至 6 次上全为零，因 $E-E_8 B$ 至多六次。$R_1,\dots,R_4$ 直接读出，$R_5=m$ 决定 $k=m-[y^4](bT)$，从而也确定 $R_6$。这一步不假设 $K\ne0$。

## 2. 低次求解及 11 个输入等式

设 $N=xA'-A,\ F=2xAS'-NS$，此处撇号对 $x$ 求导。原式微分给
$$
        SF=xAG'-NG+\gamma x^{13} N .
$$
右侧至多 20 次，故 $F$ 至多四次。记 $C=y^4 F(1/y)/\gamma$，$\theta=y\,d/dy$，则
$$
       HC=(6W-\theta W)(1-R)-W\theta R. \tag{1}
$$
因 $y^{32}P(1/y)=W(1-u y^{13})-\gamma y^{19}$，有 $W\equiv H^2\bmod y^{13}$。故对 $0\le i\le 7$
$$
       C_i=2(3-i)h_i+\sum_{j=1}^i(7+2i-3j)R_j h_{i-j}. \tag{2}
$$
注意 $i=7$ 时 $R_7$ 系数恰为零。给定 $p,h_1,\ldots,h_5$，上述三式 $C_5=C_6=C_7=0$ 依次唯一解出 $m,h_6,h_7$，对应主元为 $2,-6,-8$。$R_6$ 只用 $b_1,\dots,b_5$ 和 $p,m$，所以没有隐式限制或新的除零例外。

现在取 $W=H^2\bmod y^8$。由 $W(1-u y^{13})-\gamma y^{19}$ 作两次首一开方，分别保留到 16 和 8 次，得到 $H,b$。设
$$
       G^*=H^2-W(1-u y^{13})+\gamma y^{19},\qquad J^*=b^2-H.
$$
实际输入的前 11 条等式为
$$
 W_7-v=0,\quad J^*_9=0,\quad [y^i](G^*-\gamma y^{19}D)=0
 \quad (17\le i\le25).
$$
特别地 $G^*_{20}=\gamma p$，没有把 $p$ 同 $h_1$ 混同。

## 3. 由 7 个输入等式恢复低层投影

置
$$
 \mathcal E(Z)=(6W-\theta W)(1-Z)-W\theta Z-HC .
$$
因为 $\mathcal E(Z+\lambda y^7W)=\mathcal E(Z)$ 在特征 13 恒成立，取 $t=R_7$，令 $Y=R-t y^7W$。于是
$$
 \mathcal E(Y)=0,\qquad Y_7=0,\qquad Y_{14}=-tv,\qquad \deg Y\le14 .
$$
$Y_i=D_i$ 对 $i\le 6$ 成立。对 $i=8,\ldots,14$，$\mathcal E(Y)_i$ 中 $Y_i$ 的系数为 $-(6+i)\ne0$，故逐项唯一恢复 $Y$。设 $\psi=-Y_{14}=tv$，不用约去 $t$。这与 [recurrence168.py](../recurrence168.py) 中先保留到第 13 项、再处理第 14 项的写法相同。必须保留的下一组七式取为
$$
 \mathcal E(Y)_i=0\quad(15\le i\le20),\qquad v h_{16}-\gamma C_4=0 .
$$
最后一式来自 $F(0)=A(0)S(0)$。没有使用其他剩余行。

## 4. 第 19 条等式兼容所有退化情况

令 $A_0=(Y-D)_7,\ A_1=(Y-D)_8$，这里 $A_0,A_1$ 是新标量。设 $j=\pi(J),e=\pi(E)$。由 $R-D=y^{13}(E-E_8B)(1/y)/\gamma$，
$$
       \frac v\gamma (e_1,e_2)=(vA_0+\psi,vA_1+W_1\psi),\qquad
       (j_1,j_2)=(J^*_{10},J^*_{11}).
$$
令 $M=(vA_0+\psi)j_2-(vA_1+W_1\psi)j_1$。加入
$$
                         K M=0 . \tag{3}
$$
事实上若存在 $[\alpha:\beta]$ 使 $4\alpha^2 j-4\alpha\beta e+\beta^2 Q=0$，则三列行列式为零。由于 $Q_1=Q_2=0$，它就是 (3) 乘一个非零因子。这里从未要求 $j_1,j_2$ 至少一个非零，亦未除以 $Q_3$。这样包含 $\alpha=0$、$\beta=0$ 与 $K=0$。特别是 $M=0$ 单独不能无条件使用。$K,M$ 的权重分别为 5、25。

## 5. 证书及所用非零量

[生成器](double168.py) 的 19 式按以下顺序排列

|组别|权|
|---|---|
|$W_7-v,\ J^*_9$|7，9|
|$G^*-\gamma y^{19} D$|17 至 25|
|$\mathcal E(Y)$|15 至 20|
|$F(0)$|23|
|$KM$|30|

共 13596 个非零项。程序中的变量顺序及权如下

|序号|0|1|2|3|4|5|6|7|8|
|---|---|---|---|---|---|---|---|---|---|
|变量|$p$|$h_1$|$h_2$|$h_3$|$h_4$|$h_5$|$v$|$u$|$\gamma$|
|权|1|1|2|3|4|5|7|13|19|
|已知非零|是|无要求|无要求|无要求|无要求|无要求|是|是|是|

第一列 $p$ 的指数不写入文件，根据齐次权恢复。[原有检查程序](../watch168.hpp) 输出中的字母 a 在本次输入专指序号 0 的 $p$。序号 1 的 $h_1$ 可为零。检查程序只读 $p^a v^b u^c\gamma^d$ 的位置。权 35、轮次 60 的计算如下。

1. [分层消元](../border_rank.cpp) 第一轮只对整行约去共有的 $v$ 幂。新增 67 行，共 123742 项，最低权为 15。每行用 [整行降权](../lower_weight.hpp) 复查所有项可除。
2. 第二轮才使用 $p$。在同权层将每一项都含 $p^j$ 的关系乘以权为 $j$ 的某变量再除 $p^j$。旧、新关系均在候选点为零。权 32 在单项式 $u\gamma$ 处读到空的规约行，即
$$
                              u\gamma=0 .
$$
这和图的假设矛盾。只有上述四个已知非零的变量用于监看，实际除法只用了 $v,p$。没有约去末步参数、$K$、$M$ 或 $h_1$。

该推论不要求分层程序找出全部关系。每一步仅将已得单项式等式乘一个变量，把同一项的两种表达式相减，再加入当层原始等式。系数消元使用 $\mathbf F_{13}$ 的非零常数作主元。规约行为空给出等式，不用维数上界判定无根。完整分层及压缩方式参见 [SHIFT13](../SHIFT13.md)。

## 6. 复算与独立输入审计

在含 MSVC 的 x64 开发者命令行，工作目录为 MF-01，使用 Python 与 python-flint，并保留断言。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
cl.exe /nologo /O2 /std:c++17 /arch:AVX2 /EHsc /DWATCH168 /DFROBENIUS /DLOWER_WEIGHT /DORDINARY_UNITS /DUNIT_LINEAR168 /DTARGET_LIMIT=35 /DPACK_13 /DEARLY_RELEASE /DSHIFT_Z /DSHIFT_LIMIT=4800 /DINLINE_PACK /Fe:agent_five\dblwatch.exe /Fo:agent_five\dblwatch.obj border_rank.cpp
python -B agent_five/audit_double168.py
python -B agent_five/double168.py
~~~

[第二种符号生成](audit_double168.py) 对 $\mathbf F_{13}[y,p,h_1,\ldots,h_5,v,u,\gamma]$ 作整式截断，按 $H=(y^{32}P(1/y))^{85}\bmod y^{17}$、$b=W^{10}\bmod y^9$ 取根。前式用 $2\cdot85=1+13^2$，后式用 $4\cdot10=1+3\cdot13$。直接以微分方程右侧除以 $H$ 得 $C$，并将 (1) 改写为
$$
       (\theta+6)(Y/W)=(6W-\theta W-HC)/W^2 .
$$
分式右侧用 $W^{167}$ 作逆平方至第 14 项。除第 7 项外逐项除 $6+i$，最后补第 7 项使 $Y_7=0$。两条途径的 19 个多项式逐系数一致，独立解析文件 [double168.in](double168.in) 还原 $p$ 的指数后也一致。

另去掉编译选项 /DPACK_13、/DINLINE_PACK，改为 /Fe:agent_five\dblcross.exe 和 /Fo:agent_five\dblcross.obj，运行下式得到相同两行关键输出。

~~~powershell
python -B agent_five/double168.py agent_five/dblcross.exe
~~~

~~~text
pass 0 new 67 terms 123742 first 15
zero at 32 exponents (a,v,u,g) 0 0 1 1
~~~

两个版本使用同一套分层、移位及约除逻辑，交叉检查的是系数存储与运算路径。符号输入已独立核查，末段分层程序没有独立形式化。
