# 180 分的二次商不可能出现

2026 年 12 月 15 日。本地计算机辅助证明，未外审或 Lean 形式化。使用 [三档保持端点数据](FINITE27_OVERLAP.md) 和 [五次乘法正规形](NORMAL_FORM.md)。结论只针对 180 分的一类末步。此处从头排除 $L_4=0$，不需预先假定 $L_2\ne0$。

## 1. 消元输入

180 分在低端为 12 阶、高端为 15 阶。先把低端放在 0，高端放在 1，输出首一且在 0 处取值 0。降至特征 13 后，用 $z$ 表示齐次化的端点间距，最终 $z=1$。必要形状为
$$
 P=x^{12}(x-z)^{15}(x^5+a x^4+b x^3+c x^2+d x+e)
       +g(x^{26}-2 z^{13}x^{13}),\qquad z e g\ne0.
$$
后文 $B_i$ 表示 $B$ 的 $x^i$ 系数，$c_B=B_7/2$。取六个高行和 $L_4=0$，故 $L_3=0$。从 $G=BL+E$ 得
$$
 G_{12}=G_{11}=0,\qquad
 G_{10}=L_2,\qquad G_9=L_1+B_7 L_2,\qquad G_8=V .
$$
令 $T_i=G_{13-i}$。$T_3,T_4,T_5$ 为三个未知数。照 [高端六项展开](ORDINARY27_DOUBLE.md#2-把未知的高阶系数从四个减为两个)，先以 $[y^6]R/\widehat B=0$ 求 $T_6$，仍得
$$
 C_i=2\gamma (3-i)h_i+\sum_{j=3}^{i}(7+2i-3j)T_jh_{i-j}\qquad (0\le i\le6).
$$
[线性方程的推导](ORDINARY27_LINEAR.md#2-七行两未知数的线性方程) 给出 $C_5=C_6=0$、积分因子和高端一次取值这四行。再用从 $S^2-P$ 直接计算的三行 $T_3=L_2,T_4=G_9,T_5=G_8$，以及 $C_4=F(0)=z^2 e h_{16}$，共八行。取四行增广子式，除掉公共的 $z,e,g$ 因子，筛选除后权至多 25 的非零式。连同六个高行和 $L_4$ 一共 36 条。实现为 [ordinary27_columns.py](ordinary27_columns.py) 的 quad_high 输入。此时尚未加末步的投影相容条件。

## 2. 从一列读出唯一可能的点

使用 [分层移位](SHIFT13.md) 和权重 $(1,1,2,3,4,5,6)$，上限为 42。按 $z,g,z,e,z,z$ 的顺序指定轮次。前四轮实际追加 92、193、3409、4 行。在第 5 轮的权 6，保留的坐标列只剩一个。取该列对应的单项式为 $m$，下列各行都是按当前轮已得到的等式归约的结果。

$$
 (z^6,\ z^5a,\ z^4b,\ z^3c,\ z^2d,\ ze,\ g)
     = z^6(1,7,5,2,1,6,2).
$$
程序在压缩前先把每一项表示成 $m$ 的倍数，然后用 $z^6$ 所在行的非零系数相除。$z\ne0$，故 $m$ 必非零。这里不需要假定商环约化、维数稳定或所有解在素域中。直接令 $z=1$，在整个代数闭域中只有
$$
 (a,b,c,d,e,g)=(7,5,2,1,6,2)
$$
可能通过前面的条件。权 42 的列数仅作重放核对，单靠该数字不能得出这个点。

## 3. 独立代回

直接由该点的 $P$ 计算 $S=\lfloor\sqrt P\rfloor,\ B=\lfloor\sqrt S\rfloor$，两次开根均取首一且包含常数项。直接作 $G=S^2-P$ 除以 $B$ 的正次长除。六个高行确实为零，$Q(1)=9$，且
$$
 L=x^2+3x,\qquad j=(3,8,4),\quad \eta=(9,10,7),\quad q=(0,0,7).
$$
这三个向量均用正规形的**未缩放**记号。末步的公共射影根若在无穷远须有 $j=0$，若在零点须有 $q=0$，这里均不成立。若是有限非零的 $w$，前两行给出
$$
 3w=9,\qquad 8w=10.
$$
第一行要求 $w=3$，第二行要求 $w=11$。等价地，$3\cdot10-8\cdot9=10\bmod 13$。所以该点也被排除。计算见 [独立的逐系数复算](audit_ordinary27_quad.py)，只用整数、模运算和多项式乘法。

## 4. 复算与结论

在已配置的 MSVC 环境下运行

~~~powershell
cl /nologo /O2 /EHsc /std:c++17 /arch:AVX2 /DFROBENIUS /DLOWER_WEIGHT /DTARGET_LIMIT=32 /DPACK_13 /DEARLY_RELEASE /DSHIFT_Z /DSHIFT_LIMIT=4800 /DREAD_POINT /Fetmp\read13.exe /Fotmp\read13.obj border_rank.cpp
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B audit_ordinary27_quad.py
python -B verify_ordinary27_quad.py
~~~

[复算入口](verify_ordinary27_quad.py) 检查权 6 的实际坐标值，具体的读出代码在 [lower_weight.hpp](lower_weight.hpp)。输入已与消元时的文件逐字节核对。对反例而言，$L_4$ 在 13 上方必须是单位。结合 [四次商投影](ORDINARY27_DOUBLE.md)，180 分只剩 $L_4\ne0$ 且 $(q_1,q_2)\ne(0,0)$ 的情形。全局上界仍为 180。
