# 168，有限位置且两端值不同，二次商的排除

2026 年 12 月 15 日。本地计算机辅助推导，未外审或形式化。沿用 [余式的递推与边界排除](QUAD168_EDGES.md)，再用两组不同坐标交替消元，排除任意剩余域扩张中的二次商。未排除四次商。

## 1. 为什么用两套坐标

从 [一次商排除](LINEAR168.md) 得二次商时 $s\ne0$。由 [二次商的边界](QUAD168_EDGES.md) 得 $a\ne0$ 且 $q\ne0$，故前篇的行列式及式 (2) 均成立。$u,v,\gamma$ 均已知非零。

第一套坐标直接描述输入多项式。$W$ 的自由系数取前六个开方项及常数 $v$，也就是
$$
 (a,b,c,d,f,h,v,u,\gamma),\qquad
 (1,2,3,4,5,6,7,13,19)
$$
并列给出权重。这里 $h=h_6$，
$W=(1+ay+by^2+cy^3+dy^4+fy^5+hy^6)^2\bmod y^7+v y^7$，意为先截断到六次，再加末项。由 $P^\vee=(1-u y^{13})W-\gamma y^{19}$ 重新开方得到 $H$ 及 $\widehat B$。$G^\vee=H^2-P^\vee$。施加第 9 式及 $G^\vee_{17}=\cdots=G^\vee_{21}=0$。

把 $s=R_3,r=R_4$ 暂当作两个辅助未知量。$M=y^4 L(1/y)/\gamma=s y^2+(r-as/2)y^3$。按前篇 $C_5=0$ 得 $m$，按 $[y^6](R/\widehat B)=0$ 得 $l$，故 $(Y_1,\ldots,Y_6)=(0,0,s,r,m,l)$。$C$ 取第 0 到 4 项，用前篇递推定义 $Y,\Psi,A_*,V$。在 $W,H$ 已定时，下列 15 行对 $(s,r)$ 都是仿射的，构成矩阵 $\mathcal M$，使 $\mathcal M(1,s,r)^{\mathsf T}=0$。

1. $C_6=0$ 和 $D_7(Y)=0$。第二个条件保留了微分恒等式在无法求 $R_7$ 的位置上的要求。
2. $D_i(Y)+(34-i)W_{i-14}\Psi=0,\ i=15,\ldots,20$。
3. $G^\vee_{19+i}-\gamma Y_i=0,\ i=3,4,5,6$。
4. $vH_{16}-\gamma C_4=0$ 和 $v G^\vee_{26}-\gamma\Psi=0$。前者是 $F(0)=v S(0)$，后者是 $vR_7=\Psi$。
5. $[vA_*+\Psi V,j]=0$，这里方括号仍是前两行行列式。

任何三个行向量的行列式为零。[生成器](columns168.py) 只选部分三阶子式，约掉 $u,v,\gamma$ 的公因子，加入权不超过 32 的 38 行。删去其他子式不会导致错误排除。

## 2. 不用假设行列式非零

令 $\Delta$ 为 $\mathcal M$ 前两行后两列的行列式。第 2、3 列分别用第一列的相反数替换，得到两个分子 $s',r'$。代入第一列等于其余两列的线性组合，便有
$$
 s'=\Delta s,\qquad r'=\Delta r .
$$
对 [前篇式 (2)](QUAD168_EDGES.md) 中的 $x,y'$，将其仿射表示的 $(1,s,r)$ 替换为 $(\Delta,s',r')$ 得 $X,Y'$。乘上 $\Delta^2$ 的相容式成为
$$
 4X^2v'-4XY'u'+s'(2r'-5as'/4)(u')^2=0 .
$$
其权为 $29+12=41$，与此前的 $6+38$ 行合用。此式在 $\Delta=0$ 时约束会消失，但仍是必要条件。

## 3. 第一套坐标的低权推论

使用 [分层消元](border_rank.cpp)、[同层移位](SHIFT13.md) 和 [整行约幂](lower_weight.hpp)。上限 65，先按 $a$ 约幂，次按 $\gamma$ 约幂。得到 173、88 个等式。选择其中所有权不超过 24 的 60 条，导出单项式与系数对。这里的“约”每次都是验证同一行的每个非零项都含给定变量的相应幂次后，才能同除。$a$ 非零由前篇的第三个矛盾保证。

其中唯一的 6 权式为
$$
 4\Delta=5a^6+2a^4 b+3a^3 c+a^2 b^2+12a^2d+5b^3+4bd+c^2=0 .
$$
所以不能假设前两行可解出两个未知量。只加这一条未能直接低权排除，转用全部 60 条。这里的列数没有被用来推断解集大小。

## 4. 第二套坐标给出矛盾

改用 [前篇](QUAD168_EDGES.md) 的 $(a,b,c,s,d,r,f,u,\gamma)$，以那里求得的 $h_6,W_7$ 替换第一套坐标中的 $h,v$。任一实际候选都给出这样的两套坐标。取 $q\ne0$ 所需的 18 行（第 9 式、9 条 $G$ 取值、6 条递推式、前两行行列式和式 (2) 本身），再加入上段的 60 条。此时可使用未乘 $\Delta^2$ 的式 (2)，它是原来就成立的必要条件。没有从 $\Delta^2$ 倍的方程倒推。

同样先按 $a$ 后按 $\gamma$，权重上限 38。第一轮产生 1279 条新等式，第二轮出现 $\gamma^2=0$，与 $\gamma\ne0$ 矛盾。这一排除对任意剩余域扩张均成立，不需要最后的 $\gamma=d_0^{12}A(d_0)$ 关联式。故此图中 **只可能是四次商**。

## 5. 重建

[整段检查](verify_quad168_general.py) 同时核对两套坐标下的 $W,H,j$、六个高行、15 个仿射方程、两个投影量、$\Delta$ 与两个分子，以及权 41 式变换后恰为 $\Delta^2$ 乘原式。由 [读入程序](read_low168.py) 将 128 进制的九个指数恢复，逐项复算权重。全程保留断言。运行见 [记录](quad168_general.log)。一次低优先级单核重建约一分钟，实际用时依机器而变。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
cl.exe /nologo /O2 /EHsc /std:c++17 /arch:AVX2 /DFROBENIUS /DLOWER_WEIGHT /DORDINARY_UNITS /DUNIT_LINEAR168 /DTARGET_LIMIT=32 /DPACK_13 /DINLINE_PACK /DEARLY_RELEASE /DSHIFT_Z /DSHIFT_LIMIT=1800 /DREPORT168=24 /Fetmp\qproof168.exe /Fotmp\qproof168.obj border_rank.cpp
python -B verify_quad168_edges.py
python -B verify_quad168_general.py
~~~

