# 170 分二次商在任意特征 13 扩域中的整体排除

2026 年 12 月 15 日。本地计算机辅助证明，未经外审，未作 Lean 形式化。可只用 [一元检验器](univariate170.py) 与 [小证书](A25.cert)、[主图证书](unit170.cert)、[零图证书](edge170.cert) 复核关键恒等式，无须重跑搜索。

**定理。** 对第 1 节中 $(10,17)$ 型首一多项式，若 $zg\ne0$，则七行与 $\Phi=0$ 不可能同时成立。允许 $Q(0)Q(z)=0$，无需假设任何消元主元非零。

因此原题 170 分及其反射的普通图不能有 $L_4=0$。只剩 $L_4\ne0$ 的四次商。本结论没有排除 170 分四次商，不能单独降低全局上界。

**方法来源。** 两图与九项基的整体搜索沿用 [176 分证书方案](../agent_cross/UNIT176.md)。对 170 分重新推导两种导数恢复、权 23 至 25 的补充式及本档的坐标变换，重新生成矩阵与证书。新行 $X_{35}$ 和 [此前发现的边界因子](QR170_BOUNDARY_FACTOR.md) 有关。下文独立给出它的必要性，不需要旧的 1539 阶一元矩阵或其计数结果。

## 1. 七行与末步第一对等式

沿用 [正规形](../NORMAL_FORM.md) 和 [降模普通图](../FINITE27_OVERLAP.md)。在特征 13 代数闭域中取 $z g\ne0$，
$$
 Q=x^5+a x^4+b x^3+c x^2+d x+e,\qquad
 P=x^{10}(x-z)^{17}Q+g(x^{26}-2z^{13}x^{13}).
$$
$P(0)=0,\ P(z)=-g z^{26}$。依次求首一平方根的多项式部分 $S=\lfloor\sqrt P\rfloor,\ B=\lfloor\sqrt S\rfloor$，均保留常数项。写 $G=S^2-P,\ J=B^2-S$，以下在 $x$ 的多项式中下标为幂次。按 $G_{12}$ 至 $G_9$ 的四行长除求 $L=L_4x^4+L_3x^3+L_2x^2+L_1x$，设 $E=G-BL$。七个必要式为
$$
 (X_9,X_{17},X_{18},X_{19},X_{21},X_{25},X_{20})
 =(J_7,G_{15},G_{14},G_{13},L_3-B_7 L_4/2,E_7-B_7E_8,L_4)=0.
$$
于是 $\deg G\le10,\ \deg L\le2$，且 $[y^6](y^{13}G(1/y))/(y^8B(1/y))=0$，这里取的是整个商的第六项。

再用
$$
 \Phi=J_6(E_5-B_5 E_8)-J_5(E_6-B_6 E_8)=0 .
$$
二次商时 $\pi(L^2)$ 的前两项为零。由 [末步边界检查](../ORDINARY27_EDGES.md) 保证所需的末步射影根有限非零，故前两式给 $w J_i=E_i-B_i E_8$，$i=6,5$，消去 $w$ 即可。证明中未把 $\Phi$ 当作末步的充分条件。

## 2. 微分导出的补充式

### 2.1 微分式和恢复

本节沿用 [微分恒等式](../ORDINARY27_ZERO.md)、[导数缺项](CUT170.md) 以及 [176 分的两图证明](../agent_cross/UNIT176.md)。为单独复核本档，列出 $k=3$ 时的推导。设
$$ A=(x-z)^4 Q+gx^3,\quad \gamma=g z^{13},\quad N=xA'-3A,\quad F_x=2xAS'-NS .$$
因 $P+\gamma x^{13}=x^{10}(x-z)^{13}A$，有 $xAP'=N(P+\gamma x^{13})$。直接整理得
$$ S F_x=xA G'-NG+\gamma x^{13}N .$$
右侧次数至多 22，故 $\deg F_x\le6$。把 $x=1/y$ 代入，记
$$
 W=y^9 A,\ H=y^{16} S,\ C=y^8 B,\ R=y^{13}G,\ F=y^6F_x,\quad
 \theta=y\partial_y,\quad T=2(3-\theta)H,\quad Z=(1-zy)^3 .
$$
以下下标取 $y$ 的次数。由上两式和 $F_x$ 的定义分别得
$$ HF=(6W-\theta W)(\gamma-R)-W\theta R,\qquad
 y^{19}F=(\theta W)H-2W\theta H . \tag{1}$$
又 $A\equiv g x^3\bmod (x-z)^4$，$N\equiv0\bmod(x-z)^3$。故 $F_x\equiv 2g x^4 S'\bmod(x-z)^3$。翻转后，$F/\gamma\equiv T/(zy)^{13}\equiv T\bmod Z$，故 $U=(F/\gamma-T)/Z$ 是多项式。

令 $V=W^5,\ \mathcal M=ZV$。由于 $R$ 从第三项起，$H^2=W=C^4\bmod y^8$，$H/W^2=W^5\bmod y^8$。由 (1) 比较前八项得
$$ \mathcal M U=(7-\theta)(R/W)/\gamma\bmod y^8 . $$
所以 $U_0=U_1=U_2=0$，且 $[y^7]\mathcal M U=0$。另取
$$ I=\sum_{i=0}^6\frac{[y^i]C^3}{i+1} y^{i+1},\qquad \mathcal K=I\mathcal M.$$
按项抵消 $7-j$ 可得 $[y^7]\mathcal K U=[y^6](C^3 R/W)/\gamma=[y^6](R/C)/\gamma=0$。

由 $T_{16}=0,\ \deg F\le6$，在无穷远展开 $1/Z$ 得
$$
 u_0=u_1=u_2=u_3=0,\quad
 u_j=\sum_{i=j+3}^{15}\binom{i-j-1}2 z^{11+j-i}T_i=z^{11}U_j
 \quad(4\le j\le7).
$$
这里 $u_3=0$ 是为恢复未知第三项留的空位。对 $B_*\in\{\mathcal K,\mathcal M\}$ 各做一次
$$
 s_j=(B_*)_4 u_j\ (j\ne3),\qquad s_3=-[y^7]B_* u,\qquad
 F^{[B_*]}=\sum_{i=0}^6\left((B_*)_4 z^{11}T_i+[y^i]Zs\right)y^i .
$$
由两条第七项恒等式，$s=(B_*)_4 z^{11} U\bmod y^8$，所以 $F^{[B_*]}=(B_*)_4 z^{11}F/\gamma$。这一恢复不需要 $B_*$ 的第四项非零。

### 2.2 权 21、23、24、34、35

在特征 13，由 (1) 得
$$ \theta(HW^6)=-y^{19} V F/2 .$$
左侧在第 26 和第 39 项为零，因此下列三式为零
$$
 \psi=[y^7] V F^{[\mathcal K]},\qquad
 \chi=[y^{20}] V F^{[\mathcal K]},\qquad
 X_{35}=[y^{20}] V F^{[\mathcal M]} .
$$
再取 (1) 第二式第 22 项。$W_6 H_{16}$ 的乘数 $6-32$ 在本域为零，所以
$$ F_3=\sum_{i=7}^9(3i-44)W_i H_{22-i}=z^2\alpha $$
是多项式恒等式，因为 $i\ge7$ 的 $W_i$ 都含 $z^2$。余下两条短式为
$$ A_{23}=g F^{[\mathcal K]}_3-\mathcal K_4\alpha,\qquad A_{24}=g F^{[\mathcal M]}_3-\mathcal M_4\alpha .$$
插入恢复值立得零。

### 2.3 权 25 的小证书

变量 $(z,a,b,c,d,e,g)$ 权为 $(1,1,2,3,4,5,6)$。置 $M=9H_5+3H_1 H_4$。这个 $M$ 和本节的 $\mathcal M$ 不同。令
$$ Y=(X_9,X_{17},X_{18},X_{19},X_{20},X_{21},\psi,X_{25},A_{23},A_{24}).$$
[小证书](A25.cert) 定义十个多项式 $P_i$。每行 $(i,h,j,k,u,l,m,n,r)$ 把 $r z^h a^j b^k c^u d^l M^m g^n$ 加到第 $i$ 个乘数，行号从零起。十个乘数的项数为 $586,58,40,28,15,12,19,0,6,4$。每项总权加对应的 $Y_i$ 权为 26。

定义 $Q_{25}=(\sum_i P_i Y_i)/z$。检验器逐项相加并检查整除再作除法。即使只用 $z\ne0$ 也已知该多项式在真点为零。这组乘数来自 [trace25.py](trace25.py) 对 $cA_{23}$ 的低权规约和回溯，证明本身只需小证书。

## 3. 两个切片与实际输入

$H_5$ 中 $e$ 的系数为 7，$H_1,H_4$ 不含 $e$，故 $M$ 中 $e$ 系数为 $9\cdot7=11$。权缩放 $\lambda$ 使 $M$ 乘 $\lambda^5$ 且保持所有零式。故 $M\ne0$ 时取 $\lambda^5=M^{-1}$ 令 $M=1$，$M=0$ 时保持原样。以下 $l=0,1$，都用
$$
 e=(l-M|_{e=0})/11 .
$$
此处仍保留 $z$，不能另把 $z=1$ 作为归一化条件。

按照 [九项基的做法](../agent_cross/UNIT176.md)，在本档定义
$$
 t=c-(9z^3+7z^2a+za^2+10zb+8a^3+5ab).
$$
本篇 $t$ 只表示该三权变量。把 $c$ 按此式恢复后，直接展开得
$$
 X_9/2=tg+r(t),\quad [t^3]r=10,\quad \rho=r(0).
$$
令 $u=g+(r-\rho)/t$，这是处处有定义的多项式，$t=0$ 时 $u=g+r'(0)$。于是在 $X_9=0$ 上有 $tu=-\rho$。按此关系约去所有混合单项式后，
$$ X_{18}/8=u^3+\alpha_0 u^2+\beta_0 u+V_0(t),\qquad [t^6]V_0=7 .$$
这里 $V_0$ 至多六次，系数以及 $\rho,\alpha_0,\beta_0$ 都只依赖 $z,a,b,d,l$。乘以 $t$ 给出 $tV_0-\rho(u^2+\alpha_0u+\beta_0)=0$。用 $tu,u^3,t^7$ 三个首项可将任意积改写为下列九个生成元的线性组合
$$
 \mathcal B=(1,t,t^2,t^3,t^4,t^5,t^6,u,u^2),\qquad b_*=(0,3,6,9,12,15,18,6,12).
$$
按 $t^i u^j$ 的 $(i+2j,j)$ 从大到小约化，三条替换都严格下降。这里只需要替换保持真点处的相等，不依赖生成元在特殊纤维线性无关。

令
$$
 \mathcal F=(X_{17},X_{19},X_{21},X_{25},X_{20},\psi,\chi,A_{23},A_{24},Q_{25},X_{35},\Phi),
 \quad w=(17,19,21,25,20,21,34,23,24,25,35,37).
$$
所有 $\mathcal F_i$ 在真候选处都应为零。

## 4. 证书及核验方法

对各图使用相应文件，每行八个整数 $(0,D,k,A,B,D_0,h,v)$。令 $i=\lfloor k/9\rfloor,\ j=k\bmod9$，按从零开始的次序，将
$$
 v\,z^{D-w_i-(b_*)_j-A-2B-4D_0-5h}\ a^A b^B d^{D_0}l^h
$$
计入 $m_{ij}$。所有指数非负，同项求和模 13。$l=0$ 的证书只含 $h=0$。令 $R_*=\sum_{i,j}m_{ij}\mathcal B_j\mathcal F_i$。

在 $X_9=X_{18}=0$ 上，所得等式如下。

| 切片 | 证书 | $D$ | 乘数项数 | $R_*$ 的值 |
|---|---|---:|---:|---|
| $M=1$ | [unit170.cert](unit170.cert) | 60 | 125580 | $z^5$ |
| $M=0$ | [edge170.cert](edge170.cert) | 48 | 13216 | $z^{42}g$ |

若候选成立，每个 $\mathcal F_i=0$，故左边 $R_*=0$。两图右边分别是 $z^5$ 和 $z^{42}g$，因 $zg\ne0$ 均非零，矛盾。

文件 SHA-256 如下，空白与换行也包括在内。

~~~text
A25.cert     F41443F55B9EF52CB4CBCED0E7F97BB626C7808D43F42EE67E7E0A858D4770E2
unit170.cert  06DD79EA26A5E934A8530DC8AD062A202EAA1720F1E174A260C4A5D15306D00D
edge170.cert  E7FCAE52DC1708595FAEAE36CBFBE1E29985E23C7EC3C53746B2CE383FB80914
~~~

### 4.1 独立一元检验

[univariate170.py](univariate170.py) 不导入项目内任何 Python 文件，重建原始 $P$ 后用
$$ H=(P^\vee)^7(1-([y]P^\vee)^{13} y^{13}/2)\bmod y^{17},\qquad C=(P^\vee)^{10}\bmod y^9 $$
求根。式中第一个括号内的标量指 $([y]P^\vee)^{13}$，$P^\vee=y^{32}P(1/y)$。因为 $2\cdot7=1+13,\ 4\cdot10=1+3\cdot13$，两式均由 Frobenius 恒等式给出。只求正次商时，$C^{-1}=C^{12}\bmod y^4$。程序按第 2 节恢复全部附加式，直接从小证书计算 $Q_{25}$。

$t\ne0$ 时令 $g=-r/t$，则 $u=-\rho/t$。写 $P_9(t)=t^3 X_{18}|_{g=-r/t}$，直接核验其 $t$ 次数为 9、首项系数为 4。全部 $\mathcal F_i$ 关于 $g$ 的次数不超过 6。检查器计算
$$ \sum_i \left(\sum_j m_{ij}\,t^2\mathcal B_j|_{u=-\rho/t}\right)
 \left(t^6\mathcal F_i|_{g=-r/t}\right). $$
代入 $g=-r/t$ 时逐个次幂配平，不做有理函数约分。减去 $t^8$ 乘目标值后对 $P_9$ 取余，所得多项式恒为零。$t$ 可逆，故在这张图 $R_*$ 取所称值。

$t=0$ 时用 $u=g+r'(0)$ 和 $\rho=0$，在新的以 $g$ 排首位的多项式环计算。将 $R_*$ 减去目标值，先对 $X_{18}|_{t=0}$ 取余，再对 $\rho$ 取余。前者是首项为 $8g^3$ 的三次多项式。两个切片均得到零余式。故零分母、降次和非素域根都包括在内。

### 4.2 乘法表复核

另一条路径 [verify170.py](verify170.py) 从 [递推高行与九项基矩阵](matrix170.py) 重建全部 108 个乘法列。逐坐标相加后，非零图只剩常数坐标 $z^5$，零图得到 $z^{42}$ 乘原始 $g$ 的九个坐标。后者要点是原始 $g$ 与移位后的 $u$ 不同。[复算日志](verify170.log) 与 [一元检验非零图](univariate170_main.log)、[一元检验零图](univariate170_edge.log) 的结论一致。两个检验器都用有限域精确多项式运算，只有乘法表复核复用了找证书的输入生成器。

## 5. 检验入口与搜索记录

从 MF-01 目录运行。检验器只要求 Python、python-flint 和开启断言。若只复制文首四个文件到另一台已安装 python-flint 的机器，在对应文件夹执行 python -B univariate170.py 即可。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_five/univariate170.py
python -B agent_five/verify170.py
~~~

搜索使用 [分层主程序](global170.cpp)、[单层核](layer170.cpp)、[快速乘加](fast170.hpp)、[回溯](recover170.cpp) 以及 [零图目标](target170.py)。这些程序改编自 176 分的实现，编译开关保留原名。用 $M$ 补足每一项短少的 5 的倍数，$z$ 补齐其余权。在每一层只增加不含 $z$ 的列。权 47 起使用之前的主元乘低权变量得到新行，回溯时沿来源链把组合还原到原始 108 列。

主图在 [权 60](global_shift170_55_61.log) 找到 $z^5 M^{11}$，经 [回溯](global_recover170_60_0.log) 得到主图文件。零图删除所有含 $M$ 的项后，由 [单独搜索](global_edge170_unit_global170.txt_edge170.cert.log) 在权 48 获得 $z^{42}g$。本机按低优先级单核分段执行，最大一次记录的工作集约 407 MiB。搜索中的列数、秩或稳定性未用于证明，证书在导出后另行检验。中间缓存较大，分段检查点及消元带在核验后清理，保留生成代码和日志。

以下只用于复现搜索。使用 MSVC 及 AVX2，运行会覆盖对应证书。若要逐段清理磁盘，后一段成功完成后可删除上一段的 state 文件，glvl 文件要留到主图回溯完成。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_five/trace25.py
python -B agent_five/matrix170.py
python -B agent_five/target170.py
cl /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /D_CRT_SECURE_NO_WARNINGS /DFAST176 /Feagent_five\fast170.exe /Foagent_five\fast170.obj agent_five\global170.cpp
cl /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /D_CRT_SECURE_NO_WARNINGS /DFAST176 /DSHIFT176=47 /Feagent_five\shift170.exe /Foagent_five\shift170.obj agent_five\global170.cpp
cl /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /D_CRT_SECURE_NO_WARNINGS /Feagent_five\recover170.exe /Foagent_five\recover170.obj agent_five\recover170.cpp
cl /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /D_CRT_SECURE_NO_WARNINGS /DEDGEZERO /Feagent_five\edge170_unit.exe /Foagent_five\edge170_unit.obj agent_five\layer170.cpp
python -B agent_five/monitor170.py fast170 -1 40
python -B agent_five/monitor170.py fast170 40 44
python -B agent_five/monitor170.py fast170 44 46
python -B agent_five/monitor170.py shift170 46 51
python -B agent_five/monitor170.py shift170 51 55
python -B agent_five/monitor170.py shift170 55 61
python -B agent_five/monitor170.py recover170 60 0 11 agent_five/unit170.cert
python -B agent_five/monitor170.py edge170_unit agent_five/global170.txt agent_five/edge170.cert agent_five/target170.txt
~~~
