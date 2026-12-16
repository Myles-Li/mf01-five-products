# 176 分二次商的整体排除

2026 年 12 月 15 日。本地计算机辅助证明，未外审或 Lean 形式化。检验仅需两份多项式证书与[独立检查器](univariate176.py)，不必重跑找证书的搜索。

**定理。** 在任意特征 13 的域上，对应 $(11,16)$ 的下列首一多项式族，只要端点间距和端点值差都非零，六个高式、$L_4=0$ 与 $\Phi=0$ 就不可能同时成立。其中 $\Phi=j_1\eta_2-j_2\eta_1$ 仅使用末步的前两行。这个排除覆盖所有扩域，不需要假设 $Q(0)$ 或 $Q(z)$ 非零，也不需要先证明任何消元分母非零。

**推论。** 反例若来自 176 分及其反射，在 13 上方的每个普通图中都必须有 $L_4\ne0$，故只剩四次商。这里使用 [端点保持](../FINITE27_OVERLAP.md)、[一次商排除](../ORDINARY27_LINEAR.md)和[末步边界](../ORDINARY27_EDGES.md)把原题送入下述必要条件。本文没有排除 176 分四次商，不能单独降低全局上界。

## 1. 精确方程

允许扩到代数闭域。置
$$
 Q=x^5+a x^4+b x^3+c x^2+d x+e,\qquad
 P=x^{11}(x-z)^{16}Q+g(x^{26}-2z^{13}x^{13}),\qquad zg\ne0.
$$
此处 $P(0)=0,\ P(z)=-g z^{26}$。按[正规形](../NORMAL_FORM.md)记
$$
 S=\lfloor\sqrt P\rfloor,\quad B=\lfloor\sqrt S\rfloor,\quad
 G=S^2-P,\quad J=B^2-S .
$$
对首一偶次多项式，在无穷远开首一平方根并取包含常数的多项式部分。将 $G$ 的 13 至 15 次项舍去后除以 $B$，取商的严格正次部分 $L$，令 $E=G-BL$。用 $x$ 次数作下标。七式依次为
$$
 \begin{aligned}
 (X_9,X_{17},X_{18},X_{19},X_{21},X_{25},X_{20})
 =(J_7,G_{15},G_{14},G_{13},L_3-B_7L_4/2,E_7-B_7 E_8,L_4).
 \end{aligned}
$$
设七式全零，则 $\deg G\le10,\ \deg L\le2$。另要求
$$
 \Phi=J_6(E_5-B_5 E_8)-J_5(E_6-B_6 E_8)=0 .
$$
这就是末步的必要式。事实上 $q=\pi(L^2)$ 的前两项为零，若有有限非零 $w$ 使 $4w^2j-4w\eta+q=0$，其中 $j=\pi(J),\eta=\pi(E)$，则前两项要求 $wj_i=\eta_i$，两式消去 $w$ 即得 $\Phi=0$。后文只用此必要式，无须反向恢复参数。

## 2. 补充关系的推导

### 2.1 一条微分式

置
$$
 A=(x-z)^3Q+g x^2,\quad N=xA'-2A,\quad\gamma=g z^{13}.
$$
因 $P=x^{11}(x-z)^{13} A-\gamma x^{13}$，有 $xA P'=N(P+\gamma x^{13})$。由 $G=S^2-P$ 得
$$
 S F_x=xA G'-NG+\gamma x^{13}N,\qquad F_x=2xAS'-NS.
$$
右侧次数至多 21，故 $\deg F_x\le5$。令 $y=1/x$，$\theta=y\partial_y$，
$$
 H=y^{16}S(1/y)=\sum h_i y^i,\quad C=y^8 B(1/y),\quad
 W=y^8 A(1/y)=(1-zy)^3 y^5Q(1/y)+g y^6,
$$
$$
 R=y^{13}G(1/y),\quad F=y^5 F_x(1/y),\quad
 T=2(3-\theta)H,\quad Z=(1-zy)^2.
$$
这里 $R,F$ 都未除以 $\gamma$。翻转微分式及 $F_x$ 的定义分别给出
$$
 HF=(6-\theta)W\cdot(\gamma-R)-W\theta R,\qquad
 y^{19}F=(\theta W)H-2W\theta H .\tag{1}
$$
式中 $(6-\theta)W$ 指 $6W-\theta W$。由于 $A\equiv gx^2$ 且 $N\equiv0\bmod(x-z)^2$，有
$$
 F_x\equiv2g x^3 S'\pmod{(x-z)^2}.
$$
所以 $F/\gamma\equiv T/(zy)^{13}\equiv T\bmod Z$，最后一步用 $(1-zy)^{13}=1-(zy)^{13}$。于是
$$
 U=(F/\gamma-T)/Z
$$
是多项式。

### 2.2 从 $U$ 恢复一个无分母的多项式

由七式 $R$ 从三次开始，且 $[y^6]R/C=0$。后式是将 $G$ 除以 $B$ 后 $E_7-B_7E_8=0$ 的翻转。由开根定义 $W\equiv H^2\equiv C^4\bmod y^8$，且 $H\equiv W^7\bmod y^8$，后者因为 $W^{13}=1+O(y^{13})$。由 (1) 得
$$
 M U\equiv (7-\theta)(R/W)/\gamma \pmod {y^8},\qquad M=ZW^5.
$$
事实上 $H(F-\gamma T)=W^2(7-\theta)(R/W)\bmod y^8$，而 $H/W^2\equiv W^5$。先读出 $U_0=U_1=U_2=0$。令
$$
 I=\sum_{i=0}^{6}\frac{[y^i]C^3}{i+1}y^{i+1},\qquad K=IM,\qquad\delta=[y^4]K.
$$
通过上述同余逐项除以 $7-j$，$0\le j\le6$，得
$$
 [y^7]K U=[y^6]C^3 R/W\,/\,\gamma=[y^6]R/C\,/\,\gamma=0.
$$
又 $T_{16}=0$。在无穷远对 $1/Z$ 展开，$F/Z$ 的多项式部分次数至多 3。令 $u_0=\dots=u_3=0$，对 $4\le j\le7$ 取
$$
 u_j=-\sum_{i=j+2}^{15}(i-j-1) z^{11+j-i} T_i=z^{11}U_j .
$$
将 $u$ 看作这些系数形成的截断多项式。令 $s_j=\delta u_j$ 对 $j\ne3$ 成立，$s_3=-[y^7]K u$。于是 $s\equiv\delta z^{11}U\bmod y^8$。定义
$$
 F_*=\sum_{i=0}^{5}\left(\delta z^{11}T_i+[y^i]Zs\right)y^i.
$$
它在原候选处恰为 $\delta z^{11} F/\gamma$。整个构造没有除以 $\delta$。

由于特征为 13，
$$
 \theta(HW^6)=-y^{19}W^5 F/2.
$$
第 26 与 39 项必为零，故
$$
 \psi=[y^7]W^5 F_*=0,\qquad\chi=[y^{20}]W^5 F_*=0.
$$
再取 (1) 第二式的第 22 项。$W_6h_{16}$ 的乘数为 $6-32=0$，另有 $W_7=z^2(3e-zd), W_8=-z^3 e$。因此 $F_3=z^2\alpha$，其中 $\alpha=3(3e-zd)h_{15}-6ze h_{14}$。得到
$$
 A_{23}=g[y^3]F_*-\delta\alpha=0 .
$$

### 2.3 权 25 的补充式

令 $V=W^5,\ B_j^*=2\gamma(3-j)h_j,\ \ell_j=F_j-B_j^*$。由 $U_0=U_1=U_2=0$，前三个 $\ell_j$ 都为零。由导数第 26 项条件和上面的高端同余，设
$$
 \begin{aligned}
 b_*&=\sum_{j=0}^{5}V_{7-j}B_j^*,\qquad
 c_*=-2z^3e h_{16}+4\gamma h_5,\\
 k_i&=2g z^3\sum_{j=6}^{15}(3-j)h_j\binom{15-j}{i}z^{15-j},\qquad i=0,1.
 \end{aligned}
$$
则有
$$
 \begin{aligned}
 V_4\ell_3+V_3\ell_4+V_2\ell_5&=-b_*,\\
 z^2\ell_3+z\ell_4+\ell_5&=k_0,\\
 12z^2\ell_3+11z\ell_4+10\ell_5&=k_1,\\
 \ell_5&=c_*.
 \end{aligned}
$$
中间两式来自 $F_x\equiv2gx^3S'\bmod(x-z)^2$。把 $x=z(1+\tau)$ 代入并乘 $(1+\tau)^{10}$，比较常数项和一次项。因为 $(1+\tau)^{13}\equiv1\bmod\tau^2$，左侧 $B_j^*$ 的贡献恰消去右侧 $j\le5$ 的项。最后一式由 (1) 第二式的第 24 项读出。

把中间两式解为 $z^2\ell_3=k_1-11k_0+c_*$ 与 $z\ell_4=12k_0-k_1-2c_*$，代回第一式得
$$
 A_{25}=\frac{11}{z^3}\left(
 z^2(b_*+c_*V_2)+V_4(k_1-11k_0+c_*)+zV_3(12k_0-k_1-2c_*)
 \right)=0.
$$
括号内逐项含 $z^3$，所以这是多项式。因子 11 仅为配合原先的行列式记号。也可将上述四行按「右侧、三个左侧系数」组成四阶行列式，乘 11 并除以 $z^4$，结果相同。

## 3. 两张图覆盖全部参数

$z,a,b,c,d,e,g$ 的权为 $1,1,2,3,4,5,6$。按权缩放相当于 $P(x)$ 变为 $\lambda^{32}P(x/\lambda)$，故所有上述等式同时保持。定义
$$
 \Lambda=2h_5+zh_4+2z^2a^3+5z^2ab+3z^2c+9z^3a^2+3z^3b+10z^4a+3z^5.
$$
它是权 5 的多项式，关于 $e$ 是一次式且系数为 1，不含 $g$。若 $\Lambda\ne0$，在代数闭域中可取 $\lambda^5=\Lambda^{-1}$，使新 $\Lambda=1$。若 $\Lambda=0$ 保留原图。以下用 $l=0,1$ 区分两图，均以
$$
 e=l-\Lambda|_{e=0}
$$
消去 $e$。两图均不再要求 $z=1$。这里使用的 $\Lambda$ 来自 [CUT176](CUT176.md)，本证明借助第二份证书也覆盖 $\Lambda=0$，不依赖该文的边界分类或另外的非零性消元。

令
$$
 t=c+(5za^2+11zb+10a^3+3ab)/2 .
$$
将 $c$ 按此一次式恢复。由开根直接得 $X_9/2=tg+r(t)$，其中 $r(t)=X_9|_{g=0}/2$ 在 $\mathbf F_{13}[z,a,b,d][t]$ 中为三次，首项 $10t^3$。令
$$
 \rho=r(0),\qquad u=g+(r(t)-\rho)/t .
$$
这里整除，$t=0$ 时 $u=g+r'(0)$。用以下九个单项式的次序
$$
 \mathcal B=(1,t,t^2,t^3,t^4,t^5,t^6,u,u^2)
$$
及十个待消等式的次序
$$
 \mathcal F=(X_{17},X_{19},X_{21},X_{25},X_{20},\psi,\chi,A_{23},A_{25},\Phi).
$$
除 $\mathcal F=0$ 外，仍保留 $X_9=X_{18}=0$。以下两个证书只用这些多项式。

## 4. 证书的恒等式与直接检查

两份证书各定义 90 个乘数 $m_{ij}\in\mathbf F_{13}[z,a,b,d]$，$0\le i<10,\ 0\le j<9$。记
$$
 R_*=\sum_{i,j}m_{ij}\mathcal B_j\mathcal F_i .
$$
结论是在 $X_9=X_{18}=0$ 上恰有

| 图 | 证书 | 乘数项数 | $R_*$ 的值 |
|---|---|---:|---|
| $l=0$ | [edge176.cert](edge176.cert) | 12928 | $z^{42}g$ |
| $l=1$ | [unit176.cert](unit176.cert) | 129492 | $z^6$ |

这立即给出矛盾，因为若 $\mathcal F=0$ 则左侧为零，但两张图上 $zg\ne0$。

### 4.1 格式

文件每行八个整数 $(0,D,k,A,B,D_0,h,v)$，$D=48$ 或 $61$ 按上表的图次序取值。令 $i=\lfloor k/9\rfloor,\ j=k\bmod9$，取块权 $w=(17,19,21,25,20,21,34,23,25,37)$ 和基权 $b_*=(0,3,6,9,12,15,18,6,12)$。将
$$
 v z^{D-w_i-(b_*)_j-A-2B-4D_0-5h}\,a^A b^B d^{D_0} l^h
$$
加入 $m_{ij}$。所有指数均非负，$l=0$ 时文件内全部 $h=0$。同项相加取模 13。文件 SHA-256 依次为

~~~
F70826D7CEEA9D1D75515D939B2FDE69583ED005E69F351662F24A60E461BAB0
589DDF1392BEE95D3B4B0B60F7395707D4C8D6648D340831DFF1F8125F7AD57C
~~~

### 4.2 不使用搜索程序的一元检查

[univariate176.py](univariate176.py)只读取两份证书，使用 Python、标准库和 python-flint。它从原始 $P$ 重新构造各式，没有导入项目内的其他程序。开根使用 $P^\vee=y^{32}P(1/y)$ 下的恒等式
$$
 H=(P^\vee)^7(1-W_1^{13}y^{13}/2)\bmod y^{17},
 \qquad C=(P^\vee)^{10}\bmod y^9 .
$$
这是因为 $2\cdot7=1+13,\ 4\cdot10=1+3\cdot13$。同理长除所需的 $1/C$ 到三次可取 $C^{12}$。权 25 补充式通过第 2.3 节的四阶行列式重建。

**$t\ne0$。** 由 $X_9=0$ 代 $g=-r(t)/t,\ u=-\rho/t$，令
$$
 P_9(t)=t^3X_{18}|_{g=-r(t)/t}.
$$
它关于 $t$ 为九次，首项系数为常数 4。各 $\mathcal F_i$ 关于 $g$ 的次数至多 6。计算
$$
 \sum_i\left(\sum_jm_{ij}t^2\mathcal B_j|_{u=-\rho/t}\right)
 \left(t^6\mathcal F_i|_{g=-r(t)/t}\right) .
$$
这是普通多项式。按 $l=0,1$ 分别减去 $-z^{42}r(t)t^7$ 和 $z^6t^8$，对 $P_9$ 取余，结果均为零。因 $t$ 非零，可约去 $t^8$ 即得表中的等式。

**$t=0$。** 单独取 $u=g+r'(0)$，$X_9=0$ 给出 $\rho=0$。此时 $X_{18}$ 关于 $g$ 为三次，首项系数为常数 8。先把 $R_*$ 减去表中目标值，按 $g$ 对 $X_{18}|_{t=0}$ 取余，再对 $\rho$ 取余。两图结果均为零，所以本支同样成立。这一步没有把上支的含 $t^8$ 的恒等式用于零分母位置。

以上四次余式都是在多项式环上逐项算出的零，多项式变量未用素域点代值。见[检查记录](univariate176.log)。

### 4.3 另一种商代数检查

[global_check176.py](global_check176.py)从两次递推开根、长除、[补充式](primitive176.py)及[九项基的矩阵构造](matrix176.py)重算。按 [CUT176 第 4 节](CUT176.md)，$X_9/2=tu+\rho$，$X_{18}/8$ 在模去 $tu+\rho$ 后为
$$
 u^3+\alpha_0 u^2+\beta_0 u+V_0(t),\qquad \deg V_0=6,\quad [t^6]V_0=7 .
$$
同样可将 $tV_0-\rho(u^2+\alpha_0u+\beta_0)$ 置零。因此以 $tu,u^3,t^7$ 为首项的三条整除规则可将所有乘积化为 $\mathcal B$ 的线性组合。每一步都仅是使用原两个等式，检验无需预设纤维约化。把 90 个乘数逐项乘入后，九个坐标恰是表中两个目标的坐标，见[商代数检查记录](verify_unit176.log)。

这个检查与一元检查采用不同的代入和规约路径，底层同用模 13 精确多项式运算。两者均不使用搜索时的矩阵秩估算，也不依赖任何维数稳定假设。

## 5. 复算

从 MF-01 目录运行以下任意一个检查器即可核对两个证书，两者均已运行通过。不要以 Python 的 -O 模式关闭断言。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_cross/univariate176.py
python -B agent_cross/global_check176.py
~~~

若只复制三份文件作最小外部复核，取 univariate176.py、edge176.cert 和 unit176.cert，放在同一目录即可。无需其他项目文件或 C++ 编译器。

## 6. 证书如何找到

这里只说明发现过程，不作为证明前提。先前的[二维纤维](RANKTWO176.md)确立了在四个参数上把多项式视作九坐标列向量的可行性。此处直接给 $X_{17}$ 等十个块各取九个基单项式倍数。令 $\Lambda$ 为单独的权 5 形式变量，在四参数多项式中按权补回每个 $\Lambda$ 幂。寻找总权 $D$ 的多项式列组合。

[分层程序](global176.cpp)在每一权只增加不含额外 $z$ 因子的单项式。含 $z$ 的部分由前一层余列表示。前期各层按原输入乘单项式，后期改由前层主元行再乘 $a,b,d,\Lambda$。每次读出等式后，按[回溯程序](recover176.cpp)把主元重新展开为原始十块的多项式倍数。在权 61 读到 $z^6\Lambda^{11}$。在 $\Lambda=0$ 的附加检查中，改由[较小的分层程序](layer176.cpp)直接寻找 $g$ 的幂乘 $z$ 的关系，权 48 取得 $z^{42}g$。本机分段单核搜索中内存峰值低于 430 MiB。大的中间矩阵仅用于寻找证书，复核无需保留。

这两份证书一起给出普通二次商的不可能性。四次商上 $q_1,q_2$ 一般非零，因此不能把 $\Phi=0$ 当作四次商的必要关系。

### 可选的搜索重放

下面是重建同类证书的命令。只想检验证明时，请使用第 5 节。搜索会用到约 2 GiB 临时文件，建议保留原证书并给重放输出使用新文件名。在已配置 MSVC 的命令行中，从 MF-01 目录依次执行

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_cross/global176.py
python -B agent_cross/target176.py
cl /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /D_CRT_SECURE_NO_WARNINGS /Feagent_cross\global176.exe /Foagent_cross\global176.obj agent_cross\global176.cpp
cl /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /D_CRT_SECURE_NO_WARNINGS /DFAST176 /Feagent_cross\fast176.exe /Foagent_cross\fast176.obj agent_cross\global176.cpp
cl /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /D_CRT_SECURE_NO_WARNINGS /DFAST176 /DSHIFT176=47 /Feagent_cross\shift176.exe /Foagent_cross\shift176.obj agent_cross\global176.cpp
cl /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /D_CRT_SECURE_NO_WARNINGS /Feagent_cross\recover176.exe /Foagent_cross\recover176.obj agent_cross\recover176.cpp
cl /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /DEDGEZERO /Feagent_cross\edge176.exe /Foagent_cross\edge176.obj agent_cross\layer176.cpp
python -B agent_cross/monitor176.py global176 -1 42
python -B agent_cross/monitor176.py fast176 42 46
python -B agent_cross/monitor176.py shift176 46 51
python -B agent_cross/monitor176.py shift176 51 55
python -B agent_cross/monitor176.py shift176 55 60
python -B agent_cross/monitor176.py shift176 60 66
python -B agent_cross/monitor176.py recover176 61 0 11 agent_cross/replay_unit176.cert
agent_cross/edge176.exe agent_cross/global176.txt agent_cross/replay_edge176.cert agent_cross/target176.txt
~~~

第 5 节的独立检验只依赖最终多项式乘法与取余。不同消元顺序可能改变乘数的写法，届时应检验新证书给出的恒等式。
