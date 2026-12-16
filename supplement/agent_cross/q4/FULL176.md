# 176 分四次商的全域消元证书

2026 年 12 月 15 日。本地计算机辅助证明，尚无外部审读或 Lean 形式化。

**主结论。** 对 176 分 $(11,16)$ 的特征 13 普通图，在任意扩域上，六个高式与末步行列式不可能同时满足，除非下面的 $T$ 取七个明列的素域值。结合[七个固定值的排除](../../FIXED_T176.md)，这一档及其反射全部排除。本支不再要求对四次商额外分图。它与此前的[二次商独立排除](../UNIT176.md)相容。这里没有单独处理其他分数。

## 原题所需的必要条件

采用 [端点保持](../../FINITE27_OVERLAP.md) 和 [正规形](../../NORMAL_FORM.md)，在 13 上方的普通图中，原题候选在剩余域上必给出
$$
 Q=x^5+a x^4+b x^3+c x^2+d x+e,\qquad
 P=x^{11}(x-z)^{16}Q+g(x^{26}-2z^{13}x^{13}),\qquad zegQ(z)\ne0.
$$
允许按权 $1,1,2,3,4,5,6$ 缩放 $z,a,b,c,d,e,g$。令
$$
 S=\lfloor\sqrt{P}\rfloor,\quad B=\lfloor\sqrt S\rfloor,\quad
 G=S^2-P,\quad J=B^2-S,\quad c_B=B_7/2 .
$$
首一开根在无穷远进行，取包含常数项的多项式部分。$L$ 是将 $G$ 的第 13 至 15 次项舍去后除以 $B$ 的商的严格正次部分，$E=G-BL$。下标指 $x$ 幂次。六个高式要求
$$
 (J_7,G_{15},G_{14},G_{13},L_3-c_B L_4,E_7-B_7 E_8)=0 .
$$
对次数不超过 8 的多项式 $U$，记 $D_U=U-U_8B$，
$$
 \pi(U)=((D_U)_6,(D_U)_5,(D_U)_3-c_B (D_U)_4).
$$
末步要求
$$
 \Delta=\det(\pi(J),\pi(E),\pi(L^2))=0.
$$
这是因为在原域若 $L\ne0$，三列有系数为 $(4w^2,-4w,1)$ 的线性关系，若 $L=0$ 则第三列为零。行列式只含输出多项式通过开根和长除得到的量，其降模无需给任何电路中间常数取剩余值。证明中只使用必要性。

## 全域证书的使用方式

这里给出直接的多项式恒等式路线，不把秩估计或数值搜索当作排除的依据。

由 [单系数切片](SLICE.md) 可令 $p=a-2z=1$，记 $T=b-3z^2,\ s=T-1$。则 $a=1+2z,\ b=1+s+3z^2$。只使用 $zgQ(z)\ne0$ 的图。以下 $s$ 是不定元，所有多项式系数都在 $\mathbf F_{13}$ 中。

按 [一元矩阵第 1 节](MATRIX.md) 得到 2342 个单项式的取值列 $Y$ 与 2098 条多项式关系 $M(s)Y=0$。每个乘法表是按原始等式消元得到的必要关系。任何一步都允许保留冗余生成元或少用部分等式。$M$ 每项关于 $s$ 的次数至多 37。

取 $F_0=1,F_1=z,F_2=c,F_3=d,F_4=e,F_5=g$。先按九项基展开 $g F_i$，再乘 16 次 $z$。记所得的六个 2342 坐标多项式行为 $b_i(s)$，所以
$$
 b_i(s)Y=gz^{16}F_i,\quad \deg b_i\le14.
$$

[数据核验](check_inputs.py) 使用 [独立开方](verify.py)，对 36 条初始关系和六个未乘 $z^{16}$ 的右端分别检查。它在 $t\ne0$ 时取 $g=-r/t,u=-\rho/t$，乘 $t^6$ 后对 $t^3 F_{18}|_{g=-r/t}$ 取余。在 $t=0$ 时改用 $u=g+r'(0)$，先对 $F_{18}|_{t=0}$ 按 $g$ 取余，再对 $\rho$ 取余。所有余式都必须为零。这样归一化和两个可能的分母分支都在多项式环中接受检验。

### 证书的格式与判定

[final.coeff](final.coeff) 依次存放 12 个关于 $s$ 的多项式
$$
 d_0,\ d_{\rm work},\ H_1,\ldots,H_5,\ C_1,\ldots,C_5 .
$$
每个多项式用 31160 个字节按升幂排列，每个字节在 0 至 12 之间。第二个多项式只用于发现证书，不用于排除。构造六行矩阵
$$
 W_0=d_0 b_0,\qquad W_i=H_i b_i-C_i b_0\quad(1\le i\le5).
$$

[全列核验程序](checkall.cpp) 证明存在 $6\times2098$ 的多项式矩阵 $V$，使
$$
 \boxed{V(s)M(s)=W(s),\qquad \deg V\le31151.}
$$
因为 $\deg W\le31173$ 且 $31151+37=31188$，只需核对两边从 0 到 31188 的每一项。具体做法把 $M$ 以 $T=1+s$ 移位，记常数矩阵为 $M_0$。对 $k=0,\ldots,31188$，按升幂递推
$$
 R_k=W_k-\sum_{j=1}^{\min(k,37)}V_{k-j}M_j.
$$
这里 $W_k$ 表示六行矩阵的 $k$ 次系数。用预先选中的 2098 列反解一个 $V_k$，然后直接检查 $V_k M_0=R_k$ 的全部 2342 列。对 $k=31152,\dots,31188$ 还须逐项检查 $V_k=0$。后续项自然为零。取逆只为寻找待检验的数，最终核对逐列乘回。因此不使用关于一般秩、投影重数、消元式是否单根的任何结论。

运算中每个剩余数用 0 至 12 表示，两个乘积相加最大为 288。16 位累加每至多 400 个原始乘积取模，最大值 $400\cdot144+12=57612<65536$。对 $0\le x<65536$ 有 $\lfloor20165x/2^{18}\rfloor=\lfloor x/13\rfloor$，因为 $13\cdot20165=2^{18}+1$。求逆过程另外使用每 320 行一次的整数取余。

对任何合法候选，$gz^{16}\ne0$，把上述六条恒等式乘 $Y$ 后立即得到
$$
 d_0(s)=0,\qquad H_i(s)F_i=C_i(s)\quad(1\le i\le5).
$$
这些条件对任意扩域成立，包括 $d_0$ 的全部重根。

## 七个参数之外的完全排除

在 $\mathbf F_{13}[s]$ 直接计算，$d_0$ 首一且次数 19159。置
$$
 A=(s-1)^{17}(s-6)^2(s-7)^3(s-8)^{13}(s-9)^{33}(s-11)^{22}(s-12)^{17}.
$$
[末步检查器](terminal.py)逐项验证
$$
 d_0=m A,\qquad \deg m=19052,\quad \gcd(m,A)=1,\quad \gcd(m,H_i)=1\quad(1\le i\le5).
$$
因此在 $m=0$ 这一整支上，每个 $H_i$ 都可逆。在商环 $\mathbf F_{13}[s]/(m)$ 中由扩展欧几里得算法取
$$
 z=C_1/H_1,\quad c=C_2/H_2,\quad d=C_3/H_3,\quad e=C_4/H_4,\quad g=C_5/H_5.
$$
逐一验算 $H_i F_i=C_i$。再以 $a=1+2z,\ b=1+s+3z^2$ 恢复其余坐标。这里 $m$ 不必无重根。

按原输入重建 $P$。一条复核路线先反转 $P$ 得 $U(y)=y^{32}P(1/y)$，再用
$$
 y^{16}S(1/y)=U^7\big(1-U_1^{13} y^{13}/2\big)\bmod y^{17},\qquad
 y^8 B(1/y)=U^{10}\bmod y^9 .
$$
这是因 $2\cdot7=1+13$ 和 $4\cdot10=1+3\cdot13$。对商的前四项使用 $(y^8 B(1/y))^{12}$ 作逆元。直接按定义计算高六式与 $\Delta$。

可直接用下面两项整除关系结束这一支
$$
 \boxed{\gcd(m,\Delta)=(s^2+7s+2)^3,\qquad (s^2+7s+2)^3\mid g(s).}
$$
这两个恒等式均在 [terminal.py](terminal.py) 中直接断言，见[末步日志](terminal.log)。可见若 $m(s)=\Delta(s)=0$，必有 $g(s)=0$，这已与原图矛盾。这里保留了三次幂，未要求 $m$ 无重根。甚至不需要再次筛选高六式。

作为交叉检查，[最初的递推回代](solve.py)和[主线的另一套复算](../../audit_elimination27.py)先去掉 $zegQ(z)=0$ 的根，次数 19052 降至 19043。与六个高式依次求最大公因式后为 18995 次，最后和 $\Delta$ 取公因式得到常数 1。删除一项非零条件所禁止的根时，反复除去公因式直到互素，包含该根的全部重数。[terminal.py](terminal.py) 又交换了检查次序，先取高六式及行列式的公因式，再去掉边界。所有次数都是一元多项式的次数，不能把它们直接解释为独立候选个数。

剩余 $A=0$ 的全部根映回 $T=1+s$，恰为
$$
 \boxed{T\in\{0,2,7,8,9,10,12\}} .
$$
这里没有对 $H_i$ 作任何非零假设。[固定值证明](../../FIXED_T176.md)直接用原高行在这些位置复核。在 $T=0,2,8,9,10,12$ 上分别推出 $g^2z^j=0$，其中 $j=19,19,16,16,23,16$，与 $zg\ne0$ 矛盾。在 $T=7$ 上，$g^2z^{16}(z+1)^2=0$ 迫使 $z=-1$，所以 $a/z=1$，与 [单系数切片](SLICE.md) 矛盾。至此七个例外也全部排除。

## 证书为何可单独核验

终检只需要本目录的以下文件。

* 切片使用 [verify.py](verify.py) 及 17 个 slice 文件。
* 关系来源使用 [relative.txt](relative.txt)、[six.txt](six.txt)、[check_inputs.py](check_inputs.py) 与 verify.py。
* 多项式组合使用 [present.cpp](present.cpp)、[polymat.cpp](polymat.cpp)、[path_1.txt](path_1.txt)、[checkall.cpp](checkall.cpp) 和 [final.coeff](final.coeff)。
* 末步和七个例外因子的识别使用 [terminal.py](terminal.py) 与 final.coeff。七个固定参数的后续排除另外列出。

不需要生成一般参数上的局部代数，不需要逐项算 2098 阶行列式，也不需要发现阶段的幂级数数据文件。下面是复算次序。要求保留断言，安装 python-flint，且在已配置 MSVC 的环境运行。程序只在本子目录生成中间矩阵。路径从 MF-01 目录起算。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_cross/q4/verify.py
python -B agent_cross/q4/check_inputs.py
foreach ($u in 'present','polymat','checkall') {
    cl.exe /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /D_CRT_SECURE_NO_WARNINGS "/Feagent_cross\q4\$u.exe" "/Foagent_cross\q4\$u.obj" "agent_cross\q4\$u.cpp"
}
agent_cross/q4/present.exe 51
agent_cross/q4/polymat.exe
agent_cross/q4/checkall.exe
python -B agent_cross/q4/terminal.py
~~~

[输入检查](check_inputs.log)、[分层记录](present_51.log)、[矩阵生成](polymat_.log)、[全列验证](checkall_.log)、[最终行列式](terminal.log) 已按此逻辑完成。全列核验逐项通过 31189 项、2342 列、6 行，实测单核约 354 秒，峰值 135.5 MiB。上述 17 份切片证书也已 [重检](check.log)。

关键文件的 SHA-256 如下。文本换行使用本次 Windows 输出的字节约定，修改换行后以程序逐项核对为准。

~~~
relative.txt   02DCF1217121FA5C79987FF1E1671023DFE0E8849819D510B279F39B9DE5BD90
six.txt        E431D077F3405A202A436B142FCDB604DD00072BEA96BACF48270925E3CCABEC
path_1.txt     2D6DFDD9377AAB1EC8EB2417115A13D719D5A70BCA3570ED439855B37E623AD0
final.coeff    F4C30ABBFC0BBCCE5FC62006997A3C1E1B950F8D3A6D3DA1EBE2FE23EC71BA81
relations.bin  385C7190DA0734092B1DD88271478F6DB6F1CB177E7C374EEFA06A0837A080EB
poly.bin       CB4D2B0F4657D73F32D072DDCFA1B1BCEA2CC4427CC56CD09D3A82B9B6C144D3
~~~

### 关系来源的具体检查

六个坐标中 $t,u,\Lambda$ 的定义见 [切片证书](SLICE.md)。relative.txt 第一行列出符号个数、关系个数及九个权。其余记录、six.txt 的全部记录均先给出总权及单项式数，每个单项式 $(i,j,k,l,r,v)$ 代表
$$
 v\,\mathcal B_i z^j d^k\Lambda^l T^r.
$$
两份文件按序应为 $(F_{17},F_{19},F_{21},F_{25})$ 各乘九项基，以及 $g(1,z,c,d,e,g)$。检查器把 $T=b-3z^2$ 代回上述表示。$p=1$ 因而无需记录 $p$ 的幂。

对于 [分层规约](present.cpp)，按相对权 $w=\deg(\mathcal B_i z^j d^k\Lambda^l)$ 归纳。已知的每条关系乘 $z,d,\Lambda$ 的单项式后，在最高相对权上只有常系数。对这些行做通常主元运算，保存每个新主元由当前源行及先前更左主元线性组合的系数。按相同系数处理低相对权各项，低权中出现的单项式先用归纳假设代换。再从右向左回代，因而每个主元项都有由低权及本层保留项给出的合法表示。非主元行减掉全部主元项，若仍有非零低权余式，则得到一条实际关系。未记录的冗余行不影响结论。进入 52 至 75 权后只需用 $z,d$ 的乘法，每个新记号是某个已有记号乘 $d$。使用 $z(d\,m)=d(z\,m)$ 计算相应的乘法。各层公式无需对参数作任何约分。

按 $T^r$ 分块储存时，权 $w$ 的第 $r$ 块只存相对权不超过 $w-2r$ 的保留项，按 16 个系数对齐补零。乘 $T^\ell$ 就把原第 $r$ 块复制至第 $r+\ell$ 块的开头。每个系数最多累加 439 次乘积就约到 0 至 12，$439\cdot144+12<65536$。相对权 51 以内的指数分别小于 $128,32,32$，连同编号不超过 8 的基符号，程序中的整数编码相加没有进位冲突。

## 发现过程与局限

[最初的一元矩阵证明](MATRIX.md)给出寻找这些行组合的动机。先在 $T=1$ 处选择常数可逆的 2098 列 $I$，在发现过程按列号排序。令 $B=M|_I$，从 $s=0$ 开始同时算六行 $X_i=(b_i|_I)B^{-1}$ 的幂级数。[递推程序](series.cpp) 用了 62320 项，保存时两个模 13 系数占一个字节。只投影到第一个坐标先得到次数 19157 的分母，但向量检验失败。第二个坐标给出漏掉的二次部分，取最小公倍式后得到次数 19159 的 $d_0$，全部坐标的尾部检验才通过。这也解释了不能只用一个线性探针断定完整分母。

[有理重构](solve.py)试图使每个 $X_i-C_i X_0$ 没有极点。只有在所有向量列都通过多项式检验时才接受。初次的五组关系均未通过。逐列读出非零余式，乘上相应的剩余分母来补救，得到 $H_i X_i-C_i X_0$ 的形式，再单独保留 $H_i=0$ 的可能。这个步骤不假设各极点只有一阶。最终核验使用另一种二项式移位、原始主元列次序和独立的模 13 归约，在所有 2342 列上对六个多项式组合同时检查。发现和核验两步共用 [多项式关系](polymat.cpp)及底层的部分线性运算。

若要从头搜索而不只是核验，先按 [矩阵重放](MATRIX.md) 重建两个二进制文件，并执行

~~~powershell
python -B agent_cross/q4/rhs.py
cl.exe /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /D_CRT_SECURE_NO_WARNINGS /Feagent_cross\q4\series.exe /Foagent_cross\q4\series.obj agent_cross\q4\series.cpp
agent_cross/q4/series.exe 62320
python -B agent_cross/q4/solve.py
~~~

搜索会续读本目录已有的 vseries.bin。用隔离副本重放时请勿混用其他输入生成的同名临时文件。发现程序只用于产生证书，证明中的判定由 checkall.cpp 和 terminal.py 完成。

