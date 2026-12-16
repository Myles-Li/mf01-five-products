# 168 分合并值的偶式端点二重根

接 [FINITE168_A 第 1 节](FINITE168_A.md)。本篇同时排除 A 族最后一点及 B 族的整条偶式子族
$$
                 \bar N=(x^2+t)(x^2-1)^2,\qquad t\ne -1 .
$$
$t=0$ 对应 A。只用两端至少 12、14 阶。下述细节修改了 [DROP_D169](DROP_D169.md) 的平移系数与小根尺度，未外审或形式化。

## 1. 平移后多出的项

令 $h=P_{31}/32,\ y=x+h,\ X=y^2,\ Y=X-1$。沿用 [DROP_D169 第 1 节](DROP_D169.md) 的坐标，本文把平移前六次式记为 $N$，平移后的偶部记为 $N_e$，不是该文的 $M,N$。本篇 $u$ 专指新增项的系数。定义
$$
 \begin{aligned}
 N(y-h)&=N_e+yB_o,\quad
 N_e=(X+T)(Y+\delta)^2+K=Y^3+U Y^2+VY+C,\\
 U&=T+1+2\delta,\quad V=2(T+1)\delta+\delta^2,\quad C=(T+1)\delta^2+K,\\
 B_o&=26hY^2+b_1Y+b_0,\qquad \bar T=t .
 \end{aligned}
$$
$U$ 为单位，$\delta,K,b_i,h$ 为小量。端点等式在这里为
$$
 C=-\frac{u+g}2-(1+h)B_o(Z)-VZ-UZ^2-Z^3,\qquad Z=2h+h^2.
 \tag{1}
$$
$B_o(Z)$ 表示代入 $Y=Z$。使用 $O_{\ge s},O_{>s}$ 表示系数赋值的下界，容许分歧。

高奇行、单位根的附加两行和小根的附加一至两行都仅依赖正规形，故 [DROP_D169 第 2 节](DROP_D169.md) 的 $O,S_0,S_1$ 三个矩阵和秩表原封可用。简记
$$
 I=(yY^{14},yY^{13},y^{13}),\quad A=yY^{12},\quad B'=yY^{11},\quad C'=yY^{10},\quad D=y^{13}\bar N_e .
$$
$O,S_0$ 在 $I,A$ 及 $I,A,B'$ 上都列满秩，加入 $D$ 到 $I,A$ 也列满秩，唯一例外为 $S_0,t=0$，这时 $D$ 在 $S_0$ 上为零。若 $h=0$，全部奇项由 $b_1,b_0,g,u$ 四项组成，在最低层即得 $I,A$ 的矛盾。故 $m=\nu h$ 有限，记
$$
 z=h^2,\quad r=h^{13},\quad \alpha=13m,\quad\beta=1+m .
$$

取旧文 (1) 的 $d_i$，逐项加上以下系数
$$
 u\,[yY^i]\left((y-h-1)(Y-2hy+h^2)^{12}\right)_{\rm odd}.
 \tag{2}
$$
这里先把奇部写成 $y$ 乘 $Y$ 的多项式。新增项中 $Y^{12}$ 的系数为 $u$，降到 $Y^{12-j}$ 时系数属于 $u h^j$，前三个首项为 $24hu,264h^2u,1760h^3u$。故 $d_{14}=\xi,\ d_{13}=\eta$ 未变。完整奇部包含 $y\sum d_iY^i$ 及 $-2r y^{13}N_e+gH(y-h)_{\rm odd}$，其余平移误差至少 $1+\alpha$ 阶，另有 $r^2 yB_o$ 只影响低于 7 次的位置。$H(y-h)_{\rm odd}=y^{13}+O_{\ge 1}$。

首层用 $I,A$ 得
$$
 \nu b_0,\nu b_1,\nu g,\nu u\ge\min(\alpha,\beta).
 \tag{3}
$$
否则这四项的最低部分单独成列，违反满秩。由 (1) 得 $\nu C>m$。在 $m\le1/10$ 时，
$$
 d_{12}=u+O_{>\beta+m},\qquad
 \nu d_{11},\ldots,\nu d_0>\min(\nu d_{12},\beta+2m).
$$
事实上 $-26h C$ 晚于 $\beta+m$，三次平移项从 $\beta+2m$ 开始，含 $B_o$ 的二次平移项因 $\nu B_o>2m$ 也够晚。三次平移在 $Y^{11},Y^{10}$ 还要乘小量。新增项见 (2)。此时 $\alpha\le\beta+2m$，在 $\xi,\eta,g,d_{12},r$ 的最低层用 $I,A,D$，所以只剩小根 $t=0$。第 4 节会处理小根 $t=0,m<1/2$ 的全部情形。

## 2. $m>1/10$ 的主要比较

此时 (3) 改为 $\nu b_i,\nu g,\nu u\ge\beta>1$，且 $\alpha>\beta+2m$。偶输入与 $Y^{13}N_e$ 在 1 阶内完全一致。因此 [DROP_D169 第 3 节](DROP_D169.md) 的偶式余式计算给出
$$
 \nu K=1,\quad \overline{K/13}=-2(t+1)^3,\qquad
 \nu L_4=1,\quad\bar\lambda=\bar B_6/2,\quad\lambda=L_2/L_4 .
$$
小根可使用 $S_1$。由 $\nu C>m$ 以及 $d_{12}=u-26hC+O_{\ge\beta+2m}$，与第 1 节同理，$d_{11}$ 及以下严格晚于 $\min(\nu d_{12},\beta+2m)$。故用 $I,A$ 得 $\nu(\xi,\eta,g,d_{12})>\beta+2m$，这里括号表示取各项最小赋值。进而
$$
 \frac{u}{13h}=2C-6Uz+O_{>2m}.
 \tag{4}
$$
确实 $d_{12}$ 的三次平移系数为 $6U+8V$ 模 13，$V$ 为小量。含 $B_o$ 的二次平移满足 $\nu B_o\ge\beta>m$。

若 $m>1/2$，先有 $\nu C>1$。当 $m<1$ 时用 (1) 的 $C=-2hV+O_{\ge 2m}$，若 $\nu\delta<1/2$，则 $C=(T+1)\delta^2+K$ 的首层不可能匹配，故 $\nu\delta\ge1/2$，再得 $\nu C>1$。当 $m\ge1$，$\nu C>m$ 已够。由 $\nu K=1$，得到 $\nu\delta=\nu V=1/2$。再由 (1)，$\nu C\ge m+1/2$。于是 $d_{11}$ 的旧项 $13h\cdot6Vz$ 与新增 $24hu$ 都在 $\beta+2m+1/2$ 阶出现，必须合并。精确地，
$$
 C=-2hV+O_{>m+1/2},\qquad
 d_{11}/(13h)=(6-96)Vz+O_{>2m+1/2}.
$$
$6-96\equiv1$，非零。含 $B_o$ 的项在除去 $13h$ 后至少为 $1+2m$，$d_{10}$ 及以下都严格更晚。此时 $\alpha>\beta+2m+1/2$，在这一层及更低用 $I,A,B'$ 满秩，矛盾。

故 $m\le1/2$。由 (1)，$\nu C\ge\min(m+\nu\delta,2m)$，与 $\nu K=1$ 合用给 $\nu\delta\ge m$。置
$$
 p=\overline{\delta/h},\qquad c=\overline{C/(Uh^2)}.
$$
故 $c=-4p-4$。当 $m<1/2$ 时还有 $c=p^2$，即 $p=-2,c=4$。按 (2)、(4)，$u/(13h^3 U)$ 的剩余值为 $2c-6$。下面三项首部在任意 $m\le1/2$ 且当前假设下成立
$$
 \begin{array}{c|l}
 &\text{除去所列尺度后的剩余值}\\\hline
 d_{11}/(13 h^4 U)&12p+24(2c-6)=2(p+1)\\
 d_{10}/(13 h^5 U)&6c+4+264(2c-6)=c+6\\
 d_9/(13 h^6 U)&8p+1760(2c-6).
 \end{array}
 \tag{5}
$$
这里对 $d_{11}$ 的等号用到了 $c=-4p-4$。来自 $N_e$ 的首项分别取三次、三及五次、五次平移。更低的 $d_i$ 均晚于 $\beta+5m$。对 $B_o$ 的二、四、六次平移，除去 $13h$ 后至少分别为 $1+2m,1+4m,1+6m$。二次平移不进入 $i\le10$，四次平移在 $i=9$ 仍严格晚于 $5m$。新增项按 (2) 计。[脚本](verify_finite168e.py)直接展开原输入验证 (5)。

当 $m<1/2$，$(d_{11},d_{10})$ 的归一值为 $(11,10)$。在 $\xi,\eta,g,d_{12},d_{11},r$ 最低层，$O$ 在 $I,A,B',D$ 上满秩。$S_1$ 除 $t=0,-5$ 外也满秩。$t=0$ 小根转第 4 节。$t=-5$ 时删去 $B'$ 或 $D$ 都满秩，故 $\alpha=\beta+3m$，即 $m=1/9$。

当 $m=1/2$，$\alpha>\beta+5m$。先用 $I,A,B'$ 得 $d_{11}$ 不得早于 $\beta+4m$，故 $p=-1,c=0$，$(d_{10},d_9)$ 的归一值为 $(6,1)$。再用 $I,A,B',C'$，只剩小根 $t=-2$。

## 3. 两个剩余值的下一层

在 $t=-5$ 时，最低层 $\rho=\beta+3m$，在 $t=-2$ 时取 $\rho=\beta+4m$。上一节的秩比较同时给 $\nu(\xi,\eta,g,d_{12})\ge\rho$，后者还有 $\nu d_{11}\ge\rho$。设 $b=-1+\delta$，由 (5) 得
$$
 \begin{array}{c|l}
 -5&d_{10}/d_{11}=9\delta+O_{>m}\\
 -2&d_{9}/d_{10}=2\delta+O_{>m}.
 \end{array}
$$
计算到相对于最低层再多 $m$ 阶即可。沿用 [DROP_D169 第 4 节](DROP_D169.md) 的 $A_*,B_*$，它们是由两个模 $S_*=(X+T)^7(X+b)$ 余式给出的四次及二次商系数，$\lambda=B_*/A_*+O_{>m}$。此处两位置 $A_*$ 都是单位。其理由与原第 4 节相同，且这里新增偶项 $u$ 因 (4) 至少为 $\beta+2m>1+m$，故不影响余式计算。其余偶平移误差至少 $1+2m$，奇部的二次误差至少 $2\rho$，$K$ 由 $G_{14}=0$ 的单位主元确定。保留至相对 $m$ 阶的奇行只用对 $(y^{26}-1)(X+T)(X+b)^2$ 的导数，因为 $K$ 有 1 阶且 $m<1$。$gH$ 仍用 $gy^{13}$，平移余项 $1+\alpha$ 高于 $\rho+m$，低次 $r^2yB_o$ 也更晚。

仍用前五个奇高行加 $\dot L_1$，以及
$$
 e_1 A_*(A_*\dot B_3-B_*\dot B_5)
 -(2B_*-B_6 A_*)(B_*\dot e_2-A_*\dot e_3).
$$
由旧文的两条精确末步等式，舍去的影响在相对 1 阶或更高。各用六列取前五行及一条附加行的行列式。下表为前五行前五列主元行列式和两个六阶式在 $(T,b)=(t,-1)$ 的常数、$T$ 偏导、$b$ 偏导。

|$t$|列|主元|第一式|第二式|导数行列式|
|---|---|---:|---|---|---:|
|$-5$|$I,A,y^{13}(X+T)(X+b)^2,B'+9(b+1)C'$|2|$(0,7,5)$|$(0,2,6)$|6|
|$-2$|$I,A,B',C'+2(b+1)yY^9$|11|$(0,12,3)$|$(0,2,12)$|8|

在各图最后列的系数都是最低层的单位倍数。故两个式子都必须高于 $m$ 阶。取 $\min(m,\nu(T-t))$ 比较，由可逆导数得 $\nu\delta>m$，违背 $p\ne0$。

## 4. 小根 $t=0,\ m<1/2$

此处 $D$ 被奇行及 $\dot L_1$ 全部消去。须核查新增 $u$ 对 [DROP_D169 第 6 节](DROP_D169.md) 的影响。记
$$
 v=\min(\nu d_{12},\nu d_{11},\beta+3m),\quad
 n=\min(\nu\xi,\nu\eta,\nu g),\quad \theta=\nu T.
$$
(3) 保证 $v>2m,\ \nu B_o>2m$。由 (1) 有 $\nu C>m$，用 $d_{12}$ 得
$$
 \nu u\ge\min(v,\beta+\nu C,\beta+2m),\qquad
 \nu u+2m>v.
$$
因此 $d_{10}$ 及以下严格晚于 $v$，新增的偶项最早在 $\min(v,1)$。在 $n,\alpha,v$ 的最低层，$I$ 的前三个高行独立而 $D$ 的这些行全零，故 $n\ge\min(\alpha,v)$，若 $\alpha<v$ 则 $n>\alpha$。特别是 $1+n>v$。

若 $\alpha\ge v$，在 $v$ 层用 $I,A,B'$ 和不贡献的 $D$ 得 $\nu d_{12},\nu d_{11}>v$。此时 $\nu K>2m$，因为平移、奇部和 $u$ 都晚于 $2m$，而 $G_{14}$ 在 $K$ 方向主元为单位。

若 $\alpha<v$，沿用原第 6.1 节的参考输入
$$
 P_*=(y^{26}-2r y^{13})((X+T)(X+b)^2+K+\xi yY+\eta y).
$$
原文对 $P_*+g y^{13}+d_{12} yY^{12}+d_{11}yY^{11}$ 的差估计仍给 7 次以上奇差晚于 $v$，偶差改为至少 $\min(v,1)$。事实上新的奇项在上述 $d_i$ 中已精确计入，较低各项都晚于 $v$。奇式误差满足 $\alpha+\min(v,1)>v$，所以此偶差在奇式线性化时仍可忽略。记 $n_0=\min(\nu\xi,\nu\eta)$，同一首部矩阵给
$$
 \begin{aligned}
 \nu K&\ge\min(1,v,\alpha+n_0),&
 n_0&\ge\min(v,\alpha+\theta,\alpha+\nu K),\\
 n_0&\ge\min(v,\alpha+\theta),&
 \nu K&\ge\min(1,v,2\alpha+\theta),\\
 \sigma=\min(\nu L_4,\nu L_2)&\ge\min(1,v,2\theta).
 \end{aligned}
$$
第一行只把偶行的精度改为 $\min(v,1)$，第二行代回第一行。第三行用 $L_4,L_2$ 在参考输入的零一次项。特别是 $\nu K>2m$。在 $\alpha$ 阶 $B_3,B_5,e_2,e_3$ 仍无贡献，因为 $D$ 对它们的导数为零，$n>\alpha$，低次的 $r^2 yB_o$ 也更晚。精确末步给 $\nu L_1>\sigma+\alpha$，若 $\sigma=\infty$ 则 $L=0$。

因此在 $\min(v,\alpha+2\theta)$ 取 $f_{21},f_{25},L_1$，仍按旧文第 6.2 节读出 $d_{12},d_{11},rT^2$ 三列
$$
 \begin{pmatrix}12&6&10\\3&12&7\\5&8&5\end{pmatrix}
$$
行列式为 3。确实若 $\alpha+2\theta\le v$ 则 $\theta<1$ 且 $\nu K>\theta$，前三行解出的 $\xi/(rT),\eta/(rT)$ 剩余值仍为 $6,12$。若 $\alpha+2\theta>v$，由下界知 $T$ 与 $K$ 的二次影响也都晚于 $v$。可见 $\nu d_{12},\nu d_{11}>v$。

两种情况都给 $v=\beta+3m$ 且 $\nu K>2m$。由 (1)、(3) 得 $\nu\delta\ge m$，且 $p^2=c=-4p-4$，所以 $p=-2,c=4$。第 2 节的 (4) 和 (5) 第一行仍成立，因 $\nu B_o>2m$ 保证含 $B_o$ 的二次平移晚于 $\beta+3m$。因此 $\nu d_{11}=v$，矛盾。

## 5. 核验

在 MF-01 目录执行

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_cross/verify_d169.py
python -B agent_cross/verify_finite168e.py
~~~

[第一项](verify_d169.py)复核所引的秩表、参考首项及偶式余式。[第二项](verify_finite168e.py)直接展开新增项、检验 (5) 并重算第 3 节行列式。

