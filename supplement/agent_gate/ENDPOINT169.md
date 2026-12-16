# 169 分有限图的端点三重根

2026 年 12 月 15 日。本地证明及精确计算，未外审或形式化。内容只涉及剩余形状 $\bar M=(x^2-1)^3,\ Z=1$ 的不同值提升。各端阶数至少 13，未用任一端点第 14 阶，特别是不要求 $g=-2M(1)$。允许任意有限扩张及分歧。

## 1. 首层三种方向

用 [TRIPLE13 第 1、3、4 节](../TRIPLE13.md) 的有限图分解
$$
 P=Y^{13}M+g\Psi,\quad Y=x^2-1,\quad
 M=\prod_{s=\pm1}((x-s+a_s)^3+b_s(x-s+a_s)+c_s).
$$
$g$ 为非零小量，$\bar\Psi=x^{13}$，忽略常数。各 $a_s,b_s,c_s$ 都为小量。若六者全零，实际 $P$ 除 $g\Psi$ 外恰为 $Y^{16}$，其平方差的第 13 次系数关于 $g$ 有单位偏导，强制 $g=0$。否则按三种参数的权 $1,2,3$ 取共同尺度 $t$，$\nu t=\ell>0$，以 $A_s,B_s,C_s$ 表示除相应幂后剩余值，令 $D_s=B_s^3+10 C_s^2$。

只用 $g$ 独立这一条件，前篇五行矩阵及第 9 式给
$$
 C_sD_s=0,\quad B_+C_++B_-C_-=0,\quad
 (A_+ C_++7 B_+^2)D_+=(A_- C_-+7B_-^2)D_- .
$$
具体地，9 权的两列与 $\Gamma$ 独立，先得 $C_sD_s=0$。再用 10 权对称核比较两侧的 $H_{10}$。第 9 式用四次根的 5 权。这里 $g$ 早已提高到 $o(t^9)$。上述三式留下如下穷尽分类。

|方向|说明|推导与校验|
|---|---|---|
|1|两侧 $B_s=C_s=0$，至少一个 $A_s$ 非零|[纯中心移动](SHIFT169.md)与[同中心续篇](SHIFT_CLOSE169.md)，[计算](shift169.py)，[日志](shift169.log)|
|2|两侧 $C_s=0,\ B_s\ne0,\ B_+^5=B_-^5$|[二次首部不同](APUNEQ169.md)、[二次首部相同](APEQ169.md)、[中心位置](APCENTER169.md)|
|3|两侧 $D_s=0,\ B_sC_s\ne0$|[判别式为零](DSPLIT169.md)，[计算](dsplit169.py)，[日志](dsplit169.log)|

若某一侧 $B_s C_s\ne0$，第 9 式迫使另一侧也如此，两侧均在第三行。否则 $C_s=0$，10 权的等式成为两侧 $B_s^5$ 相等，便是前两行之一。第二行 $\ell<1$ 时，还可用 [TRIPLE13 第 5 节](../TRIPLE13.md) 取四次根第 6 权得到 $B_+=B_-$，该步不需要端点额外条件。第三行由 $B_s=-3v_s^2,C_s=2v_s^3$ 给 $v_+^5+v_-^5=0$，改用沿外侧坐标即为两侧尺度之比的五次幂首部为 1。

## 2. 三处精度提醒

* 方向 1 的 $h_{13}$ 若先只去掉中心的 13 次幂，仍有一项模 $R=a^3-3b^2$ 的余数 $11a^2 b^3$。需按 [SHIFT169 第 1.1 节](SHIFT169.md) 的 $\beta=6a^5b+4a^2b^3$ 作平方修正。两侧差的估计为 $\Delta\beta=O(I^{13},13I)$，与 $\delta^{13}$ 首项相消也允许。因此只使用 $2\ell+12\nu I\le1$。
* 方向 2 原点位置无法从一次差商直接排除。以 [APCENTER169](APCENTER169.md) 两端同时插值的论证接续，覆盖任意两个小偏移。
* 方向 3 若单根同时接近端点，提取的是两个位移的共同尺度的八次幂。若两个重根同时接近端点，需保留三个矩，[DSPLIT169 第 6、7 节](DSPLIT169.md) 分别处理。

## 3. 复查入口

在 MF-01 目录运行，默认开启 Python 断言。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B verify_triple13.py
python -B verify_triple_ap13.py
python -B verify_triple_d13.py
python -B agent_gate/shift169.py
python -B agent_gate/apuneq169.py
python -B agent_gate/apeq169.py
python -B agent_gate/apcenter169.py
python -B agent_gate/dsplit169.py
~~~

这些程序核对局部多项式、列作用、结式及有限层系数。赋值比较仍依赖文中推理。本地结论仅为此剩余位置排除不同值提升，不能据此排除其他位置或直接判定 $\mathcal C_5$。
