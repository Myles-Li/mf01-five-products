# 176 分排除单个系数取素域值

本地计算机辅助证明，未外审或形式化。对 176 分 $(11,16)$，在任意特征 13 的扩域上采用[已经核验的原始高六式](../UNIT176.md)。记

$$
 Q=x^5+a x^4+b x^3+c x^2+d x+e,\qquad P=x^{11}(x-z)^{16}Q+g(x^{26}-2z^{13}x^{13}).
$$

**结论。** 如果 $zgQ(z)\ne0$，且只知道 $a/z\in\mathbf F_{13}$，则六个高式唯一可能是缩放至 $z=1$ 后的
$$
 (a,b,c,d,e,g)=(1,10,12,9,7,8).
$$
这个点不能通过末步。所以任何仍可能来自实数程序的 176 分四次商必须有 $a/z\notin\mathbf F_{13}$。其余五个参数没有预设域次数。此前的[素域检查](../../ORDINARY27_PRIME_FIELD.md)要求六个参数全在素域。按[端点保持](../../FINITE27_OVERLAP.md)，原题需要的开条件确实包含 $zgQ(z)\ne0$。这项排除不能推出所有代数扩域上的无解。

## 证书

以 $S=\lfloor\sqrt P\rfloor,B=\lfloor\sqrt S\rfloor,G=S^2-P,J=B^2-S$ 开方。舍弃 $G$ 的 13 至 15 次项后，将它除以 $B$ 的商的严格正次部分记作 $L$，$E=G-BL$。下标均按 $x$ 的幂次。六式是
$$
 (F_9,F_{17},F_{18},F_{19},F_{21},F_{25})
 =(J_7,G_{15},G_{14},G_{13},L_3-B_7 L_4/2,E_7-B_7E_8).
$$

按 $z,a,b,c,d,e,g$ 的权 $1,1,2,3,4,5,6$ 计算。这里用一个不定元 $\Lambda$，不需要假设它非零。设 $h_i=S_{16-i}$，令
$$
\begin{aligned}
 \Lambda&=2h_5+zh_4+2z^2a^3+5z^2ab+3z^2c+9z^3a^2+3z^3b+10z^4a+3z^5,\\
 t&=c+(5za^2+11zb+10a^3+3ab)/2,\qquad F_9/2=tg+r(t),\\
 \rho&=r(0),\qquad u=g+(r(t)-\rho)/t,\quad
 \mathcal B=(1,t,t^2,t^3,t^4,t^5,t^6,u,u^2).
\end{aligned}
$$
先按 $a=\lambda z$ 和 $t$ 恢复 $c$，再由 $\Lambda$ 恢复 $e$。最后一步是首一一次式。$r(t)$ 不含 $g$，$u$ 总为多项式。

每份 slice 文件逐行记录 $(k,D,j,0,B',D',h,v)$，令
$$
 i=\lfloor j/9\rfloor,\quad s=j\bmod 9,\quad
 A=D-(17,19,21,25)_i-(0,3,6,9,12,15,18,6,12)_s-2B'-4D'-5h .
$$
下标从零数起。对全文件求和
$$
 \mathcal R=\sum v z^A b^{B'}d^{D'}\Lambda^h\ \mathcal B_s (F_{17},F_{19},F_{21},F_{25})_i.
$$
在 $F_9=F_{18}=0$ 上，[独立检查器](verify.py) 验证 $\mathcal R$ 等于权 $D$ 的以下目标，各乘上适当的 $z$ 幂补权。

| $\lambda$ | 文件名中 slice 后的两段 | $k$ | $D$ | 未补权的目标 |
|---|---|---:|---:|---|
| 0 | 0_-1 | 1 | 68 | $g^2$ |
| 1 | 1_-1 | 5 | 69 | $gQ(z)(b-10z^2)$ |
| 1 | 1_6 | 6 | 69 | $gQ(z)(c-12z^3)$ |
| 1 | 1_7 | 7 | 69 | $gQ(z)(d-9z^4)$ |
| 1 | 1_8 | 8 | 69 | $gQ(z)(e-7z^5)$ |
| 1 | 1_9 | 9 | 69 | $gQ(z)(g-8z^6)$ |
| 2 至 7、11、12 | 相应参数及 _-1 | 0 | 69 | $g$ |
| 8 | 8_-1 | 0 | 70 | $g$ |
| 9、10 | 9_-1、10_-1 | 1 | 65、69 | $g^2$ |

独立检查采取 [UNIT176 第 4.2 节](../UNIT176.md) 的一元模除。$t\ne0$ 时取 $g=-r/t,u=-\rho/t$，乘 $t^6$ 后按 $t^3F_{18}|_{g=-r/t}$ 整除，除式为九次且首项系数为 4。$t=0$ 时 $u=g+r'(0)$，先按 $F_{18}|_{t=0}$ 对 $g$ 取余，再按 $\rho$ 取余，两支都得到零。整个计算只有 $\lambda$ 在素域中取值，$z,b,d,\Lambda$ 均保留为不定元。

由此仅剩表中的点。直接回代 $Q(1)=1$，六行均为零，而末步投影
$$
 j=(0,4,2),\quad \eta=(2,1,0),\quad q=(6,7,4),\qquad \det(j,\eta,q)=10.
$$
故不存在同时使三个二次式为零的射影点。该点 $J_6=0$ 不影响行列式论证。

## 复算

从 MF-01 目录运行

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_cross/q4/verify.py
~~~

只需要本目录中的 verify.py、17 个 .cert 文件以及 Python 和 python-flint。[输出记录](check.log) 给出各文件的权重和项数。核验时不要用 -O 关闭断言。可选地重新找证书，需在已配置 MSVC 的环境，执行后会覆盖同名文件。

~~~powershell
python -B agent_cross/q4/input.py
python -B agent_cross/q4/alpha_source.py
cl.exe /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /Feagent_cross\q4\alpha.exe /Foagent_cross\q4\alpha.obj agent_cross\q4\alpha.cpp
python -B agent_cross/q4/exec4.py 0 1 1/6 1/7 1/8 1/9 2 3 4 5 6 7 8 9 10 11 12
~~~

下一步采用 $p=a-2z\ne0$ 与 $q=b-3z^2$ 作为齐次坐标。后一个 $q$ 是标量，不再代表上面的末步投影。

