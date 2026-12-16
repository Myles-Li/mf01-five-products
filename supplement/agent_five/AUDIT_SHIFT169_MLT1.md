# SHIFT169 第 2 节的独立复核

2026 年 12 月 15 日。复核 [SHIFT169.md](../agent_gate/SHIFT169.md) 中 $m<1$ 的两个分支，含其在第 1 节所用的共同估计。第 3 节和同中心续篇不在本次范围内。以下 $\nu(13)=1$，$O$ 表由括号内各量生成的分式理想，$o$ 表再乘极大理想。所有赋值都允许分数。

**结论。** 初稿第 1.1 节的第 13 权整除断言有误，已反馈并核对作者加入的 $\beta$ 修正。修正后第 2 节的两种方向均可排除。以下补明两处精度。第 2.1 节式 (7) 的完整奇向量用到了比 $M_3=O(13t\delta,t^2)$ 更强的估计，直接展开可得。第 2.2 节估计 $B$ 的奇部时可保留 $13t^4$ 和 $g$ 两项，或先从 $\Delta h_{10}$ 证明 $I$ 与 $13/M_*$ 同阶。两处都不改变结论。附录为独立的有理数核验。

## 1. 首层整除和换尺度

在模 13 的多项式环，$\sqrt{1+az^2+bz^3}$ 的第 13 项为 $3a^5b+2a^2b^3$，模 $R=a^3-3b^2$ 的余式为 $11a^2b^3$。这也是第 2 节开头需要先有正确首层论证的原因。单凭 $m<1$，还不能预设 $a$ 和 $b$ 不靠近判别式零的位置。

现稿取 $\beta=6a^5b+4a^2b^3$。我独立将 $H_8$ 的二项式展开平方，得
$$
 \frac{H_8^2-(1+az^2+bz^3)(1-\beta z^{13})}{R}
 =6bz^9+10a^2 z^{10}+ab z^{11}+(4a^3+9b^2)z^{12}
 +(6a^4+12ab^2)z^{14}+11a^3b z^{15}+(3a^5+7a^2b^2)z^{16}.
$$
各项都在 $(b,a^2)$ 中。再乘两侧时，$Y^{13}z_+^{13}=t^{13}(X^{13}+1)$，$Y^{13}z_-^{13}=-t^{13}(X^{13}-1)$，$Y^{13}z_+^{13}z_-^{13}=-t^{26}$。这给出原文修正项 $\eta_*,\xi_*$ 的符号。模该理想和 13 后，普通输入的根就是 $Y^8 H_{8,+}H_{8,-}$，它是首一多项式，故普通项确实满足所需整除性。

五行取 $N=t^{10}M_*$ 及 $Nt$ 后，$h_{9,s}=O(tM_*)$，$\Delta h_{10}=O(tM_*)$。由于 $m<1$，$13=o(M_*)$，所以 $b_s R_s=o(M_*)$，至少一侧的 $a_s^2R_s$ 与 $M_*$ 同阶。两侧的 $h_{10}$ 同首部，第二侧也同阶。相除即得 $b_s=o(a_s^2)$，于是 $R_s\sim a_s^3$。取 $a_+=x=\sigma^2,a_-=\lambda^2x,M_*=x^5$，可选 $\bar\lambda^5=1$，且 $0<r=\nu\sigma=m/10<1/10$。此后每个 $i\ge13$ 的普通项都属 $O(13,\sigma^i)=o(M_*)$，$\beta$ 也为 $o(M_*)$。故可回到 $\eta^{13},\xi^{13}$ 重新用五行，且 $H=8$。

## 2. 从实际长除重算五行与交叉项

对 $F$ 取 $G=F\bmod Y^8$，再令 $G=Y^4 L+E$，此处 $L$ **保留商常数**。五行取 $G_{15},G_{14},G_{13},L_3,E_7$。按 $P_9,P_{-9},P_{-10},T_0,\Gamma$ 排列，五列有理行列式为 $19730006016\equiv6$。以 $P_{10}$ 为输入，消去五行的修正系数在有理数上恰为 $(-5,5,1,0,0)$。因此不必将一个剩余域的近似核拿来重复扣除。取 $H=8$，令
$$
 V_+=H(P_{10}-5P_9),\quad V_-=H(P_{-10}+5P_{-9}),\quad
 G_0=-2((V_++V_-)\bmod Y^8)=-16384Y^6.
$$
故 $l_4\equiv9,l_2\equiv-18$，完整商为 $U_0=G_0/Y^4$。任意精确核倍数对 $l_1,l_2+2l_4$ 均无影响。$L$ 的正次项已非零。

独立从 $\sqrt P=S+T$ 的负幂部分 $T$ 出发，$G=-2[ST]_{\ge0}$。置 $f=(X-1)^2$。正侧二次改动在 $S$ 中为 $t^2a_+Y^8/(2f)$，乘主尾得到 $G_0/(2f)$。负侧已有的尾乘正侧二次系数，给 $-((V_-/f)\bmod Y^8)$。正侧自身的同侧高阶变化已落在 $h_{11},h_{12}$，此处不能再算一次。除数 $B$ 的变化为 $t^2a_+Y^4/(4f)$，故长除输入还须减去 $(Y^4/f)U_0/4$。这重得 $C_H$。三个分量都是 $Y^4$ 的倍数，所以不产生本层余式。反射得到负侧 $C_H^-$。

对下表各行先在有理数上解五个修正系数，再降模 13。右列写修正后各项。

| 输入 | 加到 $T_0,\Gamma$ 的系数 | $L_4,L_2,L_1,E_6,E_5,E_3$ |
|---|---|---|
| $-2P_{11}$ | $11,4$ | $7,5,9,0,8,8$ |
| $+2P_{-11}$ | $2,9$ | $0,6,4,0,5,5$ |
| $-2P_{12}$ | $3,7$ | $11,1,5,0,1,1$ |
| $-2P_{-12}$ | $10,6$ | $5,0,8,0,12,12$ |
| $C_H$ | $0,0$ | $0,12,11,0,0,0$ |
| $C_H^-$ | $0,0$ | $6,0,2,0,0,0$ |

另算 $T_0+11\Gamma$ 的 $E_7,E_5,E_3$ 为 $0,9,9$。对 $J$，三个直接列按 $J_7,J_6,J_5,J_3$ 的响应为 $(7,7,5,8),(1,8,11,1),(4,5,10,9)$。在实际数域上先用 $J_7$ 消去完整 $d_5$ 差项，降模后 $d_6,d_7$ 对 $j_o$ 分别贡献 $(1,-2),(9,10)$。所以即使后续尺度很晚，也不用保留未消尽的 $13\Delta d_5$。

## 3. 第 2.1 节，$\bar\lambda\ne1$

### 3.1 起始不等式和 $13t^{11}$ 层

$h_{9,s}\sim-tx^5$，$R_s\sim a_s^3$，故
$$
 d_{5,s}=\frac{tx^5+5\cdot13 A_s^9}{10a_s^2}+o(tx^3,13/x^2).
$$
用 $\lambda^{-4}\equiv\lambda$、$\lambda^6\equiv\lambda$ 和 $d_{6,s}\sim3 a_s^3$ 得式 (5)，其中 $1/10+6\equiv10$。第 $i=7,8,9$ 权的误差除 $t^5$ 后为 $t^{i-5}O(13,\sigma^i)$，比 $tx^3$ 晚。$g/t^5=O(t^6 M_*)$ 也晚。因 $1-\lambda$ 为单位，必有 $\ell+m\ge1$。于是
$$
 \nu(tx^6)\ge1+2r>1,\qquad
 \nu(t^2\sigma^{13})\ge2-7r>1 .
$$
这让 12 权及更高普通项除以 $t^{11}$ 后严格晚于 13。9、10 权与二次项的交叉也属 $O(tx^6)$，因为 $h_9=O(t x^5), h_{10}=O(x^5)$。$T_0,\Gamma$ 的小修正可放回各自列，五阶子式仍为单位。由上表得
$$
 k_0=t^2\delta^{13}/13\equiv-20(A^{11}-D^{11}),\qquad g=O(13 t^{11}).
$$

若右端非零，$\delta$ 为单位且 $\ell=1/2$。设 $T_1=t\cdot13/M_*$。此时 $B-Y^4=O(t^2x)=o(T_1)$，$e_o,q_o$ 在 $T_1$ 层分别为非零 $(1,1),(1,-2)$ 倍数。$j_o$ 在 $t^6x^3$ 层为非零 $(1,-2)$ 倍数，且该层更晚。若 $w$ 整，$q_o$ 与 $we_o$ 不能抵消。若 $w$ 非整，除以 $w$ 后 $q_o/w$ 更晚，强迫 $wj_o$ 与 $e_o$ 同首方向，亦不可能。

### 3.2 相同十一阶首部和射影比较

若 $\bar A^{11}=\bar D^{11}$，两者均非零，$\bar A/\bar D$ 为 11 次单位根。它的 9 次方不可能等于非平凡五次单位根。故式 (5) 给 $\ell+m=1$。在 $13t^{11}$ 层，$h_{11,+}+h_{11,-}$ 为 13 的单位倍，差为 $o(13)$。所以 $q/t^2$ 首部仅第 6 坐标非零。$j=O(t^6x^3)$，其奇向量在该层是非零 $(1,-2)$ 倍数。这里 $d_5=O(tx^3)$，来自中心的第 13 权为 $O(t^{13}\delta^{13})$ 加 $O(13t^{13})$，由上节给的 $k_0$ 足以压到 $O(13t^{11})$。对 $\ell$ 很小也有效。

$\bar A+\bar D\ne0$，故 $e_6\sim\Sigma\asymp t^3/M_*$，$e_o/(t^3/M_*)$ 首部为 $9\delta^{13}(1,1)$。即使 $e_6$ 非整，独立缩放三列也不影响行列式是否为零。若 $\delta$ 为单位，这三列降模后行列式非零。故 $\delta$ 为小量。这时 $q,e$ 首部都只在第 6 坐标，而 $j$ 有非零奇部。三项 $4w^2j,-4we,q$ 的最低层若含第一项，其奇部无法抵消。因此后两项同阶，第一项更晚，得到
$$
 w\asymp M_*/t,\qquad w^2j/t^2=O(t^2 M_*^2 x^3)=O(13^2 x^3).
$$
该论证不要求 $\nu w$ 的符号。若使用齐次坐标，零根会强迫 $q=0$，无穷根会强迫 $j=0$，也已排除。

为取式 (7) 的精度，直接将 $M$ 的两个三次式相乘。令 $a'_s=a_s+91A_s^2,\ b'_s=b_s+13A_s a_s+455 A_s^3$。则
$$
 M_5=13t\delta,\qquad
 M_3=-26t\delta+2t^2\Delta a'+t^3(\Delta b'+13(Aa'_- -Da'_+)).
$$
由 $a_s=O(x),b_s=o(x^2),13=o(x)$ 得 $M_5,M_3=o(x)$。单用 $M_3=O(13t\delta,t^2)$ 在 $2\ell\le\nu x$ 时不够。现有 $w/t^2\asymp M_*/t^3$，故 $O(t^3)$ 余式变为 $O(M_*)=o(x)$，得到 $q_o/t^2=O(\delta^{13})+o(x)$。其实下一步只用 $q_5$，用 $M_5$ 一项也足够。

### 3.3 权 12 的精度

记 $U=\Delta h_{11}/(tM_*),\ V=x(1-\lambda^2)$。$U=10\cdot13\,\Delta A^{11}/(tM_*)+O(x)$，由 $\Delta A^{11}/\delta$ 在相同非零剩余值为单位知 $(x,U)=(x,\delta)$。记这个理想为 $D_0$。$\Delta h_{12}/M_*=7V+o(D_0)$，因为 $\lambda^{12}\equiv\lambda^2$，且含 13 的奇修正变成 $O(t\delta,tx)$。

这里要只对奇行提高精度。除以 $t^{12}M_*$ 后，后续普通项模 13 部分属于 $O(t\sigma^3)=o(x)$，带 13 的部分按反射提取 $\delta$ 或 $a,b$ 的差，得 $O(t^2D_0)=o(D_0)$。修正交叉项乘 $x$ 以后，9、10 权只需其在 $N$ 层的剩余向量。完整奇块中 $T_0,\Gamma$ 的系数变化为小量，故先用单位子式把 $k/t,\gamma/t$ 压入 $O(D_0)$ 再降模。这样没有预设 $\delta$ 比 $x$ 大或小。由第 2 节的表，
$$
 k/t=11U+3(7V)+o(D_0),\qquad l_1/t^2=9U+5(7V)+11V+o(D_0).
$$
$B_5/t^2=V/2+o(x)$ 来自 $Y^4$ 乘两侧二次项的四分之一。代入 $l_4\equiv9$ 得
$$
 t\delta^{13}/M_*=11U+8V+o(D_0),\qquad
 q_5/t^2=6U+V+o(D_0).
$$
若 $\nu\delta<\nu x$，第二式有非零 $\delta$ 阶首部，与式 (7) 矛盾。故 $\delta=O(x)$，第一式左端为 $O(tx^8)=o(x)$，导致 $U\sim4V$，再得 $q_5/t^2\sim12V$，仍矛盾。

## 4. 第 2.2 节，$\bar\lambda=1$

### 4.1 差的估计与中心

令 $c_s=b_s/\sigma^3=o(\sigma)$，$I=(1-\lambda^2,c_+-c_-)$。移去 $\eta^{13},\xi^{13}$ 后，普通奇系数按权 $i$ 为 $O(13\delta,13\sigma^2 I,\sigma^i I)$，因为两侧相等时奇式精确消失，模 13 则只有 $a,b$ 的齐次项。五行中的四个奇行对 $\Delta h_9/t^2,\Delta h_{10}/t,t^2\delta^{13},g/t^{11}$ 可逆，精确对称核只属于偶部。于是四个量都在
$$
 K=(13\delta,13\sigma^2 I,\sigma^{11} I)
$$
中。这里 9 权与二次根的交叉属于同一个 $K$，五行中遇到 $\eta^{13},g$ 另有小修正时保留在对应列即可。

除去 $13$ 倍修正后，$\Delta h_9/\sigma^9,\Delta h_{10}/\sigma^{10}$ 对 $(\Delta c,1-\lambda^2)$ 的剩余差商矩阵为 $\operatorname{diag}(10,40)=\operatorname{diag}(10,1)$。故 $\sigma^{10} I\subseteq K$。其中 $13\sigma^2 I,\sigma^{11} I$ 严格晚于 $\sigma^{10}I$，因为 $1-8r>0$。得到 $I=O(13\delta/M_*)$。若 $\delta=0$ 则 $I=g=0$，不允许。此后 $K=(13\delta)$，且 $\Delta h_9=O(t^2\cdot13\delta)$。

在 9 权中，$a$ 差对普通项的影响至多是 $O(\sigma^9 c_s I)=o(13\delta)$。于是
$$
 10\sigma^9\Delta c=-5\cdot13\Delta A^9+o(13\delta),\qquad
 \Delta d_5=\frac{13\Delta A^9}{2x^2}+o(13\delta/x^2).
$$
第 9 式中其余项含 $t(13\delta,\sigma^6 I)$ 或更晚，强迫 $\Delta A^9/\delta\equiv0$。若 $\delta$ 是小量，上式左端降为 $9\bar A^8\ne0$，故 $\delta$ 为单位。两中心都是单位且比为非平凡九次单位根，故 $\Delta A^{11}$ 也是单位。$h_{11}$ 的模 13 部分之差只在 $O(\sigma^{11} I)=o(13)$ 中，五行给 $t^2\delta^{13}/13\equiv-20\Delta A^{11}\ne0$，所以 $\ell=1/2$。此处未对单侧 $t x^6$ 与 13 的大小作假设。

### 4.2 奇部和对称参考式

令 $T_1=t\cdot13/M_*$。$B$ 的奇部可先取 $O(t^2x I,13t^4,g)$，三项都严格晚于 $T_1$。若要写成原文较紧的 $O(t^2 x I)$，从 $\Delta h_{10}=O(13t)$ 与 $11\cdot13\Delta A^{10}$ 为 13 的单位倍可知 $\sigma^{10}I\asymp13$，因为九次单位根之比的十次方不为 1。故其余两项能吸收。$q_o,e_o$ 在 $T_1$ 层分别为非零 $(1,-2),(1,1)$ 倍数，$q_6=O(T_1,t^2 x)$，$e_6=O(T_1)$，$j_o=O(t^6\cdot13/x^2)$。这里 11 权起的奇系数只需 $K$，而 $q_6$ 中须保留 $h_{11,s}=O(13,tx^6)$ 的第二项。

对称参考式取
$$
 16A_*+8t A_*^2+tx=0,\qquad b_*=-560A_*^3-14x A_*,\qquad a_*=x .
$$
低阶根满足 $A_*=O(tx),b_*=O(tx^2)$。置 $Y_*=X^2-(1+tA_*)^2$，则参考输入为 $Y_*^{14}(Y_*^2+d)$。按 $Y_*$ 展开，$S$ 只含 $Y_*^8,Y_*^6,Y_*^4,Y_*^2,1$，$B$ 只含 $Y_*^4,Y_*^2,1$，故 $J$ 至多含 $Y_*^2,1$，$j_*=0$。同理 $G$ 是偶式且至多 $Y_*^6$，五行成立。

记 $F$ 生成 $(b_s-b_*)/\sigma^3$。从普通项减参考式，权 10 起每项都在 $(13,\sigma^{10}F)$ 中，因 $\sigma^{10}I=O(13)$。$t^{13}\delta^{13},g=O(13t^{11})$，$\xi^{13}$ 只进低六次。由 $P_{\pm9}$ 独立得到 $h_{9,s}-h_{9,*}=O(t(13,\sigma^{10}F))$。另一方面
$$
 h_{9,s}-h_{9,*}=10x^3(b_s-b_*)+5\cdot13A_s^9+o(13,\sigma^9 F).
$$
其中 $a$ 的差乘 $c_s$ 提高精度，与前节相同。比较共同最低项给 $\sigma^9F=O(13)$，再代回得到 $b_s-b_*\sim-13A_s^9/(2x^3)$。第 6 权起普通项差至多 $O(t^6(13,\sigma^6 I,\sigma^6 F))=O(t^6\cdot13/x^2)$，故
$$
 j_6\sim\frac{7t^5\cdot13}{2x^2}(A^9+D^9),\qquad j_o/j_6=O(t).
$$
注意两侧九次方的和是单位。用 $j$ 消去第 6 坐标，$q_o$ 新增项为 $O(tT_1,t^3x)$，其中 $t^3x/T_1\asymp x^6=o(1)$。$e_o$ 新增项仅 $O(tT_1)$。两个奇向量保留不同首方向，不可能存在共同根。

## 附录。独立复算关键表

下段以 python-flint 在 MF-01 目录内执行。未导入原证明程序。局部根用二项式展开，五行修正在有理数上精确求解，最后再降模。

~~~python
from flint import fmpq_mpoly_ctx as C,nmod_mpoly_ctx as D,fmpq
A=C.get(('a','b','z'));F=D.get(('a','b','z'),13)
a,b,z=A.gens();R=a**3-3*b**2
Y=(1-z)**13*(1+13*z+(a+91)*z**2+(b+13*a+455)*z**3)
def md(q):return int(q.p)*pow(int(q.q),-1,13)%13
def red(p):return F.from_dict({k:md(q) for k,q in p.to_dict().items()})
def tr(p):return A.from_dict({k:q for k,q in p.to_dict().items()if k[2]<17})
def root(p,d):
 X=p-1;G=1+0*z;T=G
 for i in range(1,9):
  T=tr(T*X)*fmpq(1+d-d*i,d*i)
  G+=T
 return G
def cf(p,j):return A.from_dict({(r,s,0):q for (r,s,t),q in p.to_dict().items()if t==j})
H=root(Y,2);D4=root(Y,4)
for p,j,vals in [(H,9,[10*b*R,8*a**2*R,a*b*R,(-6*a**3-3*b**2)*R]),(D4,5,[-a*b,3*a**3+6*b**2,9*a**2*b])]:
 for k,v in enumerate(vals):
  w=red((cf(p,j+k)-v)/13)
  print(j+k,[int(w[m])for m in ((0,0,0),(1,0,0),(0,1,0))])
H=root(1+a*z**2+b*z**3,2)
T=A.from_dict({k:q for k,q in H.to_dict().items() if k[2]<9})
Q=red(T*T-(1+a*z**2+b*z**3)*(1-(6*a**5*b+4*a*a*b**3)*z**13))
assert not Q%red(R)
print(Q//red(R))
print(red(cf(H,13)),red(cf(H,13))%red(R))

from flint import fmpq_poly as f,nmod_mat
x=f([0,1]);Y=x*x-1;Z=Y**8;B=Y**4
def mod(t):return int(t.p)*pow(int(t.q),-1,13)%13
def P(i):return Y**16//(x-(1 if i>0 else -1))**abs(i)
def col(F):
 G=F%Z;L,E=divmod(G,B)
 return [G[i] for i in (15,14,13)]+[L[3],E[7]]+[L[i]for i in (4,2,1)]+[E[i]for i in (6,5,3)]
def vec(F):return [mod(u) for u in col(F)]
def matrix(V):return nmod_mat([vec(t)for t in V],13).transpose()
T=x**13*Y**3; Gamma=x**13
base=[P(9),P(-9),P(-10),T,Gamma]
from flint import fmpq_mat
W=fmpq_mat([col(I)for I in base]).transpose()
A=fmpq_mat([[W[i,j] for j in range(5)]for i in range(5)])
print('det',A.det(),mod(A.det()))
def resp(F):
 v=fmpq_mat([[u] for u in col(F)])
 u=A.solve(fmpq_mat([[-v[i,0]] for i in range(5)]))
 w=v+W*u
 assert not any(w[i,0] for i in range(5))
 print([mod(u[i,0]) for i in range(5)], [mod(w[i,0])for i in range(5,11)])
 return [u[i,0] for i in range(5)], [w[i,0]for i in range(5,11)]
u,_=resp(P(10))
print('exact kernel',u)
H=8
V=H*(P(10)+u[0]*P(9))
Wm=H*(P(-10)+u[1]*P(-9))
G=-2*((V+Wm)%Z);L=G//B
print('exact G',G//Y**6,'even',G%Y**6)
def cross(s):
 F=(x-s)**2
 T=(Wm if s==1 else V)//F
 assert T*F==(Wm if s==1 else V)
 return (G//F)/2-(T%Z)-(B//F)*L/4
for s in (1,-1):
 for C in [-2*s*P(s*11),-2*P(s*12),cross(s)]:resp(C)
def jcol(i):
 J=-2*((Y**8//(x-1)**i)%B)
 return [mod(J[k]) for k in (7,6,5,3)]
for i in range(5,8):print('J',i,jcol(i))

print("T0+11Gamma",vec(T+11*Gamma))
~~~

