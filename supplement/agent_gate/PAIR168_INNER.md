# 168 分有限图 $(2,1)$，负侧纯方向与正侧缩放平方

接 [PAIR168_DOUBLE](PAIR168_DOUBLE.md)。本篇取 $H=\bar h_{12}=0$ 且负侧 $B_*,D$ 的剩余值为零。正侧在放大后的变量 $X=u_+/t$ 上为
$$
 (X-A)^{12}Q(X)^2,\qquad Q=X^2+6AX+v,\qquad Q(A)\ne0 .
$$
若 $Q(A)=0$，由前篇第 1 节应属 $e=0$ 的分支，负侧纯迫使 $d_5=0$，继而正侧的三次式必须是 $X^3$。于是剩余正侧为 $(X-A)^{13}X^3$，$A\ne0$，不可能同时是平方。故本篇涵盖正侧放大平方的全部分布。

## 1. 启动两种尺度

写正侧的实际四次因子为 $(X^2+6aX+v_0)^2+R_0$，$\deg R_0<2$。局部 $h_9,h_{10}$ 对 $R_0$ 有可逆导数块。由中心化及开根
$$
 \bar d_{5,+}=6vA(A^2+10v)=0,\qquad
 \bar d_{6,+}=12(A^2+10v)(A^4+A^2v+3v^2).
$$
负侧仍取缩小因子 $r$，即 $D/r,B_*/r^2$ 整且有一个为单位，$\nu r>0$。设 $k_i=h_{i,-}=r^i k_i^\circ$，$K=k_{10}$。负侧二次根的界 [SQUARE168](SQUARE168.md) 第 2 节给
$$
 k_{11}=O(r^2 k_9,rK),\qquad k_{12}=O(r^3k_9,r^2K).
$$
事实上在自身尺度下，第 11、12 项不早于第 9、10 项的最低层，包含前两项在 $u=-1$ 附近的抵消。第 13 项单独保留。以下若负侧全为零，直接视为所有 $k_i=0$。

取 $\sigma=(R_0,k_9,K,t^2 k_{13},g/t^{11})$。如前篇第 2 节，9、10 权和两个高行的首部约束给
$$
 h_9,k_9=O(t\sigma),\qquad h_{10}-K=O(t\sigma),\qquad
 h_{11}=12t^2 k_{13}+o(\sigma).
$$
这里正侧 $h_{13}=O(R_0)$，故首部的第 13 项只来自负侧，$T=2 k_{13}$。正侧局部线性尾给
$$
 h_{11}=-6a h_{10}-v_0 h_9+O(R_0^2).
$$
若 $K=o(\sigma)$，则 $R_0=o(\sigma)$，所有这些量与 $g/t^{11}$ 同时更晚，矛盾。故 $K$ 达到该层，$h_{10}\sim K$，负侧不可能全为零。并有
$$
 h_9/(tK)\equiv k_9/(tK)\equiv8,\qquad
 L_4/(t^{10}K)\equiv-1/2=6,\qquad L_2/L_4\equiv-2.
$$

### 1.1 负侧自身只留两支

有 $k_9^\circ=O(tr k_{10}^\circ)$。若 $k_{10}^\circ$ 为单位，令 $B_*^\circ=1$，则 $\bar C_*^\circ=0,\ \bar D^\circ=0,\pm5$。记 $z=k_{13}/K$。

若 $k_{10}^\circ$ 为小量，则 $k_9^\circ$ 更晚，故仅可能是负侧内层的判别式零。按 [PAIR168_DOUBLE](PAIR168_DOUBLE.md) 第 1、2 节，可令 $D^\circ=1$ 或 $-2$ 精确成立。后者会给 $k_{10}^\circ=O(k_9^\circ)$，故 $D^\circ=1$。于是
$$
 K\sim2p r^{10},\qquad z\sim5r^3/(2p),\quad d_{5,-}\sim6r^5,\quad p=13 .
$$

## 2. 正侧 $A\ne0$

此时 $t^2 k_{13}\asymp K$，因此负侧必为 $D^\circ=1$ 的判别式零方向。由第 13 项修正的奇部
$$
 \mathbf e_o\sim 9t^{13}(2k_{13})(1,1),\quad
 L_1\sim 2t^{13}(2k_{13}),\quad
 \mathbf Q_o\sim 2L_4L_1(1,-2),
$$
向量的 $\sim$ 按各项读取。$\mathbf Q=O(t^{21}K^2)$，且 $\mathbf j\mathbf Q$ 晚于 $\mathbf e^2$，故中列首部必须同向于 $\mathbf j$。

若 $v=0$，$d_{6,+}$ 首部为单位，奇部 $\mathbf j_o/t^6$ 在 $(1,-2)$ 的非零方向，与 $\mathbf e_o$ 不符。否则 $A^2+10v=0$，$Q$ 为平方。正侧 $d_5$ 对 $v_0$ 的导数为单位，且在 $v_0=9a^2,R_0=0$ 时第 5 项以后精确消失，故
$$
 d_{i,+}=O(d_{5,+},K)\quad(i\ge6).
$$
第 9 式迫使 $d_{5,+}\sim d_{5,-}\sim6r^5$，所以 $\mathbf j$ 首部纯偶，仍矛盾。

## 3. 正侧 $A=0$

调整 $t$ 的单位部分使 $v_0=1$ 精确成立，然后在负侧独立调整 $r$ 如第 1.1 节。此时 $t^2 z$ 是小量。由 $d_{6,+}\equiv9$，
$$
 \mathbf j_o/t^6\equiv9(1,-2).
$$
以 $a,h_9,h_{10}$ 为正侧坐标。反射 $X\mapsto-X$ 使 $a,h_9$ 同时变号，$h_{10}$ 不变。又在 $h_9=h_{10}=0$ 时所有平方根尾为零。因此
$$
 d_{5,+}=8a+o(a,t),\quad
 h_{11}/K=-6a-8t+o(a,t),\quad h_{12}/K\equiv-1 .
$$
例如 $h_{11}$ 的二次以上余项还含 $a$ 或 $h_9$，故除去 $K$ 后仍可用 $o(a,t)$。

由第 9 式及 $\operatorname{res}(Y^2\sqrt P)=0$，
$$
 \begin{aligned}
 8a&=8t+d_{5,-}+o(a,t),\\
 -6a-k_{11}/K&=12t^2 z+o(a,t,t^2 z).
 \end{aligned}\tag{1}
$$
第二行的 $-8t-5t$ 是 $o(t)$。这里整个平方根余项先在 $K$ 层归一，只有 $k_{13}$ 一项可较早，它贡献上式右端，后续项多带 $t$。具体地，正侧 $h_i=O(K)$ 对所有 $i\ge9$ 成立，负侧第 14 项起为 $O(r^{i-13}k_{13},r^{i-10}K,r^{i-9} k_9)$。高次交叉中 9、10 项与对侧相乘均不参与这个留数，11、12 项若有交叉至少再多两权。$g$ 项和第 13 项的比例由前文五行表决定。

### 3.1 若 $t=o(z)$

在负侧 $B_*^\circ=1$ 且 $\bar D^\circ=0$ 时，由 $k_9^\circ=O(tr)$ 得 $D^\circ=O(tr)$，所有奇项均为 $O(tr)$，故 $z=O(tr^4)$，与假设不符。其余两种负侧，$d_{5,-}=o(z)$，且 $d_{3,-}=o(z)$。因此 (1) 给 $a=o(z), k_{11}/K=o(z)$。正侧 $h_{13}/K=O(a,t)$ 由反射得到。于是
$$
 \mathbf e_o/(t^{13}K)\sim18z(1,1),\qquad
 \frac{\mathbf Q_o}{t^{22}K^2}=9(1+tz)(1,-2)+o(1,tz).
$$
后一式由 $L_1/(t^{12}K)=-6+4tz+o(1,tz)$、$\Delta d_2\equiv7$ 及第 13 权修正得出。奇部首末列乘积与中列平方之比为 $O(t^2/z^2,t^3/z)$，严格更晚。因此除 $tz\equiv-1$ 的可能抵消外，奇部已经矛盾。

若 $tz\equiv-1$，则 (1) 强制 $a=O(t)$，需先排除 $k_{11}/K$ 更早的可能。此时负侧只能为 $D^\circ=1$，且 $p\asymp tr^3$。由 $k_9^\circ=O(tr p)$，$\beta^2\sim-2p$，和 [PAIR168_DOUBLE](PAIR168_DOUBLE.md) 第 5.1 节的 $k_{11}^\circ-(1+4\beta)k_9^\circ$ 多项式式子，得 $k_{11}/K=O(tr^2,pr)=o(t)$。故 $a=O(t)$ 且 $r^5=O(t)$，$\mathbf j=O(t^6)$。

由负侧商的局部导数，
$$
 [u_-]\mathcal L/(t^{12}K)\equiv10tz,
 \qquad (4\mathbf Q_6+\mathbf Q_3)/(t^{22}K^2)\equiv4\cdot6\cdot10tz\ne0 .
$$
这里 $k_{11}/K=o(t)$，$d_{2,-}=o(1)$，普通修正全晚于此层。$10tz$ 正来自 $U_0$ 的商导数 5 乘 $2tz$。于是 $\mathbf Q$ 首部纯偶，$\mathbf j$ 的奇方向不同于 $\mathbf e$。整列首末之积仍晚于中列平方，矛盾。

### 3.2 若 $z=O(t)$

负侧 $D^\circ=1$ 时 $r^3=O(pt)$，所以 $d_{5,-},d_{3,-}=o(t)$。负侧 $B_*^\circ=1$ 时若 $\bar D^\circ\ne0$ 则 $z\asymp r^3$ 且 $\bar d_{3,-}^\circ=0$，同样得到这两界，若 $\bar D^\circ=0$ 用 $D^\circ=O(tr)$ 即可。于是
$$
 a/t\equiv1,\qquad k_{11}/(tK)\equiv-6 .
$$
按 $[u_-]\mathcal L$、$L_1$ 两式读出
$$
 \frac{L_1}{t^{12}K}\equiv -6,\qquad
 \frac{L_2+2L_4}{t^{12}K}\equiv3 .
$$
第二式因 $[u_-]\mathcal L/(t^{12}K)\equiv-2(-6)=12$，$2(L_2+2L_4)-L_1=[u_-]\mathcal L$。故
$$
 \mathbf j/t^6\equiv (11,9,8),\qquad
 \mathbf Q/(t^{22}K^2)\equiv (5,9,8).
$$

正侧 $h_i/K$ 在 $9,\ldots,14$ 项（奇下标再除 $t$）依次为
$$
 8,1,12,12,7,1 .
$$
这些数由 $h_i=-6a h_{i-1}-h_{i-2}+O(R_0^2)$ 及反射的精度给出。正侧 $d_2,d_3/t,d_4$ 的剩余值为 $7,10,8$。故前篇的局部余式参数
$$
 r_{3,+}/(tK)\equiv9,\quad r_{2,+}/K\equiv2,\qquad
 r_{3,-}/(tK)\equiv z/t,\quad r_{2,-}/K\equiv0.
$$
末步首末两列的奇方向均为 $(1,-2)$。其非零性保证 $w$ 在 $t^8 K$ 层，故由前篇第 2.1 节的两端余式法，必须 $\Delta(r_3/t+6r_2)/K\equiv0$。即 $z/t\equiv8$。代回两端二阶、三阶系数得
$$
 \mathbf e/(t^{14}K)\equiv(3,5,3).
$$
三列是等比缩放，直接取前两行的结式 $[J,Q]^2-4[J,E][E,Q]$，剩余值为 1，矛盾。

## 4. 核验

[程序](pair168_inner.py) 与 [日志](pair168_inner.log) 检查正侧精确几何首部、第 3.2 节诸低项及最终结式。其余五行与局部导数沿用 [PAIR168_DOUBLE](PAIR168_DOUBLE.md) 与 [PAIR168_10](PAIR168_10.md)。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_gate/pair168_inner.py
~~~

剩余正侧位置只可能为 $(X-A)^{13}X^3$，$A\ne0$，负侧仍为纯方向。
