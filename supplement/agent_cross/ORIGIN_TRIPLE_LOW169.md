# 原点放大后的低区间，两个三重根补证

接 [低区间偶式](ORIGIN_INNER169.md)、[较大尺度三重根](ORIGIN_TRIPLE169.md)。本篇处理 $0<\tau<1/24$ 时放大后 $\bar M=(x^2+c)^3,\ c\ne0$。仍是独立 $\gamma$，没有借用 14 阶关系。

在本区间，$\lambda$ 是小量，不能从最后奇高行直接限制 $h$。新问题是 $H=-2h^{13}$ 与 $T=\lambda h$ 可能同时达到局部开方的第十层。下文先排除这种抵消，再把余下情形接回已有的低阶局部展开。

## 1. 两簇展开和首个比较

完全沿用 [较大尺度三重根第 1 节](ORIGIN_TRIPLE169.md) 的 $h,N,Y,t,\ell,A_\sigma,B_\sigma,I,\iota,n,p$，以及第 2 节的 $u_i,b_i,m_9,m_{10}$。区别在于
$$
       D=\nu\delta=1-18\tau>3E,\quad E=\nu z=2\tau,\quad
       K=\nu\lambda=D-3E>0,\quad T=\lambda h,\quad H=-2h^{13}.
$$
先不假定 $I\ne0$。在 $Y^{13}N$ 之外的奇方向，另有 $H y^{13}N,\ \binom{12}6\gamma y^{13}$。后者只作用于 $G_{13}$。将 $h^{26}N$ 等六次以下项只用于末步第二投影。按 $G_{13}$ 和 $F_{25}$ 分别给出
$$
 \begin{aligned}
       \gamma&=O(t^9 I,H,z^3 T,\delta z t^2 I),\\
       T&=O(t^9 I,H,\mu t^2 I).
 \end{aligned}\tag{1}
$$
这里 $F_{25}$ 中的直接平移项为 $(2-26)T$，其他直接平移含 $z T$ 或更高项。$\gamma$ 的非主项至少多带 $\delta z^3$。端点修正中不含平移的奇影响全部另含 $t^2 I$。因此只需先代入第一式，再吸收含小倍数的 $T$。

若 $I=0$ 或 $t=0$，(1) 给 $\gamma,T=O(H)$，但 $G_{15}$ 上 $H$ 列为 11，其他修正为 $o(H)$。只能 $H=\gamma=0$，矛盾。以下二者均非零。

现在 $G_{15},G_{11}$ 除了局部开方及 $H$ 列，奇误差只有
$$
              O(z^2 T,\delta t^2 I)+o(H)+O(\delta z^3\gamma).
$$
这是因为直接平移最早进入 $G_{11}$ 的是 $x^6 M$ 列，比例为 $\theta h=z^2 T$。在 $\min(9\ell+\iota,D+\iota,\nu H)$ 处，$m_9,H_0=y^{13}Y^3$ 的两列行列式为 $8\cdot11-12\cdot11\ne0$，所以
$$
                          H=o(t^9 I,\delta I).
$$
偶行 $G_{14}$ 因而在 $\min(9\ell,D)$ 层与 [较大尺度三重根第 2 节](ORIGIN_TRIPLE169.md) 完全相同。特别是
$$
        9\ell\le D,\qquad
        t^9\langle u_9\rangle=-\delta+8t^{10}\langle u_{10}\rangle+o(\delta,t^{10}). \tag{2}
$$
说明偶行到上述精度的理由如下。$H$ 的偶影响另含 $t^2 I$，$\gamma$ 除主项以外另含 $\delta z^3$，其主项对 $G_{14}$ 恒无贡献。$13$ 倍平移的偶项是 $o(\delta)$，$x^6 M$ 及更低列完全不影响该行。

## 2. 两次改进 $T$ 的精度

此处 $E$ 可能比 $\ell$ 小，不能把 $z^2 t^9$ 当作 $o(t^{10})$。故先令
$$
               R=t^9\Delta u_9,\qquad W=t^{10}\Delta u_{10},\qquad
               \chi=10\ell+\iota .
$$
把 (1) 中局部开方的 $O(t^9 I)$ 改为 $O(R,t^{10}I)$，因为 9 权只有一个奇方向。于是
$$
        T=O(R,t^{10}I,H,\mu t^2 I),\qquad
        \gamma=O(R,t^{10}I,H,\delta z t^2 I).
$$
在 $\min(\nu R,\chi,\nu H)$ 处，$z^2T=o(R,t^{10}I,H)$，用到 $z^2\mu t^2 I=\delta t^2 I=o(t^{10}I)$。故 $G_{15},G_{11}$ 两行依次是
$$
              8R+6W+11H,\qquad 12R+4W+11H .
$$
$m_9,H_0$ 两列独立，先得 $R,H=O(t^{10}I)$，再得
$$
 R=7W+o(t^{10}I),\quad H=5W+o(t^{10}I),\quad
 \gamma=O(t^{10}I),\quad T=O(t^{10}I,\mu t^2 I). \tag{3}
$$
局部四次根的 $J_7$ 行仍给
$$
                 \Delta b_5=-2t\Delta b_6+O(t^2 I).\tag{4}
$$
确实外来扰动的 $J_7$ 影响严格更晚，$H y^{13}N$ 的次数至多 19，不影响 $J_7$。

## 3. 排除 $\Delta u_{10}/I$ 为单位

反设 $\nu W=\chi$。由 (3) 有 $\nu h=\chi/13$。于是 $z t^2 I=o(h)$，所以 $\mu t^2 I=o(T)$。进而 $T=O(t^{10}I)$。至 $\chi$ 阶，$F_{25},L_1$ 的局部列和 $H$ 列如下。这里用直接开根的定义，$B_7=0$。

|列|$G_{15}$|$G_{11}$|$F_{25}$|$L_1$|
|---|---|---|---|---|
|$m_9$|8|12|8|2|
|$m_{10}$|6|4|11|7|
|$H_0$|11|11|7|0|
|$y^{13}$|0|0|0|0|

$\lambda$ 列只给 $F_{25}$ 中的 $2T$ 首项。$\mu$ 及以下修正的奇影响属于 $O(\mu t^2 I,zT)$，严格高于 $\chi$。由 (3)，故有
$$
          2T+11W=o(t^{10}I),\qquad L_1=8W+o(t^{10}I).
$$
特别地
$$
          K=12\chi/13,\qquad D=K+3E>9\ell,\qquad
                       \nu\theta,\nu\mu>9\ell . \tag{5}
$$

### 3.1 只能为大根

这里 $L_4,L_2=O(t^9)$，$B_5,B_3=O(t^2 I)$。先把低六次项精确分开。记 $M_h=M(y-h)=N+26h y^5$，令 $\widehat e$ 为去掉 $N+(h^{26}-z^{-13})M_h$ 后的未归一化第二投影。这些低项来自 $y^{26}N=Y^{13}N+N+13C(Y)N$、平移的常数幂和原输入的低六次式，其中 $13C(Y)=(1+Y)^{13}-Y^{13}-1$。它们不影响 $S,B,L,j,Q$，且 $B_7=0$，故精确有
$$
 \begin{aligned}
 c_0&=1-z^{13}(1+h^{26}),\\
 e^\natural&=c_0(1,0,n)+(1-z^{13}h^{26})(0,26h,0)+z^{13}\widehat e .
 \end{aligned}\tag{5a}
$$
这里 $c_0$ 是单位。低区间的 $13E$ 可能小于 $8\ell$，所以不能将 $c_0$ 逐项替换为 1。按 (5) 有 $K>9\ell$。参考输入 $Y^{13}N$ 的余式为 $O(t^9)$，奇部为 $O(t^9 I)$。$H,\gamma,T$ 为 $O(t^{10}I)$，$13h=z^{12}T$。其余扰动为 $O(13,\lambda)$，奇部另含 $t^2 I$ 或已计入的平移项，故 $\widehat e_1=O(t^9)$ 且 $\widehat e_2,\widehat e_3=O(t^9 I)$。从 (5a) 得
$$
 e^\natural_1=c_0+o(t^8),\qquad
 e^\natural_2/e^\natural_1=o(t^8 I),\qquad
 e^\natural_3/e^\natural_1=n+o(t^8 I).
$$
其中第三项用 $n=O(t^2 I)$。小根会给 $w_0=O(z^{26}L_4 t^9)$，且 $j_2=O(t^5 I)$。若 $L\ne0$ 则 $L_4\ne0$，将 $Q_2$ 行除以 $L_4$ 得 $2L_1-L_4B_5=O(t^9)o(t^8I)$，故 $L_1=o(t^{10}I)$。若实际 $L=0$ 也一样。矛盾。

### 3.2 大根的八权条件

大根使
$$
             j_2=o(t^8 I),\qquad j_3-nj_1=o(t^8 I).
$$
这是因为 $j_1=O(t^5)$，$Q_2,Q_3=O(t^{18}I)$。到 8 权只需在 $y^{26}N$ 计算 $j$ 和 $F=J_7$。记
$$
    U=j_2-10F,\qquad R_*=j_3+2j_2-nj_1-10F .
$$
按 [八权补证](../TRIPLE169_EIGHT.md) 的开方系数，写 $(A_+,B_+,A_-,B_-)=(a,b,c,d)$ 仅限本段。则
$$
 \begin{aligned}
 U&=3\left(a^3+2b^2-c^3-2d^2\right)t^6+O(t^7I),\\
 F-U&=6(ab-cd)t^5+O(t^7 I),\\
 R_*&=-(a+c)(ab-cd)t^7+R_8t^8+O(t^9 I),\\
 R_8|_{b=d=0}&=a^4+9a^3c+4ac^3-c^4 .
 \end{aligned}
$$
因 $9\ell<D$，两侧 $B(A^3-3B^2)=0$ 的剩余值均为零。若 $\iota>0$，沿两侧差除 $I$ 的方向有 $\mathrm d(AB)=\mathrm d(A^3+2B^2)=0$。若 $B=0$，则 $A$ 为单位，两个微分独立。若 $B\ne0$，$A^3=3B^2$，雅可比行列式 $4B^2-3A^3=-5B^2\ne0$。均矛盾。

若 $\iota=0$，两侧 $AB$ 相同。非零时由 $A^3=3B^2$ 和 $A^3+2B^2$ 相同得 $A^3$ 相同，再由 $AB$ 相同得 $A^5$ 相同，迫使两侧相同。只剩 $B_+=B_-=0$ 的剩余情形，其中 $a^3=c^3\ne0,\ a\ne c$。由 $F-U$ 得 $ab-cd=O(t^2)$，故 $R_8$ 应为零。实际 $R_8=5a^3(a-c)\ne0$，矛盾。

## 4. 归回两侧分类

现在 $\Delta u_{10}=o(I),\ \Delta u_9=o(tI),\ H=o(t^{10}I)$，与 (2)、(4) 合在一起恰为 [较大尺度三重根第 2 节](ORIGIN_TRIPLE169.md) 的式 (3)。复用该文第 4 节中仅依赖这三条和局部根坐标的推理。

1. 若 $\iota>0$，$\mathrm d(AB)=0$。共同 $A\ne0$ 时 $\mathrm d u_{10}=40 A^4\mathrm d A\ne0$，共同 $A=0$ 时 $\mathrm d u_9\ne0$。已矛盾。
2. 若 $9\ell<D$ 且两侧 $B=0$，两侧 $A^5$ 相同，$\Delta A,\Delta b_6$ 均为单位。若 $D>10\ell$，沿用 $B_\sigma/t\equiv9 A_\sigma^2$ 及 (4)，要求 $A^3$ 也相同，矛盾。若 $D\le10\ell$，用下文的末步条件。
3. 若 $9\ell<D$ 且两侧 $AB\ne0$，有 $A^3=3B^2$，两侧参数比为非平凡五次单位根，$\Delta A,\Delta b_6$ 为单位，用下文的精确平方修正及末步条件。
4. 若 $9\ell=D$，只剩两侧 $A$ 均降为零，精确取 $B_+=1,\bar B_-=\omega=3,9$。这时 $\Delta b_6$ 也是单位。

### 4.1 确认 $L_4,L_2$ 的首项

在需要用末步的情形，均有
$$
              L_4/\theta\equiv4,\qquad L_2/\mu\equiv6 . \tag{6}
$$
若 $D\le10\ell$，这是因为 (2)、(3) 使局部开方对 $G$ 的影响为 $O(\delta,t^{10})=O(\delta)$，$H,\gamma$ 也至多这个量级。直接的 $x^6 M/3,x^4 M/2$ 两列即给 (6)。

若 $D>10\ell$ 且两侧 $\mathfrak d=0$，沿用 [精确平方修正](ORIGIN_TRIPLE169.md) 第 4.1 节：分出单根组成 $Y+\xi y+\zeta$，用 $Y^{13}N+\xi^{13}y^{13}N$ 作新参考式，保留 $H'=H-\xi^{13}$ 乘 $y^{13}N$。二重根修正 $r_\pm$ 的最低阶代表记为 $r$。新参考式高行和商为 $O(t^9 r,13)$，9 权首项在两侧分别有单位主元。重新比较 $F_{25},G_{13}$ 给
$$
 T=O(t^9r,H',\mu t^2,\delta),\qquad
 \gamma=O(t^9r,H',\delta).
$$
此处 $13h=z^{12}T$，而 $h^{26}N$ 仍是低六次。$\theta h=z^2T=o(t^9r,H',\delta)$。在 $G_{15},G_{14},G_{13},G_{11}$ 中取 $t^9r,H',\gamma,\delta$ 最低层，两个 9 权列和 $H_0,y^{13}$ 独立，故 $t^9r,H',\gamma=O(\delta)$。这即给 (6)。

### 4.2 末步仍要求 $n=o(t^3)$

此处 $\iota=0$，$\Delta b_6$ 为单位。大根不可能，因为 $j_2$ 在 $J_7=0$ 后有非零的六权首项 $t^6\Delta b_6$，而 $j_1=O(t^5)$。具体地，沿用 (5a) 的低六次分离，此时 $\widehat e=O(t^9,\lambda)$，因为 $H,\gamma=O(t^{10})$ 且 $13=o(\delta)$。由 $z^{13}\lambda=z^{10}\delta,\ 13h=\delta z^9h,\ D\ge9\ell$，两者均为 $o(zt^3)$。因此
$$
      e_2^\natural=o(zt^3),\quad e_3^\natural=c_0 n+o(zt^3),\quad
      e_1^\natural=c_0+o(zt^3).
$$
在 (6) 下，$z^{26}Q_i$ 至少有 $z^{26}\mu^2=z^{22}\delta^2$ 的精度。故大根将迫使 $j_2=o(t^6)$。

于是小根，$w_0=O(z^{26}L_4 L_2)=O(z^{23}\delta^2)$。写 $r_i=(e_i^\natural-w_0 j_i)/(e_1^\natural-w_0 j_1)$。分子、分母的共同单位在比值中抵消，故 $r_2=o(zt^3),\ r_3=n+o(zt^3)$。如 [较大尺度三重根第 3 节](ORIGIN_TRIPLE169.md)，
$$
      L_4 B_3-L_2 B_5=(2L_2-B_6L_4)((L_2/L_4)r_2-r_3).
$$
这里 $B_5=n/4+o(t^3)$，$B_3=O(n,p)+o(t^3)$，而 $p=-n+O(t^3)$。不需 $E>\ell$，因为 $L_4/L_2=O(z)$，从上式直接得到 $(-1/4+2)n=O(zn)+o(t^3)$。故 $n=o(t^3)$，排除了第 2、3 种情况。

## 5. 最后的两个比值

第 4 种情况有 $D=9\ell$，$n=o(t^3)$ 先给 $\Delta A=O(t)$，再由 (4) 得 $A_\pm=O(t)$。这时 $\mu$ 列进入 $F_{25}$ 只用 $n,h$，$\theta$ 列才需 $p=O(t^3)$。另由 (3)
$$
              H=o(t^{12}).
$$
确实，若 $T=O(\mu t^2)$ 且 $\nu(\mu t^2)<10\ell$，则 $h=O(z t^2)$，$13\nu h>12\ell$。若 $\nu T\ge10\ell$，则 $\nu h\ge10\ell-K=\ell+3E$，也足够。

令 $\sigma=t^3$。按 [较大尺度三重根第 5 节](ORIGIN_TRIPLE169.md) 所述，纯奇开方到 $\sigma^3$ 只有 $m_9$ 一列，记其系数为 $R$。这里允许把三次项中实际参数的所有高阶变化计入 $R$。用 $G_{15},G_{13},F_{25}$ 再比较一次，
$$
 \begin{aligned}
  R,\gamma &=O(t^{12},z^3T),\\
          T&=O(t^{12},R,\mu n,\theta p).
 \end{aligned}
$$
前式中 $H=o(t^{12})$，$\delta t^3$ 在 12 权。后一式中 $13h$ 与更高直接平移均可吸收。故
$$
               \theta h=z^2T=O(z^2t^{12},\delta n,\delta z p)=o(t^{12}).
$$
$G_{11}$ 中的 $\delta$ 列只用 $n,h$，因此也严格更高。$x^{10}M$ 等更高列另含 $z$ 和 $O(t^3,h)$。原 $Y^{13}N$ 与 $y^{26}N$ 的差在奇行中含 $13t^3=o(t^{12})$。于是仍可使用原文的 $G_{11}-(12/8)G_{15}$ 四次项，两个比值的剩余分别为 $1,4$，矛盾。至此低区间的三重根也排除。

## 6. 核验

设置 $\texttt{PYTHONPATH}$ 为 $\texttt{tmp/deps}$，在 MF-01 目录运行 [verify_axisinner169.py](verify_axisinner169.py) 和 [verify_axis169.py](verify_axis169.py)，分别核验第十权奇列、八权大根条件和最终的两个四次项。

