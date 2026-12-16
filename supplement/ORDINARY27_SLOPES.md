# 末步三行的两个斜率和消去最高项

2026 年 12 月 15 日。沿用 [五列判据](ORDINARY27_FIVE.md) 和 [恢复公式](ORDINARY27_RECOVER.md)。以下用 $a,b,c_3,d_4$ 记 $W_1,W_2,W_3,W_4$，$c=C_1/2$，$Z=z^2$。把 $r$ 保留成一次变量，下面把两条末步行中的 $r$ 系数化简到与三档无关的形式。

## 1. 直接从卷积提取斜率

写 $Y_0,Y_1$ 为恢复公式的 $A,B_*$，使得
$$
 R=Y_0+rY_1+\sigma y^7 W\bmod y^{19}.
$$
$Y_0$ 逐项被 $Z$ 整除。令 $s_l^{(i)}=[y^l]Y_i/C$，以及
$$
 O^{(i)}=Y_i-C\sum_{l=0}^5s_l^{(i)}y^l,\qquad m_0=c_3-cb.
$$
记 $u_i=O^{(i)}_8-aO^{(i)}_7,\ v_i=O^{(i)}_{10}-cO^{(i)}_9-m_0 O^{(i)}_7$。由于前六项之商已包含 $E_8$ 贡献，且 $\sigma$ 方向是 $(1,a,m_0)$，有
$$
 f=\eta_2-a\eta_1=u_0+r u_1,\qquad
 \eta_3-m_0\eta_1=v_0+r v_1 .
$$
令 $D_6=s_6^{(1)},D_7=[y^7]W^5(6y+a y^2)$。记高行 $F_9=J_7$，定义
$$
 \Theta=10a^3+3ab+2c_3,\quad
 P_4=9a^4+a^2b+2ac_3+11b^2+9d_4,\quad
 \chi=2a^2+11b.
$$
下列等式在九个独立的 $W_1,\ldots,W_9$ 中成立，缺项取零。计算时先取
$$
 Y_1=W\sum_{0\le l\le10,\ l\ne7}
 \frac{[y^l]W^5(6y+a y^2)}{7-l}y^l\pmod {y^{11}},
 \qquad F_9=-2[y^9]W^{1/4}.
$$
代回上式按次幂卷积，得
$$
\begin{aligned}
 u_1&=(2a^2-b)D_6+11aD_7+\Theta P_4,\\
 v_1-\chi u_1&=8F_9+(2a^4+a^2 b+7ac_3+2b^2+d_4)D_6
 +(3a^3+6ab+8c_3)D_7\\
 &\quad +(11a^2+9b)W_7+8a W_8+11W_9.
\end{aligned}
$$
[符号检查](verify_ordinary27_slopes.py) 以原始卷积独立算出等式两边，运行 python -B verify_ordinary27_slopes.py 即可核对。

## 2. 三行适用的精确形式

记五列判据中的 $d=p-c^2=11a^2+5b,\ L_*=\chi-d$。由同一展开有
$$
 M=m_0+2\Theta,\quad N=D_6+L_*\Theta.
$$
由于 $r D_i=-K_i$，$K_6,K_7$ 及 $W_7,W_8,W_9$ 均含 $Z$，且 $F_9=0$，由上式可写成
$$
 A=ZA_*,\quad U=-2\Theta r+ZB_*,\quad
 f=\Theta P_4r+Z F_*,\quad
 h_0=-2\Theta e_0+L_*f+Z H_*,\quad Nr=L_*\Theta r-ZK_*.
$$
这里 $e_0=\eta_1$，$K_*=K_6/Z$，$B_*=(s_4^{(0)}-(a-c)s_3^{(0)})/Z$。$F_*,H_*$ 用第 1 节两行分别将 $rD_i$ 换成 $-K_i$，删去 $8rF_9$ 后将含 $Z$ 的各项整体除以 $Z$。每处先用高行等式替换，再逐项整除，故均为多项式。$B_*$ 仅在本节表示该新量。

例如以 $G_i$ 记五列判据的前三行作用于 $(w,1,u,v,u^2)$。令 $b_*=m+2\Theta j_0+L_* n/2,\ \lambda=3L_*P_4/2$，则
$$
 G_3+2\Theta G_1+(L_*/2)G_2=b_* w-\lambda\Theta r+
 Z\left[-H_*-\tfrac32 L_*F_*+(-K_*+2\Theta A_*+L_*B_*/2)u+Uv\right].
$$
特别是系数 $\Theta r u$ 完全消去。对 (2) 的第七行加 $2\Theta$ 倍第五行、$L_*/2$ 倍第六行，再减 $\lambda$ 倍第二行，所得行作用于同一向量，结果是
$$
 (b_*+\lambda\Theta P_4)r-\lambda n w+
 Z\left[-A_*n+\lambda F_*+(-2H_*-3L_* F_*-\lambda B_*)u+2f v+
 (-2K_*+4\Theta A_*+L_*B_*)u^2\right].
$$
两式同时消掉 $w$ 后，余下不显含 $Z$ 的部分为
$$
 r\left[b_*(b_*+\lambda\Theta P_4)-\lambda^2\Theta n\right].
$$
该项一般不恒为零。这个计算提供了继续按 $z$ 降权时应当先处理的系数。由于实际图中 $z$ 可逆，单靠出现 $Z$ 的因子不能作排除。
