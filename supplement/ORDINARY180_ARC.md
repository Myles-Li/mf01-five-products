# 180 分在参数 2 处没有从开集逼近边界的曲线

2026 年 12 月 15 日。等特征 13 的局部论证，未外审或形式化。[共同参数](ORDINARY27_PROJECTION.md) 取 $\rho=d+b^2$，$k=1,z=1$。下文的 $a,b,c,d,e$ 在 $Q$ 中按降次编号，因子内另用大写字母。这里 $13$ 恒为零，不取 $\nu(13)=1$。

**命题。** 取完备离散赋值环，剩余域为特征 13 的代数闭域，分式域特征 13。假设 $Q,g$ 的系数均整，$eg\ne0$，满足六个高行和末步射影二次式的共根条件。若 $\bar\rho=2$，则 $\bar e\bar g\ne0$。

末步公共根可以在有限扩张中取齐次坐标，缩放到至少一项为单位后再降模。以下只用其在剩余点成立。所有首层比较均可先完备化。

## 1. $\bar e\ne0,\bar g=0$

由 [同值排除](FINITE27_EQUAL.md) 的 $k=1$ 部分，仅用高六式即有 $\bar P$ 为平方。记 $Y=x-1$，则 $\bar Q=Y D^2$，其中 $D=x^2+A x+B$。此时
$$
 \bar\rho=(A^2+2B-2A)^2+B^2-2AB .
$$
令 $F=J_7$ 在 $\bar P=(x^6Y^8D)^2$ 处的值。把 $F$ 分别与 $\bar\rho-2$ 及 $B(1+A+B)$ 对 $B$ 取消元结式，二式互素。因此 $D$ 与两端均互素。

在赋值环中可写 $Q=(Y+\epsilon)\widehat D^2+R$，其中 $\deg R<2$，$\epsilon,R$ 为小量，$\widehat D$ 降为 $D$。线性化时先模 $D$ 确定 $R$，再除 $D$ 并代 $x=1$ 确定 $\epsilon$，故可逆。取参考平方根 $x^6 Y(Y+\epsilon)^7\widehat D$。它的平方与 $x^{12}Y^{15}(Y+\epsilon)\widehat D^2$ 的差恰为 $\epsilon^{13}x^{12}Y^2(Y+\epsilon)\widehat D^2$。

比较 $g,R$ 的两个系数及 $\epsilon^{13}$ 的最早层，其中 $g\ne0$。对输入扰动取负的模 $S_*=x^6Y^8D$ 余式，就得到平方误差 $G$ 的线性化。余式前的四个方向可以取
$$
 Y^{26}-1,\qquad x^6Y^8,\qquad x^7Y^8,\qquad x^{12}Y^3D^2.
$$
中间两列是因为乘 $x^6Y^7$ 在模 $D$ 时可逆。将余式代入 [五行](FINITE27_SQUARE.md#2-首部的五行与末步) 后，取所有四阶子式，各自与 $F$ 对 $B$ 取结式，最大公因式为 1。因此四列独立，矛盾。

## 2. $\bar e=0$ 的共同形状

令 $X=2x-1,T=X+1$，用 $2^{32}$ 乘原输出。分解
$$
 M+\lambda/T=(X-1)^2\,2^5Q(T/2)/T+64g,\qquad \gamma=-128g .
$$
则 $\lambda=128e\ne0$，$\bar\lambda=0$，并有
$$
 P=(X^{26}-1)(M+\lambda/T)+\gamma(X^{13}+1),\qquad
 M+\lambda/T+\gamma/2=O((X-1)^2). \tag{1}
$$
后一式表示在 $X=1$ 处有二重零。这里保留了原输出的左端值零，故常数项和 [平移常数的写法](FINITE27_REGULAR.md) 相差 $3\gamma/2$。二者对所有使用的高次系数一致。

由 [FROB13](FROB13.md) 的三族定理，$\bar\gamma=0$，特别是 $\bar g=0$。且 $\bar M$ 在 1 至少二重。若为偶式，则 $-1$ 也至少二重，已包含于下列两类。还原坐标时
$$
 \bar Q(x)=\frac{x}{16}\left.\frac{\bar M(X)}{(X-1)^2}\right|_{X=2x-1}.
$$

## 3. $\bar M=D^2$

写 $D=X^3+A X^2+B X+C$，$C=-1-A-B$。直接计算第 9 式为
$$
 (A+3)(A^2+10A+2B+2)(A^2+11A+9B+10)(A+7B+8)^2 .
$$
四条曲线依次以 $(A,B)=(-3,s),(s,-(s^2+10s+2)/2),(2s-1,s^2-2s),(s-2,1-2s)$ 参数化。取 $U=(A-1)/2,V=(-A-C)/4$，则 $\bar\rho=(U^2+2V)^2+V^2$。在每条曲线上 $\bar\rho-2$ 与 $C$ 互素。

写 $S=X^{13}\widehat D+W$，$\deg W\le12$，$\widehat D$ 降为 $D$。记 $I=(\gamma,\lambda)$。从 13 至 25 次系数解 $W$，因为乘 $2D$ 模 $X^{13}$ 可逆，
$$
 W=\gamma/(2\widehat D)+O(\lambda,\gamma^2)\pmod {X^{13}},\qquad
 M-\widehat D^2=O(I).
$$
后式来自 26 至 32 次系数。若 $D'(1)\ne0$，必有 $\gamma=O(\lambda)$。否则 $\lambda=o(\gamma)$，由 (1) 的一次条件得 $\widehat D(1)=O(\gamma)$，故 $S(1)^2=o(\gamma)$。取 $G$ 的 0 至 12 次项得 $G=M-\gamma+o(\gamma)$，再由 (1) 得 $G(1)+P(1)=\gamma/2+o(\gamma)$，矛盾。

取 $G$ 的 7 至 12 次系数，在 $(\lambda,\gamma^2)$ 最早层，仅有两个可能方向
$$
 R=T^{12},\qquad Z=C^{26}/D^2\bmod X^{13}.
$$
这是因为低项中的 $W^2$ 在该层只留下 $\gamma^2/(4D^2)$，而 $-(X^{26}-1)/T$ 的低项正是 $R$。若 $D'(1)\ne0$，只会出现 $R$。对这两列取第 21、25 式的线性行，记 $r$ 为 $R$ 列的两项公因式，$h$ 为二阶行列式。四条曲线上的直接计算均给出
$$
 \gcd(\bar\rho-2,C\,r\,\gcd(h,3+2A+B))=1.
$$
故单列与双列两种情形均矛盾，重根不例外。

## 4. $\bar M=(X^2+t)D_2^2$

这里只需 $t\ne0$。$X^2+t$ 在 1 至多一重，所以 $D_2=X^2+A X-1-A$。设 $F=J_7$，$V=(1+t)/4$，$\bar\rho=(V-A+A^2/4)^2+VA^2/4$。下一段的消元同时保证
$$
 t(t+1)(t+(A+1)^2)\ne0 .
$$
另有 $F(-2,t)=4t^4$，故 $A\ne-2$。

按 [有限图的二次分解](FINITE27_REGULAR.md#5-二次因子乘平方r1) 写
$$
 M=(X^2+uX+\widehat t)\widehat D_2^2+R_0+R_1 X.
$$
因子互素，$u,R_0,R_1$ 是小量。由 (1) 的一次条件得 $\widehat D_2(1)=O(R_0,R_1,\lambda)$，所以常数条件在最早层给 $R_0+R_1+\gamma/2+\lambda/2=0$。用 $(X^2+uX+\widehat t)^7\widehat D_2$ 作参考平方根，取 $R_0,R_1,\gamma,-u^{13},\lambda$ 的最早层。五行矩阵的输入列是
$$
 X^{26},\ X^{27},\ X^{13},\ X^{13}\bar M,\ (X^{26}-1)/T ,
$$
先模 $(X^2+t)^7D_2$ 取余。再添常数行 $(1,1,1/2,0,1/2)$。必须有五列线性相关，因为 $\lambda\ne0$。

记 $\mathcal H$ 为这六行的全部五阶子式，$C_*=t(t+1)(t+(A+1)^2)$。对 $t$ 取结式。
- $A\ne0$ 时 $\operatorname{Res}(F,\bar\rho-2)$ 与 $\operatorname{Res}(F,C_*)\gcd_{H\in\mathcal H}\operatorname{Res}(F,H)$ 的公因式只含 $A$ 的幂。
- $A=0$ 时先专门化，$\bar\rho-2$ 与 $t(t+1)\gcd_{H\in\mathcal H}H$ 互素。

这既排除了退化位置，也排除了列相关。至此命题得证。

## 5. 复算

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B verify_ordinary180_arc.py
~~~

[符号程序](verify_ordinary180_arc.py) 使用原有余式与长除函数，重算本篇所需的公因式和子式。这里仅证明特殊参数下的边界不可逼近。
