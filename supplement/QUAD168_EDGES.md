# 168，有限且两端值不同，向低次端递推与二次商的两条边界

2026 年 12 月 15 日。承接 [一次及零商](LINEAR168.md)。本地计算机辅助证明稿，在特征 13 任意扩域上成立。下文前一节对二次与四次商都成立。与旧 [三档投影](ORDINARY27_HIGHJ.md) 的差别在于，把递推延续到多项式末尾，用缺失的一项定出原来未定的第七项。

## 1. 任意末步商

沿用 $u=d_0^{13},\ \gamma=d_0^{12}A(d_0),\ v=A(0)$，三者均非零。$d_0$ 是端点距离。$W,H,C,R$ 按 [一次商第 2 节](LINEAR168.md) 定义，$W,H$ 常数均为 1，$W_7=v$。$R=y^{13}G(1/y)/\gamma$ 无常数项，次数至多 13。由
$$
 HC=(6W-yW')(1-R)-WyR'
$$
对任意序列 $Z$ 置
$$
 D_i(Z)=(6-i)W_i-[y^i]HC-\sum_{k=0}^{7}(6+i-2k)W_k Z_{i-k},
$$
越界项为零，于是 $D_i(R)=0$。以实际的 $R_1,\ldots,R_6$ 为初值，取 $Y_7=0$，依次用 $D_i(Y)=0$ 解出 $Y_i,\ 8\le i\le13$，因为自身系数为 $7-i$。$Y$ 只保留到 13 次。

令 $t=R_7$。直接求导可知给 $Z$ 加任意倍的 $y^7W$ 不改变 $D_i$，因为多出的项是 $-13y^7W^2=0$。于是
$$
 R=Y+t y^7 W-vt y^{14}.
$$
这是精确等式，最后一项由 $R$ 的次数决定。在第 14 行得
$$
 \Psi=-D_{14}(Y)/7=vt ,
 \qquad D_i(Y)+(34-i)W_{i-14}\Psi=0,\quad15\le i\le20 .
$$
所有 6 行权重仅 15 至 20。[实现](recurrence168.py) 不必先求 $t$ 再清分母。

令 $\widehat B=y^8B(1/y),\ \beta=B_7/2,\ M=y^4L(1/y)/\gamma,\ k=E_8/\gamma$。对多项式 $U$ 记 $p(U)=(U_7,U_8,U_{10}-\beta U_9)$，系数在本式按 $y$ 次数计。则
$$
 A_* = p(Y-y\widehat B(M+ky^4)),\qquad V=p(y^7W)=(1,W_1,W_3-\beta W_2).
$$
由 [正规形](NORMAL_FORM.md) 的长除有
$$
 E_*=\pi(E)/\gamma=A_*+tV,\qquad vE_*=vA_*+\Psi V .
$$
因此 $vE_*$ 的三个坐标权仅为 14、15、17。令 $\bar T_i=T_i-V_i T_1,\ i=2,3$，则 $\bar E_{*,i}=\bar A_{*,i}$。这里列向量从 1 编号。

## 2. 二次商的约束

设 $a=h_1,b=h_2,c=h_3,d=h_4,f=h_5$，$h_i=[y^i]H$。由上篇已知 $L$ 至少二次，本节假设恰为二次，故 $s=R_3\ne0$。置 $r=R_4$，则 $R_1=R_2=0$，$\beta=a/4$ 且
$$
 L/\gamma=s x^2+(r-as/2)x,\qquad Q_*=\pi(L^2)/\gamma^2=(0,0,q),\qquad q=s(2r-5as/4).
$$
将 $H^2\equiv W\bmod y^{13}$ 代入微分式并除以 $H$，对 $i\le6$ 得
$$
 C_i=2(3-i)h_i+\sum_{j=3}^i(7+2i-3j)R_jh_{i-j}.
$$
$C_5=0$ 确定 $m=R_5=2f-4sb-5ra/2$。$[y^6]R/\widehat B=0$（即先除再取系数）确定 $l=R_6$。$C_6=0$ 给出 $h_6=(10sc+7rb+4ma+l)/6$。由 $[y^7]W^5 C=0$ 唯一确定 $h_7$，因为其系数是 $10C_0=8\bmod13$。上述步骤与 [一次商](LINEAR168.md) 相同，保留了 $s$ 项。

写 $j=\pi(J)$。投影满足射影二次式共根条件，包含 $w=0,\infty$。若 $q=0$，则 $r=5as/8$，可用 [特征零约去公共因子的结式](agent_gate/FINITE168.md) 式 (1)。那里 $q'_1=2\gamma s$，$q'_2=\gamma(2r-as/2)$，比为 $3a/8$。故必须
$$
 [j,E_*]=0\quad\text{或}\quad E_{*,2}-(3a/8)E_{*,1}=0, \tag{1}
$$
方括号表示前两行的二阶行列式。这里没有对降模后可能为零的 $w$ 作除法。

若 $q\ne0$，射影根不能是 $w=0$。令 $\lambda=\gamma/(2w)$，包括 $w=\infty$ 时的 $\lambda=0$，则 $j-2\lambda E_*+\lambda^2 Q_*=0$。前两行要求 $[j,E_*]=0$。用第一节的消元，令 $x=\bar A_{*,2},y'=\bar A_{*,3},u'=\bar j_2,v'=\bar j_3$。由 $u'=2\lambda x$ 和 $v'-2\lambda y'+q\lambda^2=0$ 必有
$$
                 4x^2 v'-4xy'u'+q(u')^2=0. \tag{2}
$$
这一步不除 $x$，亦不要求 $j$ 非零。

## 3. 三个单位矛盾

按 $(a,b,c,s,d,r,f,u,\gamma)$、权 $(1,2,3,3,4,4,5,13,19)$，由 $W=H^2\bmod y^8$ 重建 $P^\vee=W(1-u y^{13})-\gamma y^{19}$。从 $P^\vee$ 逐项开根两次，令 $G^\vee=H^2-P^\vee$。基础输入为

- 第 9 式 $J_7=0$，以及 $G^\vee_{17},\ldots,G^\vee_{25}$ 依次为 $0,0,0,0,0,\gamma s,\gamma r,\gamma m,\gamma l$。
- 第 1 节递推得到的 15 至 20 权六式。
- 下表附加条件。实际把 (1) 中的 $E_*$ 换成 $v E_*$，且 $v\ne0$。最大权 38，仅约掉 $s,\gamma$，两者均已知非零。

| 输入名 | 附加式 | 顺序 | 推出 |
|---|---|---|---|
| flat | $2r-5as/4=0$，(1) 后项 | $s,s,\gamma$ | $\gamma^2=0$ |
| both0 | $2r-5as/4=0$，(1) 前项 | $s,s,\gamma$ | $\gamma^2=0$ |
| rank | $a=0$，(1) 前项，(2) | $s,\gamma,s,\gamma$ | $\gamma=0$ |

故 **二次商必须有 $q\ne0,\ h_1\ne0$**，且可按权规范 $h_1=1$。这还没有排除一般二次商。以上三支均未使用 $u$ 和 $\gamma$ 的最终端点联系。

## 4. 复算

以 [输入构造](quadratic168.py)、[余式递推](recurrence168.py) 和 [附加条件的 g 模式](quad168_test.py) 构造输入，使用 [一次商](LINEAR168.md) 同一个分层消元器。这里不导出替换规则。见 [入口](verify_quad168_edges.py) 与 [记录](quad168_edges.log)。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
cl.exe /nologo /O2 /std:c++17 /arch:AVX2 /EHsc /DFROBENIUS /DLOWER_WEIGHT /DORDINARY_UNITS /DUNIT_LINEAR168 /DTARGET_LIMIT=32 /Fe:tmp\uvg168.exe /Fo:tmp\uvg168.obj border_rank.cpp
python -B verify_quad168_edges.py
~~~

更正。第 1 节补项为 $(34-i)W_{i-14}\Psi$，因为 $6+i-2(i-14)=34-i$。早稿将其误写为 $20-i$。本篇与后续二次商排除实际使用的 [递推程序](recurrence168.py) 均直接计算 $6+i-2(i-14)$，不受此处排版错误影响。第 14 项 $34-14=20=7$ 在模 13 下与求 $\Psi$ 的分母一致。第七项的恢复也可参见较早的 [180 分五次必要式](ORDINARY180_QUINTIC.md) 第 2 节，此处进一步利用到第 20 项。

