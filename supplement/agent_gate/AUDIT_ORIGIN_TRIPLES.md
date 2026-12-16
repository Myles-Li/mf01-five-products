# 原点放大后两个三重根的投影精度复查

2026 年 12 月 15 日。核对[低区间](../agent_cross/ORIGIN_TRIPLE_LOW169.md)第 3 至 5 节及与[较大尺度](../agent_cross/ORIGIN_TRIPLE169.md)的接口。沿用共用坐标的 $Z,z,\gamma,\lambda,\delta$，始终保留独立的 $\gamma$。

## 1. 已补正的低六次项

平移后 $M_h=N+26h y^5$，$N_6=1,N_5=0,N_3=n$。用 $Y=y^2-1$。从 $y^{26}N=Y^{13}N+N+13C(Y)N$ 和 $(y-h)^{26}M_h$ 的末项分出
$$
 N+(h^{26}-z^{-13})M_h .
$$
此式次数至多 6，对 $S,B,j,L,Q$ 没有影响，因 $G=S^2-P$，对 $e^\natural$ 贡献恰为
$$
 c_0(1,0,n)+(1-z^{13}h^{26})(0,26h,0),\qquad
 c_0=1-z^{13}(1+h^{26}).
$$
其余贡献记 $z^{13}\widehat e$。原低区间第 3.1、4.2 节的逐坐标估计略去了 $-z^{13}$，已同步补入原文。尤其单由式 (5) 无法得到 $13E>8\ell$。例如取尺度 $\ell=1/10,\iota=0,E=1/156,K=12/13,\nu h=1/13$ 即满足该组尺度关系，但 $13E=1/12$。这只是估计测试，不代表存在解。

* 第 3.1 节有 $K>9\ell$，且 $H,\gamma,T=O(t^{10}I)$。故 $\widehat e_1=O(t^9),\widehat e_{2,3}=O(t^9I)$，$13h=z^{12}T$。用 $n=O(t^2I)$ 和 $c_0$ 为单位，在 $e_2^\natural/e_1^\natural,e_3^\natural/e_1^\natural$ 中分别得 $0,n$ 加 $o(t^8I)$。小根下 $L_1=o(t^{10}I)$ 与单位列冲突。大根下取 $j_2,j_3-nj_1$，八权补证可直接接入。$F-U$ 先给 $ab-cd=O(t^2 I)$，七权项因而晚于八权。
* 第 4.1 节，精确平方修正只需高于 6 次的系数。附加的 $\xi^{13}y^{13}N$ 与 $H'=H-\xi^{13}$ 是重分组，未动上述低次分离。修正后 $z^2\mu t^2=\delta t^2$，四个独立列仍足以给 $t^9r,H',\gamma=O(\delta)$。于是 $L_4\sim4\theta,\ L_2\sim6\mu$，$L_1=O(\mu)$。第 4.2 节可回用未修正的 $H$。由 $\widehat e=O(t^9,\lambda)$ 得 $e^\natural=c_0(1,0,n)+o(zt^3)$。小根还满足 $w_0=O(z^{23}\delta^2)$，所以 $r_2=o(zt^3),r_3=n+o(zt^3)$。乘 $L_2/L_4=O(1/z)$ 后仍够用，推出 $n=o(t^3)$。
* 较大尺度第 3 节只用 $e^\natural_3/e^\natural_1=n+O(z^{10})$ 及 $e^\natural_2=O(13h,z^{10})$。这里 $z^{13}\widehat e=O(z^{13},z^{13}\lambda)=O(z^{10})$，$c_0-1=O(z^{13})$ 且 $E>3\ell$。即使 $\lambda$ 非整也不改变结论。

## 2. 最后一层

第 5 节有 $D=9\ell$。先由 $T$ 的两种界得 $H=o(t^{12})$。当 $\nu T<10\ell$ 时可取 $h=O(zt^2)$，否则 $\nu h\ge\ell+3E$。在 $G_{15},G_{13}$ 中保留共同的第三次奇列系数 $R$ 及 $\gamma$，有 $R,\gamma=O(t^{12},z^3T)$。$F_{25}$ 中 $\mu$ 的奇修正仅取 $n,h$，$\theta$ 列才需 $p$。解回得 $z^2T=O(z^2t^{12},\delta n,\delta zp)=o(t^{12})$。于是 $\delta h=z^3T$ 也严格更晚。较大尺度有更强的 $E>3\ell$，同样成立。独立取 $G_{11}-(12/8)G_{15}$ 消去 $m_9$，两个系数为 1、4。未发现其他影响这组排除的缺口。

[短复算](audit_origin_triples.py) 使用[前次独立核验](audit_infty_triple.py)的开根函数，从 MF-01 目录运行，见[日志](audit_origin_triples.log)。

~~~powershell
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B agent_gate/audit_origin_triples.py
~~~
