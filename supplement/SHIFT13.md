# 分层证明中的移位与储存

本地复算说明，2026 年 12 月 15 日。[border_rank.cpp](border_rank.cpp) 以权重分层。每一层选取部分单项式作为坐标列，在已知等式的线性推论下将其他单项式表示成坐标列的线性组合。背景见 [分层消元](ODD28.md#7-全局秩的复算) 和 [整行降权](ORDINARY27_LINEAR.md#3-代数闭域中的矛盾)。以下选项只在特征 13 的新复算中使用。所有断言必须保留。

## 1. 同层利用已经降权的关系

取 $z$ 权重为 1，且只考察 $z\ne0$ 的图。在权重 $d$ 的矩阵中，$z$ 幂较高的列排在较前。对已化成三角形的某个主元行 $F$，如果其最后一列的 $z$ 幂为 $j$，那么它的每一项至少含 $z^j$。每当变量 $v_i$ 的权重 $d_i\le j$，立即加入同层关系
$$
 v_i F/z^{d_i}=0 .
$$
程序检查实际的非零项能够约掉这些幂。每个待乘的单项式 $m/z^{d_i}$ 在更低一层是保留列，因为 $m$ 在当前消元开始前为保留列，故其任何严格因子都在之前的层保留。因此乘以一个变量后的列一定已在当前层的边界内。仍可用通常的行加法消元。

这是 SHIFT_Z 的全部数学操作，只在按 $z$ 排列时启用。只作一次逆序扫描，即使未使用所有可能的关系，已取得的等式仍然有效。当首列 $z^d$ 成为主元时，该行只能是非零倍的 $z^d$，直接与 $z\ne0$ 矛盾。若本轮没有得出矛盾，仍用 [lower_weight.hpp](lower_weight.hpp) 对已知关系作下一轮的降权。

## 2. 何时可以释放行

在下一层计算 $m$ 时，若 $m/v_i$ 在前层已可规约，则指标 $i$ 可用。若 $m/(v_i v_j)$ 已可规约，就把两个指标 $i,j$ 连边。程序对每个连通分量只选序号最小的指标来做乘法。少使用一条推论只影响能否找到证明。这一规则的正确性仅要求实际使用的每条推论成立。

设 $n$ 是已规约的一个单项式，$n/v_j$ 也已规约。计算任意 $m=n v_i$ 且 $i>j$ 时，$m/v_j=(n/v_j)v_i$ 必定是已规约的或没有保留坐标的单项式。否则它的直接因子 $n/v_j$ 应为保留列。故 $i,j$ 都可用且相连，指标 $i$ 不会成为其分量的代表。由于变量权重按序号不减，算完权 $\deg n+\deg v_j$ 后，就不再需要用 $n$ 的具体规约行乘以任何变量。EARLY_RELEASE 仍保留单项式的类别标记，并在读取每一行时检查其尚未释放。

## 3. 其余储存选项

- PACK_13 只压缩已经消元完成并通过当前层检查的行。系数逐个核验在 0 到 12 之间，两个存入一个字节，缺位用零补齐。后续读取拆回每个系数，并检查非零坐标下标。
- SHIFT_LIMIT 可限制每层移位加入的行数，达到上限即跳过其余移位。若已发现首列为主元，也可以直接进入约除检验。

一次试验中同时尝试只存指定输入涉及的非边界行、把等式单项压入位域。在 170 分第二轮触发缺行断言。不能假定这些行在更低层所需的前驱都已存储，所以撤掉了这两项试验，未据该次运行作任何排除。现所有输入权重范围内的单项式均可直接查表，读入时再检查每个输入项有相应记录。

## 4. 编译

在项目中已配置的 MSVC 开发环境下运行。

~~~powershell
cl /nologo /O2 /EHsc /std:c++17 /arch:AVX2 /DFROBENIUS /DLOWER_WEIGHT /DTARGET_LIMIT=32 /DPACK_13 /DEARLY_RELEASE /DSHIFT_Z /Fetmp\shift13.exe /Fotmp\shift13.obj border_rank.cpp
cl /nologo /O2 /EHsc /std:c++17 /arch:AVX2 /DFROBENIUS /DLOWER_WEIGHT /DTARGET_LIMIT=32 /DPACK_13 /DEARLY_RELEASE /DSHIFT_Z /DSHIFT_LIMIT=4800 /Fetmp\limit13.exe /Fotmp\limit13.obj border_rank.cpp
~~~

TARGET_LIMIT 限制下一轮保留的降权式的最高权。储存上限只会使部分行舍弃或程序提前退出，任何未检出矛盾的运行均不能作排除依据。

## 5. 高权输入的前驱与压缩检查

2026 年 12 月 15 日。为复算 [180 分的第四步余式](ORDINARY180_J6.md) 和 [两次线性消元](ORDINARY180_PIVOT.md)，增设两个选项。前面的不带这些选项的实现仍保留。

**DOWNWARD。** 在 $d>25$ 时，先对本轮所有输入项、所有需要检查的非零单项式取全部单项式因子。程序按权从高到低，逐层把每个有非零指数的变量去掉一次，将所得项登记到相应的低层，所以该集合对取因子封闭。在 25 权及以下保留全部项。计算当前层时，除通常的边界项外，这个集合里的项也一定建立规约行。因此读取输入项、检查 $z,e,g$ 的单项式及回溯相应的前驱时都有记录。这解决了早期只存直接查询项而没有保证前驱齐全的问题。任何实际读取的已规约行仍逐次检查标记和释放状态。

**INLINE_PACK。** 把系数压缩提前到写入规约行时，在 $0\le c<13$ 的断言之后将偶数编号的项存到字节低四位、奇数编号的项存到高四位。读到奇数长度末尾时补位必须为零。解包时先取相邻字节和右移四位的字节交错排列，再各自取低四位，得到相同的系数次序。普通主元行仍逐字节存，高层 Lift 和本层规约两种读取均按存储的格式处理。READ_POINT 的一列检查只涉及单个系数，其余位必须为零。

~~~powershell
cl /nologo /O2 /EHsc /std:c++17 /arch:AVX2 /DFROBENIUS /DLOWER_WEIGHT /DTARGET_LIMIT=38 /DPACK_13 /DEARLY_RELEASE /DSHIFT_Z /DSHIFT_LIMIT=4800 /DREAD_POINT /DINLINE_PACK /DDOWNWARD /Fetmp\down13.exe /Fotmp\down13.obj border_rank.cpp
cl /nologo /O2 /EHsc /std:c++17 /arch:AVX2 /DFROBENIUS /DLOWER_WEIGHT /DTARGET_LIMIT=38 /DPACK_13 /DEARLY_RELEASE /DSHIFT_Z /DSHIFT_LIMIT=4800 /DREAD_POINT /DDOWNWARD /Fetmp\downcross13.exe /Fotmp\downcross13.obj border_rank.cpp
~~~

两个版本只在本层规约的存储与算术路径上不同。它们共用降权、分层和前驱选择逻辑，不能互相独立证明这些逻辑的正确性。

## 6. 读出所需单项式与两列检查

[独立审读](agent_gate/AUDIT_SHIFT13.md) 发现单列检查在权 $d>25$ 时还需要 $z^{d-W_i}x_i$。现已在向低权传播前登记这些项。遗漏会触发缺项断言，未将中断作为证明。高于权 25 的双列尝试也遇到过缺项，现只在权 12 且保留两列时输出，两列试算重新运行。先列出基列指数，再依次读取 $z^{12}$、六个变量及 21 个二次单项式的齐次化规约。读出后的具体论证见 [权三子式](agent_cross/D3.md)。

~~~powershell
cl /nologo /O2 /EHsc /std:c++17 /arch:AVX2 /DFROBENIUS /DLOWER_WEIGHT /DTARGET_LIMIT=38 /DPACK_13 /DEARLY_RELEASE /DSHIFT_Z /DSHIFT_LIMIT=4800 /DREAD_POINT /DINLINE_PACK /DDOWNWARD /DREAD_PAIR /Fetmp\pair13.exe /Fotmp\pair13.obj border_rank.cpp
$env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path
python -B audit_read_column.py
~~~

[回归脚本](audit_read_column.py) 验证三个版本在权 26 均能读出全 1 点。早期特例不要关掉断言重跑。
