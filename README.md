# 数学证明集

[English](README.en.md) · **[浏览证明目录](CONTENTS.md)**

这里收录我围绕 Left to Solve 等公开数学问题完成的 Lean 4 证明、归约、有限计算和反例形式化。每份 Lean 文件配有独立的中文、英文自然语言证明，两种语言均提供可直接阅读的 PDF 和可编辑的 LaTeX 源码。目录列出每篇实际证明的结论、原题及对应的提交版本。

| 内容 | 收录 | 证明范围 |
| --- | ---: | --- |
| 一般性结果 | 21 | A131617 的十进制数位定理、随机子图桥数立方根上界的反例，以及 Kourovka 20.51 算术子题的三个因子界。另有向内跳步的一阶矩界、图自子式模型延拓的充要条件及外切多面体的径向测度比较。另有交换核上的关系提升判据，及对 SixTower 两条关系的逐条排除。A397519 中，每个 $2^L-2$（$L\ge 1$）都在一个显式上界内出现。等秩满标记测试给出 $2(p-1)$ 的词长下界。皮莱方程的根基估计在差值可变时达到最优指数 $5/6$。 |
| 有限区间 | 3 | 两个各五十万指数的 Lean 证明，以及将逐项验证推进至一万亿的双程序计算。 |
| 有限博弈 | 2 | 蛇与猎人在 $7\times7$ 棋盘上最优对弈的终局长度为 38 条边。顶点着色博弈中，加入一种新颜色可以逆转部分着色局势。 |
| 条件归约 | 18 | A083557、A160433、A217157 的分支归约，以及 A389368 前 100 个起点到 12 条轨道的等价归约。Erdős 64 的混色邻域子题蕴含一般二分图情形，其中最小的两种图阶必含八圈。Jordan 区域的不可见点对满足递减极限，矩形切角族的唯一最优形状已确定。A370394 的部分证明覆盖三类中的两类。固定建议求逆的计数界与四边割上的完美匹配拼接各保留两项假设。埃尔德什偏差问题的一支可归约到有限值完全积性函数与回返的无限轨道两种情形。Erdős 86 归约给出两种提高超立方体面密度的方法。尼科洛夫猜想 A 的有限截断归约保留统一词长界。规则 782 的双格判据、博格丹诺夫递推的进位估计和 $(3/2)^m$ 的熵界各留下两个待证条件。伯努利和的熵凹性归约给出分层判据。凸多边形归约证明了有界链长证书的充要性。 |
| 既有结果的形式化 | 7 | 收录既有证明、五个已知反例，以及十阶射影平面权重 19 分支的 66 种构型检验。 |

### 十进制平方数与四区块染色

对任意 $A,B\ge 2$，$10^A+10^B+16$ 都不是平方数。这排除了数位和为 9 的平方数以 16 结尾的情形。[中文证明](preprints/zh/DecimalSixteen.pdf) · [原题](https://mathoverflow.net/questions/461569)

四区块染色中，$\mathrm{Prop}(2,2,2,n)$ 对每个正整数 $n$ 都不成立，$\mathrm{Prop}(3,3,3,3)$ 成立。无限情形等价于带统一上界的选面问题，仍未解决。[中文证明](preprints/zh/BlockDifferences.pdf) · [独立复核程序](computations/BlockDifferences/check.py) · [原题](https://mathoverflow.net/questions/293622)

### 七阶棋盘上的蛇与猎人

蛇从角点连出第一条边，可以保证终局至少有 38 条边。猎人从全部 84 种开局都能把终局限制在 38 条边以内。两份策略证书分别由 Lean 和 C++ 程序逐步复核。[中文证明](preprints/zh/A394517Seven.pdf) · [证书与复核命令](computations/A394517) · [OEIS A394517](https://oeis.org/A394517)

7×7 的证书已归档到个人 Left 分叉。Left to Solve 官方登记的同名题要求证明 6×6 的值为 31。[个人 Left 归档](https://github.com/mohui666/open-math-agents/tree/b5af328cbc4ae5a3d8365ac28c47c7aad99ba74a/research/oeis-a394517) · [官方 6×6 题面](https://lefttosolve.com/p/mo-244949) · [最优蛇长是否按棋盘面积增长（官方提案）](https://github.com/lefttosolve2/open-math-agents/pull/220488)

### 随机子图中的桥

对每条边独立保留一半，两个指定顶点之间的桥数期望可以超过顶点数立方根的任意常数倍。反例反复替换一个 108 个顶点、213 条边的图。两套独立的精确计数程序给出基础图的连通概率和导数，Lean 从这两个计数推出反例。[中文证明](preprints/zh/BridgeCubeRoot.pdf) · [原题](https://mathoverflow.net/questions/356093)

### 从 A131617 读起

对每个整数 $m\ge2$，$3^{10^m}$ 从右起第 $m+3$ 位都是 5（个位为第零位）。对自然密度为 1 的正整数 $u$，还可以找到只依赖于 $u$ 的偏移 $j$，使 $3^{u10^m}$ 的第 $m+j$ 位在所有充分大的 $m$ 上都是 5。对从周期倍数回退固定步数的指数，还能精确确定末尾数块中的连续 5。[负偏移公式](preprints/zh/A131617NegativeOffsets.pdf)

对每个大于 91 且十进制至多有两个非零位的指数 $k$，$3^k$ 都含有 5。任意 $0\le r\le91$ 加上一个十进制数位项也成立，只要所得指数大于 91。原题对任意指数的断言仍然开放。[稀疏指数证明](preprints/zh/A131617SparseExponents.pdf) · [有限证书复算](computations/A131617SparseExponents/verify.py)

大于 91 的指数只要至多有五个非零十进制位，三的相应次幂就含有 5。各数位可以相距任意远。三位结论经两套程序独立复算，四位结论的计算覆盖 977,713,722 个末端情形。另一方面，对于任意常数 $L$，有任意大的 $k$ 使 $3^k$ 的最低“指数位数加 $L$”位全都没有 5。五位扩展核查了 116,259,706,692 个有限终端。[三至五位指数证明](preprints/zh/A131617ThreeDigits.pdf) · [三位复算](computations/A131617ThreeDigits) · [四位复算](computations/A131617FourDigits) · [无 5 后缀证明](preprints/zh/A131617DeepSuffix.pdf)

任意连续 $N$ 个非负指数中，使三的幂缺少 5 的指数个数至多为 $C N^{0.938842}$，其中 $C$ 与区间起点无关。证明使用相邻两段十进制数字的同余关系和有限傅里叶变换。[统一区间上界](preprints/zh/A131617DecimalLift.pdf) · [有理数证书](computations/A131617DecimalLift/fourier_bound.py)

任一大于 91 的指数，只要由至多三段相同数字组成，三的相应次幂就含有 5。段数不限时，把任意正整数的每个数位各重复至少 28 次，所得指数也成立。[重复数位证明](preprints/zh/A131617SignedExponents.pdf) · [带符号整数证书](computations/A131617SignedExponents)

取任意连续 $N$ 个指数。在一段长度与 $\log N\log\log N$ 同阶的十进制数位中，5 的个数满足中心极限定理。固定多个不同位置时，数字渐近独立且均匀。[深层数位的证明](preprints/zh/A131617DigitFrequency.pdf)

逐项检查已从 500 亿推进至 一万亿。两套程序的每段数位计数完全一致，Lean 在 Windows 独立核查 500 个分段见证。[区间证明](preprints/zh/A131617IntervalCertificates.pdf) · [程序和数据](computations/A131617IntervalCertificates)

[中文版 PDF](preprints/zh/A131617MovingDigits.pdf) · [English PDF](preprints/en/A131617MovingDigits.pdf) · [Lean 证明](lean/Proofs/A131617MovingDigits.lean) · [OEIS A131617](https://oeis.org/A131617)

### 复核与编译

Lean 默认在 Windows 上运行。仓库锁定了 Lean 和 mathlib 版本。安装 elan、Python 3 和 curl 后，在仓库根目录用 PowerShell 执行以下命令。首次准备会下载上游题目声明和前置归约，并逐个校验 SHA-256。

```powershell
py -3 -X utf8 scripts/prepare.py
Push-Location lean
lake exe cache get
Pop-Location
py -3 -X utf8 scripts/check_proofs.py A394517Seven
py -3 -X utf8 computations/A394517/verify.py
```

在 macOS 或 Linux 上检查整个证明集可运行以下命令。

```sh
python3 scripts/prepare.py
(cd lean && lake exe cache get)
python3 scripts/check_proofs.py
```

只检查一篇时可用 `python3 scripts/check_proofs.py A131617MovingDigits`。脚本逐文件检查定理所依赖的公理，包括同名但位于不同文件的提交。上游题目模板内保留了开放命题的占位声明。检查会拒绝依赖 `sorryAx` 或超出 Lean 通常所用的 `propext`、`Classical.choice`、`Quot.sound` 的结果。

使用 Tectonic 重新排版并校验目录。可在排版命令后添加文件基名，单独生成该篇的两个版本。

```sh
python3 scripts/build_papers.py
python3 scripts/catalogue.py --check
```

### 来源与许可

仓库沿用 OpenAI 数学仓库将手稿、形式化证明与目录对应起来的组织方式。Lean 文件保留本账号提交时的内容。数学文稿在 Codex 协助下整理，已发表的论证与反例按各篇所列来源署名。[OpenAI 数学仓库](https://github.com/openai/math) · [Left to Solve](https://lefttosolve.com/)

归档的 Lean 代码沿用 Apache License 2.0。文稿注明了题目和先前解答的出处，取自上游的文字保留其原有许可。[Lean 代码许可](LICENSE) · [署名与许可范围](NOTICE)

任意连续 $N$ 个指数中，至多 $O(N^{0.934526})$ 个对应的幂完全避开 5。筛选约 $1.4\log_{10}N$ 个低位都没有 5 的幂后，其首位仍服从本福特分布。 在任意连续 $N$ 个余数中，至多有 $O(N^{0.934526})$ 个尚不能排除。其余每个余数无论加上什么最高位、把它放在多远处，都能保证三的相应次幂含有 5。 [中文证明](preprints/zh/A131617LeadingTrailing.pdf)

若去掉指数最高位后的余数不超过五十亿，任意首位位置都已验证。值不超过 99,999,999 的周期数字块可在任意补零宽度下重复；不全为 9 的块在末尾重复 30 次，还允许任意高位前缀。[重复块与首位的证明](preprints/zh/A131617PeriodicBlocks.pdf)
