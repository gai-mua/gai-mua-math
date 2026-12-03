# M5 前期研究：两件武器（2026-11-23，审阅稿）

所有材料只读；本目录只存下载件与分析笔记。

## 1. Hexagon 2611.00789v1（sign-only 证明 Deligne 界）

- **材料**：`hexagon-2611.00789/`，含 PDF、TeX 源与摘要页；`montpellier-archive/deligne_sign_only/`，含整轮运行的论文 `HODGE_SIGN.tex`、检查记录与 README。均为 CC0。
- **性质**：
  - 证明由 GPT-6 Astra 写出，Claude Opus 5.5、Claude Fable 5.2 检查；**无人类检查，没有形式化**。
  - 定理是 Deligne 已有的（Weil I 1.6；Weil II 3.3.1 的绝对值部分）。新的是证明路线，按 Alpöge note 脚注 3 展开。
- **证明五步**：
  1. HS-01：正重数的幂和若被 Bⁿ 控制，则每个特征值 ≤ B。
  2. 余项恒等式：(−1)^{D−1}R = Tr(H^d_c(U)^{⊗k}) + Tr(K)，K 为 Gysin 核。这里用到 Artin 消没、对偶、generic weak Lefschetz、Künneth。
  3. 超曲面 Y：路径双线性型加上一般的线性项；Katz ACT 附录 A.5 给出不含权的弱 Lefschetz。
  4. Parseval：路径特征和，|R| ≤ (BC)^k Q^{k(w+d)/2+d/2+1}。
  5. 张量幂取 k → ∞；再用超平面归纳与对偶得到其余次数与纯性。
- **对 M5 最关键的是 HODGE_SIGN 第 I 部分的负结论**：
  - SG-01：迹公式里的符号（Grothendieck 群中的正重数）**不是**相交形式的符号。分裂二次曲面 Q^{2r} 的迹符号恒为 +，而 ζ² 的符号随 r 交替；三次曲线的消没部分上是交错形式。
  - SG-03：正性路线真正需要的是对应代数上的正对合 †，且 τ(ab†) 正定；有效余项给不出它。矩阵 J 是反模型。
  - SG-04：椭圆曲线的幂上 Hodge 标准猜想成立（除子生成，加 Milne 关于 Lefschetz 类的结果）。
  - 结论：sign-only 方法得到纯性，**不推出新的 Hodge 标准猜想**。Cote 44 Theorem 5 的高余维公式有显式反例。
- **对引擎**：
  - 两个可形式化的新骨架：有效模的张量放大（HS-01/02），正对合（SG-03）。
  - 一条带证据的 no-go：用迹符号替身去填正形式角色，类型不匹配。路线保活，只剪掉这个替身。

## 2. RH 原件（Alpöge，17,549,402 行 Lean）

- 声明索引 `RH/analysis/index.sqlite`，共 1,057,364 个声明。按目录：
  - AbelianVarietyTheory 455k、AutomorphicArithmetic 91k、LocalToGlobal 73k、AutomorphicSpectrum 69k；
  - WeilBound 55k，其中 PadicHodgeComparison 4.8k、HodgeTatePoints 2.4k、ThetaLifts、SiegelWeil；
  - HeightsAndTheta 38k、PeriodIntegrals 33k、EtaleCohomology 10k（含 `LateralTheory.EWeil`：Artin 消没的各步、Gysin 序列、纯性、Leray）。
- **三类声明**：
  - (i) 文献作为假设：`Published.*` 1,667 个，`*Statement` 定义 5,556 个，例如 `hodgeIndex_of_intersection` 以 Moriwaki 的陈述为前提；
  - (ii) 无条件的实质定理，例如复射影簇上有限平展对应的全纯 Lefschetz 不动点公式、Künneth 杯积单射、原始分解；
  - (iii) 带存在性前提的定理，例如 Gysin 取 `∃ T, IsTraceFam T`。
- **用作武器库的前提**：
  - 先做精确的信任闭包：每条定理挂在哪些文献前提上。
  - 原件没有许可证，只能研读与引用，不能复制进我们的代码；要用的部分在 GaiMua 中重证，或作为 E10 文献输入带源定位进入。
  - 我们没有构建原件，也没有对它运行 `#print axioms`。
- **与两座主峰直接相关、待深挖的目录**：
  - PadicHodgeComparison、HodgeTatePoints：Ancona 路线的 p 进局部数据；
  - 极化、Rosati（含 `Published.RosatiTracePosSt`）、de Rham 极化形式；
  - Kunneth、Lefschetz 不动点、原始分解；
  - θ 对应与 Siegel–Weil：特殊闭链是新对应的来源；
  - Arakelov 与 Hodge 指标（Moriwaki）；
  - `EWeil` 平展形式体系：sign-only 证明的输入。
