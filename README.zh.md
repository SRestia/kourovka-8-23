# Kourovka 8.23 · Kovács 的直积二面体截群问题：反例

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24828141.svg)](https://doi.org/10.5281/zenodo.24828141)

> **项目难度 · v1　58/120 · 3-high**　沿用原评，未纳入[本轮 v2 重评](https://github.com/SRestia/ai-for-math-research/blob/main/docs/scoring-v2.md)。

**Kovács 的问题在任意群情形下答案为否。** 可以显式构造两个二生成无限可解群 $A,B$，使得 $A\times B$ 的某个子群满射到 18 阶二面体群 $D_{18}$，而 $A$ 和 $B$ 各自都没有能满射到 $D_{18}$ 的子群。这里的“截群”指一个子群的商。[原题，第 28 页](https://arxiv.org/pdf/1401.0300v51#page=28) · [Lean 原题定理](proof/KovacsFinal.lean)

[中文完整证明](docs/proof.zh.md) · [英文论文 PDF](paper/kovacs-8-23.pdf) · [LaTeX 源码](paper/kovacs-8-23.tex) · 预印本：[doi:10.5281/zenodo.24828141](https://doi.org/10.5281/zenodo.24828141) · [English](README.md)

## 构造的关键

两个因子都使用有限支撑的三元域向量、整数移位和一个模 9 坐标。在直积中，取向量和移位都相同的元素对，便得到一个子群。这对子群元素相乘时，两个模 9 坐标会加上相同的修正项，坐标相减就消去了修正项。这个差给出旋转，共同的单位移位给出反射，两者生成整个 $D_{18}$。

单个因子中存在两种障碍。在 $A$ 里，移位为零的元素都满足三次方为单位元。在 $B$ 里，假如某个子群满射到 $D_{18}$，满射就必须在一个三阶子群上单射。但稀疏交替型能在这个三阶子群中产生非平凡交换子，而该交换子的两个输入都会映为旋转。旋转彼此交换，遂得矛盾。移位引理覆盖所有非零有限支撑向量和每个正步长。[全称移位引理](proof/KovacsForm.lean) · [逐因子排除](proof/KovacsExclude.lean)

Vasil’ev 与 Skresanov 此前证明，若两个因子都局部有限，答案为肯定。本例中每个因子都含有无限阶移位。仓库还收录一份以双曲群逐次取商为工具、独立得到否定答案的几何证明。[局部有限定理](https://arxiv.org/abs/1609.08322) · [几何证明](docs/geometric-construction.md)

## 复算

从仓库根目录执行

```sh
lake exe cache get
lake build
lake env python3 tools/verify.py --properties
```

验证器会在空目录中从源码重建，检查“子群满射”和“子群的正规商同构”两种原题表述，再核查这两个具体因子的生成元、无限性和可解性。公理审计仅列出 `propext`、`Classical.choice`、`Quot.sound`。Windows 可将 `python3` 替换为 `python`。[构建说明](BUILD.md) · [单文件证明](standalone/README.md) · [独立复核](verification/README.md)

问题由 L. G. Kovács 提出。SRestia 发布本次构造和 AI 辅助的 Lean 形式化。仓库分别记录了显式构造、另一条独立论证、形式化和审读的归属。[归属与审读](verification/provenance-and-review.md) · [发布前检索](verification/literature-check.md)

从[首个公开提交](https://github.com/SRestia/kourovka-8-23/commit/a377c752679692f2a2a435f3fdda443b74305200)分别克隆到 Windows 和 Linux 后，两端均从空的本题构建目录编译通过，完成原题及公理核查、算术复算、单文件逐字节重建与直接编译。两次复算均复用了固定版本的公共依赖缓存。[Windows 记录](verification/public-clone-windows.txt) · [Linux 记录](verification/public-clone-linux.txt)

## 本项目中的难度评级

### v1 原始评级与分档

第三、四层仍沿用 v1。本题没有 [v2 评分卡](https://github.com/SRestia/ai-for-math-research/blob/main/catalog/scores-v2.md)。

在我们的项目中，这道题评为 **58/120，第 3-high 层**。

**评分方法。** 分数评的是题目本身的难度，按题目被解决之前的状态估计，不因后来出现的新工具（包括我们自己的方法）或我们解题的快慢而降低；属主观估计，误差约 ±10。由一个 AI 模型提出分数，另一家厂商的模型质疑并调整。尺子从 1 到 120，分六层，每层 20 分，再按三分位分为 low、medium、high；千禧年难题级在 120。大致每升一层，所需投入增加一个数量级。已解决的名题按其解决之前的难度放置。校准点：Elizalde 猜想 6.2 ≈ 52，Chen–Lin 问题 6.2 ≈ 58。

| 层 | 分数 | 大致投入 | 参照 |
| --- | --- | --- | --- |
| 1 | 1–20 | 课程习题 | — |
| 2 | 21–40 | 竞赛高手几小时到几天 | 奥数难题 |
| 3（low / medium / high） | 41–47 / 48–53 / 54–60 | 强博士生或专家几周到几个月 | 论文末尾的问题；问题栏与 Kourovka 类问题 |
| 4（low / medium / high） | 61–67 / 68–73 / 74–80 | 专家几个月到几年，或大规模计算 | R(4,5) = 25；不存在 10 阶射影平面 |
| 5（low / medium / high） | 81–87 / 88–93 / 94–100 | 开放几十年，顶尖团队突破 | 敏感度猜想；四色定理；素数间隔有界 |
| 6（low / medium / high） | 101–107 / 108–113 / 114–120 | 半个世纪到上百年的中心问题，直至千禧年难题 | Mordell 猜想；费马大定理；庞加莱猜想 |
