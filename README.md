# 用 Lean 重学数学

面向中文读者的 Lean 4 数学形式化入门教程。中文版为默认语言，每页右上角可切换到 [English](https://akkaze.github.io/lean-math-book/en/) 版本。

在线阅读：<https://akkaze.github.io/lean-math-book/>

## 这本书是什么

从「装好工具」讲到测度与微积分，共十三部分、二十四章。它不假设你会函数式编程，每章都围绕一个可以立刻在编辑器里验证的小目标展开：

| 部分 | 内容 | 章节 |
| --- | --- | --- |
| 第一部分 · Lean 基础 | 工具链、表达式、类型、定义、归纳与递归、信任与检查 | 1.1–1.4 |
| 第二部分 · 引言 | Mathlib、命题即类型、`sorry` | 2.1 |
| 第三部分 · 基础 | 计算与化简、重写与套用、结构与类型类、群 | 3.1–3.3 |
| 第四部分 · 逻辑 | 蕴含与全称、存在与否定、联结词、序列收敛 | 4.1–4.4 |
| 第五部分 · 集合与函数 | 集合运算、函数与像、等势 | 5.1–5.2 |
| 第六部分 · 初等数论 | 整除、gcd、素数、同余与强归纳 | 6.1 |
| 第七部分 · 离散数学 | 组合计数、图论、有限结构 | 7.1 |
| 第八部分 · 类型类层级 | 类型类继承、实例推导、结构式层级 | 8.1 |
| 第九部分 · 抽象代数 | 群与子群、同态与核、环与理想、域与域扩张 | 9.1–9.2 |
| 第十部分 · 线性代数 | 向量空间、线性映射、矩阵与基 | 10.1 |
| 第十一部分 · 拓扑 | 度量空间与开集、连续映射与紧性 | 11.1 |
| 第十二部分 · 微积分 | 导数与微分、积分与基本定理、级数与一致收敛 | 12.1–12.2 |
| 第十三部分 · 测度 | 测度空间、可测函数与积分 | 13.1 |

各部分的正文与插图均已成稿。

## 本地构建

需要 Python 3.10+、[Typst](https://typst.app) 0.15 与网络（MathJax 走 CDN）。

```bash
pip install -r requirements.txt
bash scripts/build.sh
```

`scripts/build.sh` 会做两件事：把 `figures/*.typ` 编译成中英两套 SVG 放进 `docs/{zh,en}/assets/figures/`，然后调用 `mkdocs build` 生成 `site/`。

**生成的 SVG 已提交到仓库**，GitHub Actions 只运行 `mkdocs build`。这样做是因为插图依赖 Noto Serif CJK SC 等系统字体，CI 镜像上没有这些字体，重新生成会丢字。因此修改插图后，请在本机重跑 `scripts/build.sh`，并把生成的 SVG 一起提交。

只预览站点（不改插图时）：

```bash
mkdocs serve
```

## 目录结构

```text
docs/
  zh/                 中文页面（默认语言，构建到站点根路径）
    assets/figures/    中文插图（已提交，改动后重跑构建脚本）
  en/                 英文页面（构建到 /en/）
    assets/figures/    英文插图（已提交，改动后重跑构建脚本）
  assets/             样式与脚本（两种语言共用）
figures/              Typst 插图源文件（共享 lib.typ）
scripts/build.sh      插图 + 站点构建
mkdocs.yml            站点配置（导航、双语、主题）
.github/workflows/    GitHub Pages 自动部署
```

## 修改内容

- 正文：编辑 `docs/zh/**/*.md` 与对应的 `docs/en/**/*.md`，两者路径、文件名、代码块必须一一对应。
- 插图：编辑 `figures/fNN-*.typ`，用 `#let t(zh, en)` 同时写两种语言的图内文字，然后重跑 `scripts/build.sh`。
- 导航：`mkdocs.yml` 的 `nav` 与 `nav_translations` 需要同步修改。

## 许可与致谢

本书改编自 Jeremy Avigad 与 Patrick Massot 的 *Mathematics in Lean*（Apache-2.0），并参考了 [Lean 中文社区译本](https://github.com/Lean-zh/math-in-lean-zh)。改编声明见 [NOTICE](NOTICE)，详细致谢见站点中的[致谢与许可](https://akkaze.github.io/lean-math-book/acknowledgements.html)。

- 改编自 *Mathematics in Lean* 的部分：Apache-2.0
- 新增正文与插图：CC BY 4.0
- 代码示例：Apache-2.0
