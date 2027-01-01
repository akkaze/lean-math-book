// 全书路线图：十二个部分分成四组，第一、二部分打底，第三至七部分铺数学，
// 第八至十二部分进入代数与分析。
// 依赖 @preview/fletcher:0.5.8（Typst 0.15.1 本地编译通过）。
// 选型：四块并列卡片加一条底部提示，属于 2×2 网格而非节点图，
// 直接用 grid 排版比 fletcher 的 node/edge 更稳，也更好控制留白。
#import "lib.typ": *

#show: fig.with(width: 430pt)

#let part(title, items, fill, stroke) = card(
  [#head(title)\ #v(2pt) #small(items)],
  fill: fill, stroke: stroke, width: 100%,
)

#align(center)[
  #grid(
    columns: (1fr, 1fr),
    column-gutter: 12pt,
    row-gutter: 10pt,
    part(t("第一部分 · Lean 基础（1.1–1.5）", "Part I · Lean Basics (1.1–1.5)"),
      t("工具链、类型、命题即类型、归纳与递归、信任与检查",
        "toolchain, types, propositions as types, induction, trust"),
      f-blue, c-blue),
    part(t("第二部分 · 证明技术（2.1–2.3）", "Part II · Proof Techniques (2.1–2.3)"),
      t("计算与化简、重写与套用、结构与类型类",
        "computation, rewriting, structures and type classes"),
      f-green, c-green),
    part(t("第三至七部分（3.1–7.1）", "Parts III–VII (3.1–7.1)"),
      t("逻辑、集合与函数、初等数论、离散数学、类型类层级",
        "logic, sets and functions, number theory, discrete math, hierarchies"),
      f-amber, c-amber),
    part(t("第八至十二部分（8.1–12.1）", "Parts VIII–XII (8.1–12.1)"),
      t("抽象代数、线性代数、拓扑、微积分、测度",
        "abstract algebra, linear algebra, topology, calculus, measure"),
      f-purple, c-purple),
  )

  #v(7pt)
  #small(t(
    [建议顺序：先用第一、二部分打底，再按第三至七部分走一遍数学，最后进入第八至十二部分。],
    [Suggested order: build the base with Parts I–II, work through Parts III–VII, then move on to Parts VIII–XII.],
  ))
]
