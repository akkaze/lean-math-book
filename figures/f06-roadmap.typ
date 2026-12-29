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
    part(t("第一部分 · Lean 基础", "Part I · Lean Basics"), t("工具链、表达式、类型、定义、证明骨架", "toolchain, expressions, types, definitions, proofs"), f-blue, c-blue),
    part(t("第二部分 · 引言", "Part II · Introduction"), t("把纸面数学翻译成 Lean 命题", "translating paper mathematics into Lean"), f-green, c-green),
    part(t("第三部分 · 基础", "Part III · Basics"), t("计算、重写、套用定理、代数结构", "calculation, rewriting, applying theorems"), f-amber, c-amber),
    part(t("第四部分 · 逻辑", "Part IV · Logic"), t("蕴含、全称、存在、否定、联结词、收敛", "implication, quantifiers, negation, connectives"), f-purple, c-purple),
  )

  #v(7pt)
  #small(t(
    [建议顺序：先打通第一部分，再按第二、三、四部分走完一遍。],
    [Suggested order: finish Part I, then work through Parts II–IV.],
  ))
]
