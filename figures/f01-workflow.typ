#import "lib.typ": *

#show: fig.with(width: 470pt)

#let box3(title, body, fill, stroke) = card(
  [#head(title)\ #small(body)],
  fill: fill, stroke: stroke, width: 120pt,
)

#align(center)[
  #diagram(
    spacing: (36pt, 24pt),
    node((0, 0), box3(t("① 编辑", "① Edit"), t("在 .lean 文件里写定义与定理", "write definitions and theorems"), f-blue, c-blue)),
    node((1, 0), box3(t("② 检查", "② Check"), t("保存时 Lean 逐条检查", "Lean checks each command on save"), f-amber, c-amber)),
    node((2, 0), box3(t("③ 反馈", "③ Feedback"), t("目标状态、报错与警告", "goals, errors, warnings"), f-green, c-green)),
    edge((0, 0), (1, 0), "->", label: small(t("保存", "save"))),
    edge((1, 0), (2, 0), "->", label: small(t("消息", "message"))),
  )

  #v(6pt)
  #small(t("循环：改到没有红波浪线为止。", "Repeat until nothing is underlined in red."))
]
