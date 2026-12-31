// 线性映射的核与像：V 中被压成零的那块是核，W 中被取到的那块是像。
// 依赖 @preview/fletcher:0.5.8（Typst 0.15.1 本地编译通过）。
// 选型：两个盒子、盒内嵌一块区域、一条带标签箭头，fletcher 的 node 可直接放
// 任意 Typst 盒子，嵌套写法最省事；cetz 要手工算坐标，cetz-plot 面向数据曲线。
#import "@preview/fletcher:0.5.8": diagram, node, edge
#import "lib.typ": *

#show: fig.with(width: auto)

#set page(margin: (x: 8pt, top: 8pt, bottom: 10pt))

#let tag(body, fill, stroke) = box(
  inset: (x: 4pt, y: 1.5pt),
  fill: fill,
  stroke: .7pt + stroke,
  radius: 2pt,
  text(size: 8.8pt, body),
)

#let vbox = box(
  inset: 7pt,
  fill: f-blue,
  stroke: .9pt + c-blue,
  radius: 4pt,
  {
    align(center, text(size: 9.6pt, fill: c-blue, $V$))
    v(5pt)
    align(center, tag($ker T$, f-amber, c-amber))
    v(5pt)
    align(center, text(size: 7.6pt, fill: c-gray,
      t("压成零的部分", "collapses to zero")))
  },
)

#let wbox = box(
  inset: 7pt,
  fill: f-green,
  stroke: .9pt + c-green,
  radius: 4pt,
  {
    align(center, text(size: 9.6pt, fill: c-green, $W$))
    v(5pt)
    align(center, tag($"im" T$, f-purple, c-purple))
    v(5pt)
    align(center, text(size: 7.6pt, fill: c-gray,
      t("被取到的部分", "actually reached")))
  },
)

#diagram(
  spacing: (84pt, 28pt),
  {
    node((0, 0), vbox)
    node((1, 0), wbox)
    edge((0, 0), (1, 0), "->", label: $T$)
  },
)
