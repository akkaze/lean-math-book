// 商环把理想 I 压成一个点：R 里的 I 在 R/I 中变成零元。
// 依赖 @preview/fletcher:0.5.8（Typst 0.15.1 本地编译通过）。
// 选型：这张图只有两个「盒子 + 一条带标签的箭头」，盒子内部再嵌一个子区域，
// fletcher 的 node 内容可以是任意 Typst 盒子，嵌套直接写；cetz 0.5 的绘图 API
// 需要手工坐标且 ellipse 接口已变，cetz-plot 面向数据曲线，tablex 只排格子。
#import "@preview/fletcher:0.5.8": diagram, node, edge
#import "lib.typ": *

#show: fig.with(width: auto)

#set page(margin: (x: 8pt, top: 9pt, bottom: 10pt))

#let cap(body) = text(size: 7.8pt, fill: c-gray, body)
#let tag(body, fill, stroke) = box(
  inset: (x: 3pt, y: 1pt),
  fill: fill,
  stroke: .7pt + stroke,
  radius: 2pt,
  text(size: 9pt, body),
)

#let rbox = box(
  inset: 7pt,
  fill: f-blue,
  stroke: .9pt + c-blue,
  radius: 4pt,
  {
    align(center, text(size: 10pt, fill: c-blue, $R$))
    v(5pt)
    align(center, tag($I$, f-amber, c-amber))
    v(6pt)
    align(center, cap(t("阴影块是理想 I", "shaded block is the ideal I")))
  },
)

#let qbox = box(
  inset: 7pt,
  fill: f-purple,
  stroke: .9pt + c-purple,
  radius: 4pt,
  {
    align(center, text(size: 10pt, fill: c-purple, $R slash I$))
    v(5pt)
    align(center, circle(radius: 2.4pt, fill: c-purple))
    v(3pt)
    align(center, text(size: 8.6pt, fill: c-purple, $0$))
    v(4pt)
    align(center, cap(t("I 被压成一个点", "I collapses to one point")))
  },
)

#let qlab = t("商掉 I", "quotient by I")

#diagram(
  spacing: (86pt, 30pt),
  {
    node((0, 0), rbox)
    node((1, 0), qbox)
    edge((0, 0), (1, 0), "->", label: qlab)
  },
)
