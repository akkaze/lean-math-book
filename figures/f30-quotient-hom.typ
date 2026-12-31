// 第一同构定理的四个对象与四条映射：G 经 φ 到 H，商掉核之后与像同构。
// 依赖 @preview/fletcher:0.5.8（Typst 0.15.1 本地编译通过）。
// 选型：这是典型的「对象 + 有向边 + 边标签」交换图，节点与标签只有数学符号，
// 没有坐标轴或函数曲线。fletcher 的 node/edge 正好表达这种结构，标签位置由布局
// 自动安排；cetz 要手算坐标与箭头，cetz-plot 面向数据曲线，tablex 只排格子。
#import "@preview/fletcher:0.5.8": diagram, node, edge
#import "lib.typ": *

#show: fig.with(width: auto)

#set page(margin: (x: 8pt, top: 6pt, bottom: 10pt))

#let obj(body, fill: white, stroke: navy) = box(
  inset: (x: 8pt, y: 4pt),
  fill: fill,
  stroke: .8pt + stroke,
  radius: 3pt,
  text(size: 10pt, body),
)

#let phi = $phi$
#let pi = $pi$
#let iso = $tilde.eq$
#let iota = $iota$

#diagram(
  spacing: (86pt, 44pt),
  {
    node((0, 0), obj($G$, fill: f-blue, stroke: c-blue))
    node((2, 0), obj($H$, fill: f-green, stroke: c-green))
    node((0, 1), obj($G slash ker phi$, fill: f-amber, stroke: c-amber))
    node((2, 1), obj($"im" phi$, fill: f-purple, stroke: c-purple))

    edge((0, 0), (2, 0), "->", phi)
    edge((0, 0), (0, 1), "->", pi)
    edge((0, 1), (2, 1), "->", iso)
    edge((2, 1), (2, 0), "->", iota)
  },
)
