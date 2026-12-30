// 开球与开集：一只 ε-球、球内一点自带的小球、边界点上必然出界的小球。
// 依赖 @preview/cetz:0.5.2（Typst 0.15.1 本地编译通过）。
// 选型：这是标准坐标几何——圆心、半径、两个特殊点与两只小圆都由坐标与半径直接算出，
// 还要在同一坐标系里画轴与刻度。cetz 的 draw 按坐标定位，圆与线都是一等对象，正合适；
// fletcher 的 node/edge 只能连「框」，画不出圆与圆的相切相交；cetz-plot 面向函数曲线与
// 数据点，这里没有函数图像；tablex 只排格子。故用 cetz。
#import "@preview/cetz:0.5.2": canvas
#import "lib.typ": *

#show: fig.with(width: auto)

#set page(margin: (x: 8pt, top: 8pt, bottom: 10pt))

#canvas(length: 1pt, {
  import "@preview/cetz:0.5.2": draw
  import draw: *

  let c = (86, 64)
  let r = 40
  let axis = .7pt + muted
  let tip = (end: "stealth", scale: .5)

  // 坐标轴
  line((10, 10), (184, 10), stroke: axis, mark: tip)
  line((22, 4), (22, 114), stroke: axis, mark: tip)
  content((182, 1), text(size: 8pt, fill: muted, $x$))
  content((26, 112), text(size: 8pt, fill: muted, $y$))

  // 开球 B(c, ε)
  circle(c, radius: r, stroke: 1pt + c-blue, fill: f-blue)

  // 球心与半径
  line(c, (c.at(0) + r, c.at(1)),
    stroke: (paint: c-blue, thickness: .8pt, dash: "densely-dashed"))
  circle(c, radius: 1.9, stroke: none, fill: c-blue)
  content((c.at(0) - 4, c.at(1) - 3), text(size: 8.4pt, fill: c-blue, $c$),
    anchor: "north-east")
  content((c.at(0) + 23, c.at(1) + 3), text(size: 8.4pt, fill: c-blue,
    $epsilon$), anchor: "south")

  // 球内一点：它自带的小球整只落在里面
  let p = (66, 76)
  circle(p, radius: 12, stroke: .8pt + c-green, fill: f-green)
  content(p, text(size: 8.4pt, fill: c-green, $p$))
  content((p.at(0) + 22, p.at(1) + 1), text(size: 8pt, fill: c-green,
    t("内部点", "interior")), anchor: "west")

  // 边界上一点：任何半径的小球都会探出球外
  let q = (c.at(0) + r * calc.cos(-55deg), c.at(1) + r * calc.sin(-55deg))
  circle(q, radius: 11, stroke: (paint: c-red, thickness: .9pt,
    dash: "densely-dashed"))
  content(q, text(size: 8.4pt, fill: c-red, $q$))
  content((q.at(0) + 14, q.at(1) + 1), text(size: 8pt, fill: c-red,
    t("边界点", "boundary")), anchor: "west")
})
