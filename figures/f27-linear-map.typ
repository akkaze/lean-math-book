// 线性映射的几何：单位方格在剪切矩阵 A = [[1,1],[0,1]] 下变成平行四边形，
// e₁ 留在原处，e₂ 被带到 (1,1)。
// 依赖 @preview/cetz:0.5.2（Typst 0.15.1 本地编译通过）。
// 选型：这是一张纯坐标图形——方格顶点、平行四边形顶点、两个基向量的去向都由 A 直接
// 算出坐标，还要在同一个坐标系里画轴、刻度、虚线与箭头。cetz 的 draw 按坐标定位，
// 正好；fletcher 的 node/edge 只能连「框」，表达不了同一坐标系里的几何对象；
// tablex 只排格子；cetz-plot 面向函数曲线与数据点，这里没有曲线可画，故不用。
#import "@preview/cetz:0.5.2": canvas
#import "lib.typ": *

#show: fig.with(width: 214pt)

#set page(margin: (x: 8pt, top: 9pt, bottom: 11pt))

#let s = 62

#align(center, stack(
  spacing: 4pt,
  canvas(length: 1pt, {
    import "@preview/cetz:0.5.2": draw
    import draw: *

    let P(x, y) = (x * s, y * s)
    let axis = .7pt + muted
    let tip = (end: "stealth", scale: .55)

    // 坐标轴与刻度（只留刻线，数字由向量标签给出）
    line(P(0, 0), P(2.3, 0), stroke: axis, mark: tip)
    line(P(0, 0), P(0, 1.24), stroke: axis, mark: tip)
    for k in (1, 2) {
      line((P(k, 0).at(0), 0), (P(k, 0).at(0), -2.6), stroke: axis)
    }
    line((0, P(0, 1).at(1)), (-2.6, P(0, 1).at(1)), stroke: axis)

    // 方格的像：平行四边形
    line(P(0, 0), P(1, 0), P(2, 1), P(1, 1), close: true,
      stroke: 1pt + c-blue, fill: f-blue)

    // 单位方格（原像）
    line(P(0, 1), P(1, 1), P(1, 0),
      stroke: (paint: c-gray, thickness: .9pt, dash: "densely-dashed"))

    // e₁ 的去向：原地不动
    line(P(0, 0), P(1, 0), stroke: 1.5pt + c-gray,
      mark: (end: "stealth", scale: .5))
    content((P(1, 0).at(0), -4),
      text(size: 8.8pt, fill: c-gray, $e_1 = A e_1$), anchor: "north")

    // e₂ 的去向：(1,1)
    line(P(0, 0), P(0, 1), stroke: 1.5pt + c-gray,
      mark: (end: "stealth", scale: .5))
    content((P(0, 1).at(0) - 4, P(0, 1).at(1)),
      text(size: 8.8pt, fill: c-gray, $e_2$), anchor: "east")

    line(P(0, 0), P(1, 1), stroke: 1.5pt + c-blue,
      mark: (end: "stealth", scale: .5))
    content((P(1, 1).at(0) - 3, P(1, 1).at(1) + 3),
      text(size: 8.8pt, fill: c-blue, $A e_2 = (1, 1)$),
      anchor: "south-east")
  }),
  small(t(
    [灰虚线是单位方格，蓝框是它的像：$A = mat(1, 1; 0, 1)$ 让 $e_2$ 斜到 $(1, 1)$，$e_1$ 留在原处。],
    [Dashed grey is the unit square, blue is its image: $A = mat(1, 1; 0, 1)$ tilts $e_2$ to $(1, 1)$ and leaves $e_1$ in place.],
  )),
))
