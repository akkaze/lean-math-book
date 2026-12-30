// 按函数值分层：第 i 层是 {cᵢ₋₁ < f ≤ cᵢ}，宽度是 μ(Aᵢ)，高度是 Δcᵢ，
// 各层面积相加就是简单函数的积分，层分得越细台阶越贴近曲线。
// 依赖 @preview/cetz:0.5.2（Typst 0.15.1 本地编译通过）。
// 选型：图形是「坐标轴 + 一条曲线 + 四块水平矩形 + 若干虚线层线」，矩形宽度由曲线
// 反解得到。cetz 的 rect / line 都按坐标定位，填充与虚线都能就地控制；fletcher 只能连
// 「框」，画不出水平条带；cetz-plot 适合数据折线与自动坐标轴，这里层线与标签都要手调，
// 反而绕远；tablex 只排格子。故用 cetz。
#import "@preview/cetz:0.5.2": canvas
#import "lib.typ": *

#show: fig.with(width: auto)

#set page(margin: (x: 8pt, top: 8pt, bottom: 10pt))

#canvas(length: 1pt, {
  import "@preview/cetz:0.5.2": draw
  import draw: *

  let ox = 32
  let oy = 26
  let w = 186
  let h = 84
  let lo = 0.08
  // 单调上升、逐渐变缓的曲线
  let f(t) = oy + h * (lo + (1 - lo) * (1 - calc.exp(-2.2 * t)))
  // 反解：曲线到达高度 y 时对应的横坐标比例
  let inv(y) = -calc.ln(1 - (y - oy - h * lo) / (h * (1 - lo))) / 2.2

  let axis = .7pt + muted
  let tip = (end: "stealth", scale: .5)
  let levels = (oy, oy + 24, oy + 42, oy + 60, oy + 74)
  let xs = levels.map(y => ox + w * inv(y))
  let labs = ($c_1$, $c_2$, $c_3$, $c_4$)

  // 各层：等高、不等宽，宽度到曲线在该高度的位置
  for i in range(1, 5) {
    rect((ox, levels.at(i - 1)), (xs.at(i), levels.at(i)),
      stroke: none, fill: if calc.odd(i) { f-blue } else { rgb("#dce8f4") })
  }
  // 层线
  for i in range(1, 5) {
    line((ox, levels.at(i)), (xs.at(i) + 2, levels.at(i)),
      stroke: (paint: c-blue, thickness: .6pt, dash: "densely-dashed"))
  }

  // 坐标轴
  line((ox - 12, oy), (ox + w + 14, oy), stroke: axis, mark: tip)
  line((ox, oy - 10), (ox, oy + h + 18), stroke: axis, mark: tip)
  content((ox + w + 12, oy + 7), text(size: 8pt, fill: muted, $x$))
  content((ox - 10, oy + h + 14), text(size: 8pt, fill: muted, $y$))

  // 曲线
  let pts = range(0, 61).map(i => {
    let t = i / 60
    (ox + w * t, f(t))
  })
  line(..pts, stroke: 1.05pt + c-amber)

  // 层高标注
  for i in range(1, 5) {
    content((ox - 4, levels.at(i)), text(size: 8pt, fill: c-blue,
      labs.at(i - 1)), anchor: "east")
  }

  // 第一层的宽度就是它的测度，标在轴下方
  line((ox, oy - 8), (xs.at(1), oy - 8),
    stroke: .7pt + c-blue,
    mark: (start: "stealth", end: "stealth", scale: .4))
  line((ox, oy - 11), (ox, oy - 5), stroke: .7pt + c-blue)
  line((xs.at(1), oy - 11), (xs.at(1), oy - 5), stroke: .7pt + c-blue)
  content(((ox + xs.at(1)) / 2, oy - 12), text(size: 8pt, fill: c-blue,
    $mu(A_1)$), anchor: "north")

  // 各层面积之和：写在最上层上方的空白处
  content((ox + w / 2, oy + 80), text(size: 8.4pt, fill: c-blue,
    $sum_i Delta c_i \, mu(A_i)$))

  // 曲线标签
  content((ox + w - 6, f(1) - 4), text(size: 8.6pt, fill: c-amber,
    $f$), anchor: "north-east")
})
