// 一个小图的度数与握手引理：度数和等于边数的两倍，奇度点成对出现。
// 依赖 @preview/cetz:0.5.2（Typst 0.15.1 本地编译通过）。
// 选型：五个顶点、六条边、每个顶点旁标度数，属于「圆 + 直线 + 文字」的坐标几何，
// cetz 的 circle/line/content 最直接；fletcher 的节点自动布局会把五边形压成链状，
// 想要的正五边形排布反而要手写坐标，不如直接用 cetz。
#import "@preview/cetz:0.5.2"
#import "lib.typ": *

#show: fig.with(width: 250pt)

#set page(margin: (x: 8pt, top: 8pt, bottom: 10pt))

#let pts = (
  (0, 1),
  (0.951, 0.309),
  (0.588, -0.809),
  (-0.588, -0.809),
  (-0.951, 0.309),
)

#let deg = (3, 2, 3, 2, 2)

#cetz.canvas({
  import cetz.draw: *

  // 边：外圈五条加一条对角线
  let edges = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2))
  for (a, b) in edges {
    line(pts.at(a), pts.at(b), stroke: .8pt + c-gray)
  }

  // 顶点与度数
  for (i, p) in pts.enumerate() {
    circle(p, radius: .16, fill: f-blue, stroke: .9pt + c-blue)
    content(p, text(size: 8.4pt, fill: c-blue, $v_#(i + 1)$))
    let out = (rel: (0, -0.42), to: p)
    content(out, text(size: 8pt, fill: c-amber, $#deg.at(i)$))
  }

  // 握手引理
  content((0, -1.55), text(size: 8.2pt, fill: c-gray,
    t("度数和 3+2+3+2+2 = 12，边数 6；奇度点 2 个", "degrees 3+2+3+2+2 = 12, edges 6; two odd vertices")))
})
