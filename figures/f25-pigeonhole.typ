// 鸽巢原理示意：4 只鸽子飞进 3 个巢，必有一个巢落进两只。
// 依赖 @preview/fletcher:0.5.8（Typst 0.15.1 本地编译通过）。
// 选型：这张图要表达的是「多个输入汇到同一个输出」的映射结构——鸽子与巢是节点，
// 落巢是有方向的边，撞车就是两条边汇进同一个节点。fletcher 的 edge 会自动布线，
// 同一节点的多条入边也能自然错开；cetz 要手摆坐标才能让四条线互不重叠；
// tablex 只能排出格子，表达不了「汇入」这个关键动作。故选 fletcher。
#import "@preview/fletcher:0.5.8": diagram, node, edge
#import "lib.typ": *

#show: fig.with(width: 142pt)

#set page(margin: (x: 8pt, y: 10pt))

#let hdr(body) = text(size: 8.6pt, fill: muted, body)
#let pigeon(body) = box(
  stroke: .7pt + hair,
  fill: f-gray,
  radius: 8pt,
  inset: (x: 5pt, y: 1.5pt),
  text(size: 9pt, fill: c-gray, body),
)
#let hole(body, fill: white, stroke: hair) = box(
  stroke: .7pt + stroke,
  fill: fill,
  radius: 3pt,
  inset: (x: 7pt, y: 2pt),
  text(size: 9.2pt, body),
)

#align(center, stack(
  spacing: 8pt,
  align(center, diagram(
    spacing: (14pt, 7pt),
    node((0, 0), hdr(t("鸽子", "Pigeons"))),
    node((1, 0), hdr(t("巢", "Holes"))),

    node((0, 1), pigeon($p_1$)),
    node((1, 1), hole($A$)),

    node((0, 2), pigeon($p_2$)),
    node((1, 2), hole($B$)),

    node((0, 3), pigeon($p_3$)),
    node((1, 3), hole($C$, fill: f-amber, stroke: c-amber)),

    node((0, 4), pigeon($p_4$)),

    edge((0, 1), (1, 1), "->", stroke: .8pt + c-gray),
    edge((0, 2), (1, 2), "->", stroke: .8pt + c-gray),
    edge((0, 3), (1, 3), "->", stroke: .9pt + c-amber),
    edge((0, 4), (1, 3), "->", stroke: .9pt + c-amber),
  )),
  align(center, text(size: 9pt, fill: c-amber, t(
    [$4 = 3 + 1 > 3$：必有一巢落两只],
    [$4 = 3 + 1 > 3$: two in one hole],
  ))),
))
