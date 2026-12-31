// 归纳类型的三副面孔：造值、递归定义、归纳证明，共用「分支数等于构造子数」。
// 依赖 @preview/fletcher:0.5.8（Typst 0.15.1 本地编译通过）。
// 选型：一个入口盒、三个并列盒、底部一条共同规则，属于节点 + 有向边的结构图，
// fletcher 的 node/edge 直接表达；cetz 要手算五个盒子的坐标，cetz-plot 面向数据曲线。
#import "@preview/fletcher:0.5.8": diagram, node, edge
#import "lib.typ": *

#show: fig.with(width: 430pt)

#set page(margin: (x: 8pt, top: 8pt, bottom: 10pt))

#let code(s) = text(size: 8.2pt, fill: c-gray, raw(s))

#let card(body, fill, stroke) = box(
  inset: (x: 8pt, y: 6pt),
  fill: fill,
  stroke: .9pt + stroke,
  radius: 4pt,
  body,
)

#let top = card({
  align(center, text(size: 9.4pt, fill: c-blue, t("归纳类型", "Inductive type")))
  v(3pt)
  align(center, code("inductive Nat"))
  v(3pt)
  align(center, text(size: 7.8pt, fill: c-gray,
    t("zero 与 succ 两个构造子", "two constructors, zero and succ")))
}, f-blue, c-blue)

#let make = card({
  align(center, text(size: 9pt, fill: c-green, t("造值", "Build values")))
  v(3pt)
  align(center, code("zero, succ zero, ..."))
}, f-green, c-green)

#let defn = card({
  align(center, text(size: 9pt, fill: c-amber, t("递归定义", "Define by recursion")))
  v(3pt)
  align(center, code("match n with"))
}, f-amber, c-amber)

#let proof = card({
  align(center, text(size: 9pt, fill: c-purple, t("归纳证明", "Prove by induction")))
  v(3pt)
  align(center, code("induction n"))
}, f-purple, c-purple)

#let rule = box(
  inset: (x: 8pt, y: 5pt),
  fill: f-gray,
  stroke: .7pt + c-gray,
  radius: 3pt,
  text(size: 8pt, fill: c-gray, {
    t("共同规则：分支数等于构造子数", "Common rule: one branch per constructor")
    linebreak()
    t("False 零支，自动闭合", "False has no branch, so it closes itself")
  }),
)

#diagram(
  spacing: (18pt, 26pt),
  {
    node((1, 0), top)
    node((0, 1), make)
    node((1, 1), defn)
    node((2, 1), proof)
    node((1, 2), rule)
    edge((1, 0), (0, 1), "->")
    edge((1, 0), (1, 1), "->")
    edge((1, 0), (2, 1), "->")
    edge((0, 1), (1, 2), "->")
    edge((1, 1), (1, 2), "->")
    edge((2, 1), (1, 2), "->")
  },
)
