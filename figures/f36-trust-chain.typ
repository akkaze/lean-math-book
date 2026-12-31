// 信任链：证明项交给内核检查，公理是允许的额外假设，结论只在「检查通过」时成立。
// 依赖 @preview/fletcher:0.5.8（Typst 0.15.1 本地编译通过）。
// 选型：三四个盒子加带向边，fletcher 的 node/edge 直接表达；cetz 要手算坐标，
// cetz-plot 面向数据曲线，tablex 只排格子。
#import "@preview/fletcher:0.5.8": diagram, node, edge
#import "lib.typ": *

#show: fig.with(width: 460pt)

#set page(margin: (x: 8pt, top: 8pt, bottom: 10pt))

#let code(s) = text(size: 8.2pt, fill: c-gray, raw(s))

#let card(body, fill, stroke) = box(
  inset: (x: 8pt, y: 6pt),
  fill: fill,
  stroke: .9pt + stroke,
  radius: 4pt,
  body,
)

#let prop = card({
  align(center, text(size: 9pt, fill: c-blue, t("命题与证明", "Proposition and proof")))
  v(3pt)
  align(center, code("h : P"))
}, f-blue, c-blue)

#let kern = card({
  align(center, text(size: 9pt, fill: c-amber, t("内核检查", "Kernel check")))
  v(3pt)
  align(center, code("type check"))
}, f-amber, c-amber)

#let out = card({
  align(center, text(size: 9pt, fill: c-green, t("结果", "Result")))
  v(3pt)
  align(center, text(size: 8.2pt, fill: c-gray,
    t("接受，或报错", "accepted, or an error")))
}, f-green, c-green)

#let ax = card({
  align(center, text(size: 8.6pt, fill: c-purple, t("允许的公理", "Permitted axioms")))
  v(3pt)
  align(center, code("propext, Quot.sound,"))
  align(center, code("Classical.choice"))
}, f-purple, c-purple)

#let note = box(
  inset: (x: 8pt, y: 5pt),
  fill: f-gray,
  stroke: .7pt + c-gray,
  radius: 3pt,
  text(size: 8pt, fill: c-gray,
    t("元定理保证规则一致；内核实现本身仍在可信基里",
      "Metatheory covers the rules; the kernel code itself is still trusted")),
)

#diagram(
  spacing: (30pt, 30pt),
  {
    node((0, 0), prop)
    node((1, 0), kern)
    node((2, 0), out)
    node((1, 1), ax)
    node((1, 2), note)
    edge((0, 0), (1, 0), "->")
    edge((1, 0), (2, 0), "->")
    edge((1, 1), (1, 0), "->")
  },
)
