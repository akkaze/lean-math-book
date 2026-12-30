// 三层类型类层级：MyZero → MyAddMonoid → MyMonoid，箭头标 extends。
// 依赖 @preview/fletcher:0.5.8（Typst 0.15.1 本地编译通过）。
// 选型：这张图是一串「带标签的有向边 + 字段行数不等的节点框」——每个框里要放类名
// 与若干字段，框高随字段条数变化；箭头上还要写 extends。
// fletcher 的 node/edge 会按框的实际大小留出标签空间，框高不等也不用手算坐标；
// cetz 得自己排三块高度不同的框的 y 坐标与箭头端点，字段一增删就要重算；
// tablex 只能排出表格，画不出「谁 extends 谁」的方向。故选 fletcher。
#import "@preview/fletcher:0.5.8": diagram, node, edge
#import "lib.typ": *

#show: fig.with(width: 200pt)

#set page(margin: (x: 8pt, top: 10pt, bottom: 10.8pt))

#let cls(name, fields) = box(
  stroke: .7pt + c-blue,
  fill: f-blue,
  radius: 3pt,
  inset: (x: 8pt, y: 6pt),
  width: 184pt,
  stack(
    spacing: 3.5pt,
    text(weight: "bold", size: 9.2pt, fill: navy, name),
    ..fields.map(f => raw(f)),
  ),
)

#align(center, stack(
  spacing: 7pt,
  diagram(
    spacing: (10pt, 12pt),
    node((0, 0), cls("class MyZero", ("zero : α",))),
    node((0, 1), cls("class MyAddMonoid", ("add : α → α → α", "add_zero : ∀ a, add a zero = a"))),
    node((0, 2), cls("class MyMonoid", ("add_assoc : ∀ a b c, …",))),
    edge((0, 1), (0, 0), "->", stroke: .8pt + c-gray, label: text(size: 8.4pt, fill: muted, "extends")),
    edge((0, 2), (0, 1), "->", stroke: .8pt + c-gray, label: text(size: 8.4pt, fill: muted, "extends")),
  ),
  small(block(width: 184pt, t(
    [箭头由子类指向父类：一条子类实例同时充当父类实例。],
    [Arrows go from subclass to superclass: one instance also serves the parents.],
  ))),
))
