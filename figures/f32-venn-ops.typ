// 三个集合运算的韦恩图：并、交、补。区域分别上色，补集带全集外框。
// 依赖 @preview/cetz:0.5.2 与 @preview/cetz-venn:0.2.0（Typst 0.15.1 本地编译通过）。
// 选型：韦恩图需要按区域分别填充，cetz-venn 的 venn2 直接给出 a/b/ab 三个命名区域，
// 每个区域可单独设 fill；fletcher 面向节点与箭头，画不出交叠区域；cetz 手画圆要自己
// 算交集轮廓。补集没有现成区域，按 cetz-venn 的说明用 cetz 矩形当全集。
#import "@preview/cetz:0.5.2"
#import "@preview/cetz-venn:0.2.0"
#import "lib.typ": *

#show: fig.with(width: 388pt)

#set page(margin: (x: 8pt, top: 8pt, bottom: 10pt))

#let panel(caption, body) = block(width: 100%, {
  align(center, body)
  v(4pt)
  align(center, text(size: 8pt, fill: c-gray, caption))
})

#grid(
  columns: (1fr, 1fr, 1fr),
  gutter: 8pt,
  panel([并 $A union B$], cetz.canvas({
    cetz-venn.venn2(
      name: "u",
      a-fill: f-blue, b-fill: f-blue, ab-fill: f-blue,
      not-ab-fill: none, not-ab-stroke: none,
      a-stroke: c-blue, b-stroke: c-blue,
    )
    import cetz.draw: *
    content("u.a", text(size: 8.6pt, $A$))
    content("u.b", text(size: 8.6pt, $B$))
  })),
  panel([交 $A inter B$], cetz.canvas({
    cetz-venn.venn2(
      name: "i",
      a-fill: white, b-fill: white, ab-fill: f-green,
      not-ab-fill: none, not-ab-stroke: none,
      a-stroke: c-gray, b-stroke: c-gray, ab-stroke: c-green,
    )
    import cetz.draw: *
    content("i.a", text(size: 8.6pt, $A$))
    content("i.b", text(size: 8.6pt, $B$))
    content("i.ab", text(size: 7.6pt, fill: c-green, $A inter B$))
  })),
  panel([补集 $A^c$], cetz.canvas({
    import cetz.draw: *
    rect((-1.35, -1), (1.35, 1), radius: 3pt, stroke: .8pt + c-gray, fill: f-amber)
    content((-1.22, .85), text(size: 8.2pt, fill: c-gray, $U$), anchor: "north-west")
    circle((0, 0), radius: .72, stroke: .9pt + c-amber, fill: white)
    content((0, 0), text(size: 8.6pt, fill: c-amber, $A$))
  })),
)
