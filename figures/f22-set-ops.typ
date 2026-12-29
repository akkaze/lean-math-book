// fletcher 关系图。依赖 @preview/fletcher:0.5.8（Typst 0.15.1 本地编译通过）。
#import "lib.typ": *

#show: fig.with(width: 397pt)

#let base = card(
  [
    #head(t("集合即谓词", "Sets are predicates")) \
    #v(3pt)
    $"Set" alpha = alpha -> "Prop"$ \
    $x in s <=> s x$
  ],
  fill: f-gray,
  stroke: c-gray,
  width: 138pt,
)

#let unions = card(
  [
    #head(t([并 $A union B$], [Union $A union B$]), color: c-blue) \
    #v(3pt)
    $ x in A union B <=> x in A or x in B $
  ],
  fill: f-blue,
  stroke: c-blue,
  width: 178pt,
)

#let inters = card(
  [
    #head(t([交 $A inter B$], [Intersection $A inter B$]), color: c-green) \
    #v(3pt)
    $ x in A inter B <=> x in A and x in B $
  ],
  fill: f-green,
  stroke: c-green,
  width: 178pt,
)

#let diffs = card(
  [
    #head(t([差 $A without B$], [Difference $A without B$]), color: c-amber) \
    #v(3pt)
    $ x in A without B <=> x in A and not (x in B) $
  ],
  fill: f-amber,
  stroke: c-amber,
  width: 178pt,
)

#align(center, diagram(
  spacing: (26pt, 16pt),
  node((0, 1), base),
  node((2, 0), unions),
  node((2, 1), inters),
  node((2, 2), diffs),
  edge((0, 1), (2, 0), "->"),
  edge((0, 1), (2, 1), "->"),
  edge((0, 1), (2, 2), "->"),
))
