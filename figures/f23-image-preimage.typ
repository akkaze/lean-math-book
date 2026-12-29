// 函数与像：A 到 B 的映射，以及 image / preimage 的谓词定义。
// 依赖 @preview/fletcher:0.5.8（Typst 0.15.1 本地编译通过）。
#import "lib.typ": *
#import "@preview/fletcher:0.5.8": shapes

#show: fig.with(width: 405pt)

#let domain = node(
  (0, 0),
  align(center, [
    #head(t("集合 A", "Set A"), color: c-blue) \
    #v(2pt)
    $a_1$ \
    $a_2$
  ]),
  shape: shapes.ellipse,
  stroke: c-blue,
  fill: f-blue,
  inset: 9pt,
)

#let codomain = node(
  (1, 0),
  align(center, [
    #head(t("集合 B", "Set B"), color: c-green) \
    #v(2pt)
    $b_1$ \
    $b_2$
  ]),
  shape: shapes.ellipse,
  stroke: c-green,
  fill: f-green,
  inset: 9pt,
)

#let img = card(
  [
    #head(t([像 $f(S)$], [Image $f(S)$]), color: c-blue) \
    #v(3pt)
    $ "image" f #h(3pt) S = "fun" y => exists x, S x and f x = y $
  ],
  fill: f-blue,
  stroke: c-blue,
  width: 182pt,
)

#let pre = card(
  [
    #head(t([原像 $f^(-1)(T)$], [Preimage $f^(-1)(T)$]), color: c-amber) \
    #v(3pt)
    $ "preimage" f #h(3pt) T = "fun" x => T (f x) $
  ],
  fill: f-amber,
  stroke: c-amber,
  width: 182pt,
)

#align(center, stack(
  spacing: 12pt,
  align(center, diagram(
    spacing: 54pt,
    domain,
    codomain,
    edge((0, 0), (1, 0), "->", $f$),
  )),
  align(center, diagram(
    spacing: 12pt,
    node((0, 0), img),
    node((1, 0), pre),
  )),
))
