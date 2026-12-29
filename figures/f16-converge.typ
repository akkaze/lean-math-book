#import "lib.typ": *

#show: fig.with(width: 440pt)

#let step(title, body, fill, stroke) = card(
  [#head(title)\ #v(3pt) #small(body)],
  fill: fill,
  stroke: stroke,
  width: 122pt,
)

#align(center)[
  #card(
    [
      #head(t("收敛的定义", "Definition of convergence")) \
      #v(4pt)
      #text(size: 12pt, $forall epsilon > 0, exists N, forall n >= N, |a_n - L| < epsilon$)
    ],
    fill: f-purple,
    stroke: c-purple,
    width: 380pt,
  )

  #v(12pt)

  #diagram(
    spacing: (16pt, 20pt),
    node((0, 0), step(t("任给精度", "Given precision"), t([$epsilon > 0$], [$epsilon > 0$]), f-blue, c-blue)),
    node((1, 0), step(t("找到起点", "Find a start"), t([$N$ 由 $epsilon$ 算出], [$N$ computed from $epsilon$]), f-amber, c-amber)),
    node((2, 0), step(t("之后都靠近", "Eventually close"), t([$n >= N$ 时 $|a_n - L| < epsilon$], [$|a_n - L| < epsilon$ for $n >= N$]), f-green, c-green)),
    edge((0, 0), (1, 0), "->"),
    edge((1, 0), (2, 0), "->"),
  )

  #v(8pt)
  #small(t(
    [证明的难点在第二步：给出 $N$ 的表达式，并说明它确实够大。],
    [The work is in step two: produce a formula for $N$ and show it is large enough.],
  ))
]
