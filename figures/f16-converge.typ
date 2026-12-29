#import "lib.typ": *

#show: fig.with(width: 420pt)

#align(center)[
  #card(
    [
      #head(t("收敛的定义", "Definition of convergence")) \
      #v(4pt)
      #text(size: 12.5pt, $forall epsilon > 0, exists N, forall n >= N, |a_n - L| < epsilon$)
    ],
    fill: f-purple, stroke: c-purple, width: 380pt,
  )

  #v(9pt)

  #grid(
    columns: (1fr, 18pt, 1fr, 18pt, 1fr),
    align(horizon, card([#head(t("任给精度", "Given precision"))\ #small(t([$epsilon > 0$], [$epsilon > 0$]))], fill: f-blue, stroke: c-blue)),
    align(horizon, text(fill: c-gray, $arrow.r$)),
    align(horizon, card([#head(t("找到起点", "Find a start"))\ #small(t([$N$ 由 $epsilon$ 算出], [$N$ computed from $epsilon$]))], fill: f-amber, stroke: c-amber)),
    align(horizon, text(fill: c-gray, $arrow.r$)),
    align(horizon, card([#head(t("之后都靠近", "Eventually close"))\ #small(t([$n >= N$ 时 $|a_n - L| < epsilon$], [$|a_n - L| < epsilon$ for $n >= N$]))], fill: f-green, stroke: c-green)),
  )

  #v(6pt)
  #small(t(
    [证明的难点在第二步：给出 $N$ 的表达式，并说明它确实够大。],
    [The work is in step two: produce a formula for $N$ and show it is large enough.],
  ))
]
