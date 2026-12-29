#import "lib.typ": *

#show: fig.with(width: 390pt)

#let nbox(body, fill: white, stroke: c-blue) = card(body, fill: fill, stroke: stroke, width: 68pt, inset: 6pt)

#align(center)[
  #diagram(
    spacing: (22pt, 20pt),
    node((0, 0), nbox([$0$])),
    node((1, 0), nbox([$1$])),
    node((2, 0), nbox([$2$])),
    node((3, 0), nbox([$dots$], fill: f-gray, stroke: c-gray)),
    edge((0, 0), (1, 0), "->", label: small("succ")),
    edge((1, 0), (2, 0), "->", label: small("succ")),
    edge((2, 0), (3, 0), "->", label: small("succ")),
  )

  #v(5pt)
  #small(t(
    [每个自然数都由 `zero` 与 `succ` 有限次拼出来：$1$ 就是 `succ 0`，$2$ 就是 `succ (succ 0)`。],
    [Every natural number is built from `zero` and `succ`: $1$ is `succ 0`, $2$ is `succ (succ 0)`.],
  ))
]
