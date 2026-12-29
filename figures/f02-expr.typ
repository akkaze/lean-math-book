#import "lib.typ": *

#show: fig.with(width: 239pt)

#let leaf(body, fill: white, stroke: c-gray) = box(
  stroke: .8pt + stroke, fill: fill, radius: 3pt, inset: (x: 9pt, y: 4pt), body,
)
#let op(body, fill: f-blue, stroke: c-blue) = box(
  stroke: .8pt + stroke, fill: fill, radius: 20pt, inset: (x: 8pt, y: 5pt), body,
)

#align(center)[
  #diagram(
    spacing: (30pt, 30pt),
    node((1, 0), op([$+$])),
    node((0, 1), leaf([$2$], fill: f-green, stroke: c-green)),
    node((2, 1), op([$times$], fill: f-amber, stroke: c-amber)),
    node((1, 2), leaf([$3$], fill: f-green, stroke: c-green)),
    node((3, 2), leaf([$4$], fill: f-green, stroke: c-green)),
    edge((1, 0), (0, 1), "->"),
    edge((1, 0), (2, 1), "->"),
    edge((2, 1), (1, 2), "->"),
    edge((2, 1), (3, 2), "->"),
  )

  #v(5pt)
  #small(t(
    [先算叶子：$3 times 4 = 12$，再算根：$2 + 12 = 14$。],
    [Evaluate the inner node first: $3 times 4 = 12$, then the root: $2 + 12 = 14$.],
  ))
]
