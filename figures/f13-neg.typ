#import "lib.typ": *

#show: fig.with(width: 440pt)

#let prove = card(
  [
    #head(t([证明 $not P$], [Prove $not P$])) \
    #v(3pt)
    #t([目标 $not P$], [Goal $not P$]) \
    #small([`intro h`]) #h(3pt) $arrow.r$ #small(t([假设 $h : P$], [assume $h : P$])) \
    #t([目标变成 $"False"$], [goal becomes $"False"$]) \
    #v(3pt)
    #small(t([用已有的矛盾把它关掉], [close it with an existing contradiction]))
  ],
  fill: f-blue,
  stroke: c-blue,
  width: 186pt,
)

#let use = card(
  [
    #head(t([使用 $not P$], [Use $not P$])) \
    #v(3pt)
    #t([已知 $h : not P$ 与 $h_p : P$], [given $h : not P$ and $h_p : P$]) \
    #small([`exact h h_p`]) #h(3pt) $arrow.r$ #small([$"False"$]) \
    #v(3pt)
    #small(t([拿到 $"False"$ 后可用 `exfalso` 收尾], [once you have $"False"$, finish with `exfalso`]))
  ],
  fill: f-amber,
  stroke: c-amber,
  width: 186pt,
)

#align(center)[
  #card(
    [#head(t("否定的定义", "Definition of negation")) #h(8pt) $not P quad <=> quad P -> "False"$],
    fill: f-purple,
    stroke: c-purple,
    width: 372pt,
  )

  #v(12pt)

  #diagram(
    spacing: (34pt, 20pt),
    node((0, 0), prove),
    node((1, 0), use),
    edge((0, 0), (1, 0), "->"),
  )
]
