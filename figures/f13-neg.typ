#import "lib.typ": *

#show: fig.with(width: 420pt)

#align(center)[
  #card(
    [#head(t("否定的定义", "Definition of negation")) #h(8pt) $not P quad <=> quad P -> "False"$],
    fill: f-purple, stroke: c-purple, width: 360pt,
  )

  #v(9pt)

  #grid(
    columns: (1fr, 26pt, 1fr),
    align(top, card(
      [
        #head(t([证明 $not P$], [Prove $not P$])) \
        #v(3pt)
        目标 $not P$ \
        #small([`intro h`]) #h(3pt) $arrow.r$ #small(t([假设 $h : P$], [assume $h : P$])) \
        目标变成 $"False"$ \
        #v(3pt)
        #small(t([用已有的矛盾把它关掉], [close it with an existing contradiction]))
      ],
      fill: f-blue, stroke: c-blue,
    )),
    align(horizon, text(size: 15pt, fill: c-gray, $arrow.r$)),
    align(top, card(
      [
        #head(t([使用 $not P$], [Use $not P$])) \
        #v(3pt)
        已知 $h : not P$，$h_p : P$ \
        #small([`exact h h_p`]) #h(3pt) $arrow.r$ #small([$"False"$]) \
        #v(3pt)
        #small(t([拿到 $"False"$ 后可用 `exfalso` 收尾], [once you have $"False"$, finish with `exfalso`]))
      ],
      fill: f-amber, stroke: c-amber,
    )),
  )
]
