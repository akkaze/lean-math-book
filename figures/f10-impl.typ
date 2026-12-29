#import "lib.typ": *

#show: fig.with(width: 423pt)

#let panel(title, lines, fill, stroke) = card(
  [#head(title)\ #v(4pt) #lines],
  fill: fill, stroke: stroke, width: 196pt,
)

#align(center, grid(
  columns: (196pt, 196pt),
  column-gutter: 12pt,
  align(top, panel(
    t([引入：证明 $P -> Q$], [Introduce: prove $P -> Q$]),
    [
      #t([目标 $P -> Q$], [Goal $P -> Q$]) \
      #v(2pt)
      #small([`intro h`]) #h(4pt) $arrow.r$ #small(t([拿到 $h : P$], [get $h : P$])) \
      #v(2pt)
      #t([目标变成 $Q$], [goal becomes $Q$])
    ],
    f-blue, c-blue,
  )),
  align(top, panel(
    t([消去：使用 $P -> Q$], [Eliminate: use $P -> Q$]),
    [
      #t([已知 $h : P -> Q$], [given $h : P -> Q$]) \
      #t([已知 $h_p : P$], [given $h_p : P$]) \
      #v(2pt)
      #small([`exact h h_p`]) #h(4pt) $arrow.r$ #small(t([得到 $Q$], [get $Q$])) \
      #v(2pt)
      #small([`apply h`]) #h(4pt) #small(t([把目标 $Q$ 换成 $P$], [turn goal $Q$ into $P$]))
    ],
    f-amber, c-amber,
  )),
))
