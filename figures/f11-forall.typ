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
    t([证明 $forall x, P x$], [Prove $forall x, P x$]),
    [
      #t([目标 $forall x, P x$], [Goal $forall x, P x$]) \
      #v(2pt)
      #small([`intro x`]) #h(4pt) $arrow.r$ #small(t([$x$ 是任取的], [$x$ is arbitrary])) \
      #v(2pt)
      #t([目标变成 $P x$], [goal becomes $P x$])
    ],
    f-blue, c-blue,
  )),
  align(top, panel(
    t([使用 $forall x, P x$], [Use $forall x, P x$]),
    [
      #t([已知 $h : forall x, P x$], [given $h : forall x, P x$]) \
      #t([已知 $a$], [given $a$]) \
      #v(2pt)
      #small([`h a`]) #h(4pt) $arrow.r$ #small(t([得到 $P a$], [get $P a$])) \
      #v(2pt)
      #small([`specialize h a`]) #h(4pt) #small(t([把 $h$ 变成 $P a$], [replace $h$ by $P a$]))
    ],
    f-amber, c-amber,
  )),
))
