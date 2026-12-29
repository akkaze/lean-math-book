#import "lib.typ": *

#show: fig.with(width: 430pt)

#let panel(title, lines, fill, stroke) = card(
  [#head(title)\ #v(4pt) #lines],
  fill: fill, stroke: stroke, width: 196pt,
)

#align(center, grid(
  columns: (196pt, 196pt),
  column-gutter: 12pt,
  align(top, panel(
    t([证明 $exists x, P x$], [Prove $exists x, P x$]),
    [
      #t([目标 $exists x, P x$], [Goal $exists x, P x$]) \
      #v(2pt)
      #small([`use a`]) #h(4pt) $arrow.r$ #small(t([见证取 $a$], [witness $a$])) \
      #v(2pt)
      #t([目标变成 $P a$], [goal becomes $P a$])
    ],
    f-blue, c-blue,
  )),
  align(top, panel(
    t([使用 $exists x, P x$], [Use $exists x, P x$]),
    [
      #t([已知 $h : exists x, P x$], [given $h : exists x, P x$]) \
      #v(2pt)
      #small([`obtain ⟨a, h_a⟩ := h`]) \
      #v(2pt)
      #t([得到 $a$ 与 $h_a : P a$], [get $a$ and $h_a : P a$]) \
      #v(2pt)
      #small(t([也可以用 `rcases h with ⟨a, h_a⟩`], [equivalently `rcases h with ⟨a, h_a⟩`]))
    ],
    f-amber, c-amber,
  )),
))
