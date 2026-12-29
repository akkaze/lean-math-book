#import "lib.typ": *

#show: fig.with(width: 420pt)

#align(center, grid(
  columns: (1fr, 96pt, 1fr),
  align(horizon, card(
    [
      #head(t("改写前", "Before")) \
      #v(4pt)
      #text(size: 13pt, $x + 0$)
    ],
    fill: f-gray, stroke: c-gray,
  )),
  align(horizon, [
    #text(size: 12pt, fill: blue, $arrow.r$) \
    #v(3pt)
    #small([`rw`]) \
    #small([`[Nat.add_zero]`])
  ]),
  align(horizon, card(
    [
      #head(t("改写后", "After")) \
      #v(4pt)
      #text(size: 13pt, $x$)
    ],
    fill: f-green, stroke: c-green,
  )),
))

#v(8pt)
#align(center, card(
  [
    #small(t("所用的引理", "The lemma used")) #h(6pt)
    #raw("Nat.add_zero : ∀ n, n + 0 = n")
  ],
  fill: f-blue, stroke: c-blue, width: 330pt,
))
