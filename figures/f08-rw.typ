#import "lib.typ": *

#show: fig.with(width: 350pt)

#let before = card(
  [
    #head(t("改写前", "Before")) \
    #v(4pt)
    #text(size: 13pt, $x + 0$)
  ],
  fill: f-gray,
  stroke: c-gray,
  width: 120pt,
)

#let after = card(
  [
    #head(t("改写后", "After")) \
    #v(4pt)
    #text(size: 13pt, $x$)
  ],
  fill: f-green,
  stroke: c-green,
  width: 120pt,
)

#align(center)[
  #diagram(
    spacing: (56pt, 22pt),
    node((0, 0), before),
    node((1, 0), after),
    edge((0, 0), (1, 0), "->", label: small([`rw`])),
  )

  #v(10pt)
  #card(
    [
      #small(t("所用的引理", "The lemma used")) #h(6pt)
      #raw("Nat.add_zero : ∀ n, n + 0 = n")
    ],
    fill: f-blue,
    stroke: c-blue,
    width: 330pt,
  )
]
