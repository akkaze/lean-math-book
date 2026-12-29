#import "lib.typ": *

#show: fig.with(width: 270pt)

#align(center, diagram(
  spacing: (20pt, 28pt),
  node((0, 0), card(
    [#head(t("当前目标", "Current goal")) #h(6pt) $Q$],
    fill: f-gray, stroke: c-gray, width: 250pt,
  )),
  node((0, 1), card(
    [
      #head(t("新的目标", "New goal")) #h(6pt) $P$ #h(4pt)
      #small(t([（因为 $h : P -> Q$）], [(since $h : P -> Q$)]))
    ],
    fill: f-amber, stroke: c-amber, width: 250pt,
  )),
  node((0, 2), card(
    [#head(t("目标关闭", "Goal closed"), color: c-green)],
    fill: f-green, stroke: c-green, width: 250pt,
  )),
  edge((0, 0), (0, 1), "->", label: small([`apply h`])),
  edge((0, 1), (0, 2), "->", label: small([`exact h_p`])),
))
