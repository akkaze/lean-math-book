#import "lib.typ": *

#show: fig.with(width: 380pt)

#align(center)[
  #card([#head(t("当前目标", "Current goal")) #h(6pt) $Q$], fill: f-gray, stroke: c-gray, width: 250pt)
  #v(2pt)
  #text(size: 8.6pt, fill: blue)[`apply h`] #h(4pt) $arrow.b$
  #v(2pt)
  #card([#head(t("新的目标", "New goal")) #h(6pt) $P$ #h(4pt) #small(t([（因为 $h : P -> Q$）], [(since $h : P -> Q$)]))], fill: f-amber, stroke: c-amber, width: 250pt)
  #v(2pt)
  #text(size: 8.6pt, fill: c-green)[`exact h_p`] #h(4pt) $arrow.b$
  #v(2pt)
  #card([#head(t("目标关闭", "Goal closed"), color: c-green)], fill: f-green, stroke: c-green, width: 250pt)
]
