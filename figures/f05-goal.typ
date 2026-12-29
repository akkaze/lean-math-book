#import "lib.typ": *

#show: fig.with(width: 480pt)

#let goal = card(
  [
    #head(t("目标状态", "Proof state")) \
    #v(2pt)
    #small(t("假设（上下文）", "hypotheses")) \
    $h : P -> Q$ \
    $h_p : P$ \
    #v(2pt)
    #small(t("要证（目标）", "goal")) \
    $Q$
  ],
  fill: f-gray,
  stroke: c-gray,
  width: 200pt,
)

#let strat = card(
  [
    #head(t("两条常用策略", "Two common tactics")) \
    #v(3pt)
    #small([`apply h`]) #h(3pt) #small(t([目标 $Q$ 换成 $P$], [goal $Q$ becomes $P$])) \
    #v(3pt)
    #small([`exact h_p`]) #h(3pt) #small(t([用假设关闭目标], [close it with a hypothesis]))
  ],
  fill: f-blue,
  stroke: c-blue,
  width: 208pt,
)

#align(center, diagram(
  spacing: (32pt, 20pt),
  node((0, 0), goal),
  node((1, 0), strat),
  edge((0, 0), (1, 0), "->"),
))
