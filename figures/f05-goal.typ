#import "lib.typ": *

#show: fig.with(width: 430pt)

#align(center, grid(
  columns: (190pt, 24pt, 1fr),
  align(horizon, card(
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
    fill: f-gray, stroke: c-gray,
  )),
  align(horizon, text(size: 15pt, fill: c-gray, $arrow.r$)),
  align(horizon, card(
    [
      #head(t("两条常用策略", "Two common tactics")) \
      #v(3pt)
      #small([`apply h`]) #h(3pt) #small(t([目标 $Q$ 换成 $P$], [goal $Q$ becomes $P$])) \
      #v(3pt)
      #small([`exact h_p`]) #h(3pt) #small(t([用假设关闭目标], [close it with a hypothesis]))
    ],
    fill: f-blue, stroke: c-blue,
  )),
))
