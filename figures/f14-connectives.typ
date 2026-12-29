#import "lib.typ": *

#show: fig.with(width: 460pt)

#set text(size: 9.4pt)

#let th(body) = text(weight: "bold", fill: navy, body)

#align(center, table(
  columns: (46pt, 1fr, 1.3fr),
  stroke: .7pt + hair,
  inset: (x: 7pt, y: 6pt),
  [ #th(t("联结词", "Connective")) ], [ #th(t("引入", "Introduce")) ], [ #th(t("消去 / 使用", "Eliminate / use")) ],
  [ $and$ ], [ #raw("constructor") ], [ #raw("h.1") #h(5pt) #raw("h.2") #h(5pt) #small(t([或 `cases h`], [or `cases h`])) ],
  [ $or$ ], [ #raw("Or.inl h") #h(5pt) #small(t("或", "or")) #h(5pt) #raw("Or.inr h") ], [ #raw("cases h") #h(5pt) #small(t("分两支", "splits in two")) ],
  [ $arrow.r$ ], [ #raw("intro h") ], [ #raw("apply h") #h(5pt) #small(t("或", "or")) #h(5pt) #raw("h h_p") ],
  [ $<->$ ], [ #raw("constructor") ], [ #raw("h.mp") #h(5pt) #small(t("或", "or")) #h(5pt) #raw("h.mpr") ],
  [ $not$ ], [ #raw("intro h") ], [ #raw("exact h h_p") ],
  [ $bot$ ], [ #small(t("（没有）", "(none)")) ], [ #raw("exfalso") #h(5pt) #small(t("或", "or")) #h(5pt) #raw("contradiction") ],
))
