#import "lib.typ": *

#show: fig.with(width: 430pt)

#set text(size: 9.4pt)

#let cell(body, fill: white) = box(
  width: 100%, fill: fill, inset: (x: 7pt, y: 5pt), radius: 3pt, body,
)

#align(center)[
  #table(
    columns: (62pt, 1fr),
    stroke: .7pt + hair,
    inset: 0pt,
    [ #cell([#head(t("类型", "Type"))], fill: f-blue) ],
    [ #cell([#head(t("这个类型的值", "Values of this type"))], fill: f-blue) ],
    [ #cell([`Nat`]) ], [ #cell([$0, 1, 2, 3, dots$]) ],
    [ #cell([`Int`]) ], [ #cell([$dots, -2, -1, 0, 1, 2, dots$]) ],
    [ #cell([`String`]) ], [ #cell([`"lean"`, `"证明"`, `""`]) ],
    [ #cell([`Prop`]) ], [ #cell([$2 + 2 = 4$, $forall n, n + 0 = n$]) ],
  )

  #v(5pt)
  #small(t(
    [写 $x : T$，意思是「$x$ 是类型 $T$ 的一个值」。],
    [Writing $x : T$ means “$x$ is a value of type $T$”],
  ))
]
