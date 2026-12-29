#import "lib.typ": *

#show: fig.with(width: 440pt)

#align(center)[
  #grid(
    columns: (206pt, 206pt),
    column-gutter: 12pt,
    align(top, card(
      [
        #head(t("结构：把数据打包", "Structure: bundle data")) \
        #v(3pt)
        ```lean
structure Point where
  x : Int
  y : Int

def p : Point := ⟨1, 2⟩
#eval p.x    -- 1
```
      ],
      fill: f-blue, stroke: c-blue,
    )),
    align(top, card(
      [
        #head(t("类型类：把公理打包", "Type class: bundle axioms")) \
        #v(3pt)
        ```lean
variable {α : Type} [AddMonoid α]

example (a : α) : a + 0 = a :=
  add_zero a
```
      ],
      fill: f-amber, stroke: c-amber,
    )),
  )

  #v(6pt)
  #small(t(
    [结构回答「这个类型由什么组成」，类型类回答「这个类型满足哪些公理」。],
    [A structure says what a type is made of; a type class says which axioms it satisfies.],
  ))
]
