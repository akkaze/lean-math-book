#import "lib.typ": *

#show: fig.with(width: 440pt)

#align(center)[
  #grid(
    columns: (196pt, 216pt),
    column-gutter: 12pt,
    align(top, card(
      [
        #head(t("群：三条公理", "Group: three axioms")) \
        #v(4pt)
        $forall a b c, (a b) c = a (b c)$ \
        #v(2pt)
        $forall a, 1 a = a$ \
        #v(2pt)
        $forall a, a^(-1) a = 1$
      ],
      fill: f-blue, stroke: c-blue,
    )),
    align(top, card(
      [
        #head(t("在 Lean 里", "In Lean")) \
        #v(3pt)
        ```lean
variable {G : Type} [Group G]

example (a b : G) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  mul_inv_rev a b
```
      ],
      fill: f-amber, stroke: c-amber,
    )),
  )

  #v(6pt)
  #small(t(
    [类型类 #raw("Group G") 把三条公理打包成参数，于是这条定理对每个群都成立，不必逐个验证。],
    [The type class `Group G` bundles the axioms as a parameter, so the identity holds in every group at once.],
  ))
]
