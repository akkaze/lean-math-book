#import "lib.typ": *

#show: fig.with(width: 450pt)

#let lane(title, rows, fill, stroke) = card(
  [
    #align(center)[#head(title)]
    #v(4pt)
    #grid(columns: 1fr, align: left, rows)
  ],
  fill: fill,
  stroke: stroke,
  width: 184pt,
)

#align(center, diagram(
  spacing: (26pt, 20pt),
  node((0, 0), lane(
    t("计算：得到一个值", "Compute: get a value"),
    [
      #small([`#eval (2 + 3) * 4`]) #h(4pt) $=>$ #small([`20`]) \
      #v(2pt)
      #small([`decide (2 < 3)`]) #h(4pt) $=>$ #small([`true`]) \
      #v(2pt)
      #small([`#reduce 2 + 2`]) #h(4pt) $=>$ #small([`4`])
    ],
    f-green, c-green,
  )),
  node((1, 0), lane(
    t("证明：得到一个命题", "Prove: establish a proposition"),
    [
      #small([`example : 2 + 2 = 4 := by`]) \
      #small(raw("  norm_num")) \
      #v(3pt)
      #small([`example : 2 < 3 := by`]) \
      #small(raw("  decide")) \
      #v(3pt)
      #small([`simp`]) #h(3pt) #small(t([改写并化简], [rewrite and simplify]))
    ],
    f-blue, c-blue,
  )),
  edge((0, 0), (1, 0), "->"),
))
