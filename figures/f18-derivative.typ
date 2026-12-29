// 曲线图依赖 @preview/cetz:0.5.2 与 @preview/cetz-plot:0.1.4（Typst 0.15.1 本地编译通过）。
#import "lib.typ": *
#import "@preview/cetz:0.5.2": canvas
#import "@preview/cetz-plot:0.1.4": plot

#show: fig.with(width: 386pt)

#align(center)[
  #card(
    [
      #head(t("导数的定义", "The derivative")) \
      #v(4pt)
      #set text(size: 12pt)
      $ f'(a) = lim_(h -> 0) (f(a + h) - f(a)) / h $
      #v(3pt)
      #small(t(
        [割线 $P Q$ 的斜率就是差商；让 $Q$ 沿曲线滑向 $P$（$h -> 0$），割线就落到 $P$ 处的切线上。],
        [The slope of the secant $P Q$ is the difference quotient; let $Q$ slide along the curve towards $P$ ($h -> 0$) and the secant settles onto the tangent at $P$.],
      ))
    ],
    fill: f-blue,
    stroke: c-blue,
    width: 366pt,
  )

  #v(6pt)

  #canvas(length: 1pt, {
    import "@preview/cetz:0.5.2": draw
    import draw: *

    let w = 330
    let h = 160
    let xmax = 3.4
    let ymax = 3.1
    let X(x) = x / xmax * w
    let Y(y) = y / ymax * h
    let f(x) = x * x / 4
    let axis-stroke = .8pt + muted

    // 曲线
    plot.plot(
      size: (w, h),
      x-min: 0,
      x-max: xmax,
      y-min: 0,
      y-max: ymax,
      axis-style: none,
      {
        plot.add(domain: (0, 3.32), x => f(x), samples: 120, style: (stroke: 1.1pt + navy))
      },
    )

    // 坐标轴与刻度
    line((0, 0), (w + 8, 0), stroke: axis-stroke, mark: (end: "straight", scale: .5))
    line((0, 0), (0, h + 8), stroke: axis-stroke, mark: (end: "straight", scale: .5))
    content((w + 7, 0), text(size: 9pt, fill: muted, $x$), anchor: "north")
    content((5, h + 6), text(size: 9pt, fill: muted, $y$), anchor: "west")

    for k in (1, 2, 3) {
      line((X(k), 0), (X(k), -3), stroke: axis-stroke)
      content((X(k), -4.5), text(size: 8pt, fill: muted, $#k$), anchor: "north")
      line((0, Y(k)), (-3, Y(k)), stroke: axis-stroke)
      content((-4.5, Y(k)), text(size: 8pt, fill: muted, $#k$), anchor: "east")
    }

    // 割线与切线
    let a = 0.9
    let b = 3.0
    let p = (X(a), Y(f(a)))
    let q = (X(b), Y(f(b)))
    let slope = a / 2

    line(p, q, stroke: 1pt + c-red)

    // 过 P 的切线
    let t1 = 3.3
    line(
      p,
      (X(t1), Y(f(a) + slope * (t1 - a))),
      stroke: 1pt + c-green,
    )

    circle(p, radius: 2.2, fill: c-red, stroke: none)
    circle(q, radius: 2.2, fill: c-red, stroke: none)
    content((p.at(0) - 4, p.at(1) + 2), text(size: 9pt, $P$), anchor: "south-east")
    content((q.at(0) - 5, q.at(1) + 2), text(size: 9pt, $Q$), anchor: "south-east")

    content(
      (X(2.0), Y(1.8)),
      text(size: 8.6pt, fill: c-red, t("割线", "secant")),
      anchor: "center",
    )
    content(
      (X(2.66), Y(1.26)),
      text(size: 8.6pt, fill: c-green, t("切线", "tangent")),
      anchor: "center",
    )
  })
]
