// 曲线图依赖 @preview/cetz:0.5.2 与 @preview/cetz-plot:0.1.4（Typst 0.15.1 本地编译通过）。
#import "lib.typ": *
#import "@preview/cetz:0.5.2": canvas
#import "@preview/cetz-plot:0.1.4": plot

#show: fig.with(width: 372pt)

// 部分和：sum_(k=1)^n 1/k^2
#let sums = {
  let out = ()
  let acc = 0.0
  for k in range(1, 9) {
    acc = acc + 1.0 / (k * k)
    out.push((k, acc))
  }
  out
}

#align(center)[
  #canvas(length: 1pt, {
    import "@preview/cetz:0.5.2": draw
    import draw: *

    let w = 330
    let h = 150
    let xmax = 9
    let ymin = 0.85
    let ymax = 1.8
    let X(x) = x / xmax * w
    let Y(y) = (y - ymin) / (ymax - ymin) * h
    let axis-stroke = .8pt + muted
    let limit = 1.6449

    // 部分和点列与折线
    plot.plot(
      size: (w, h),
      x-min: 0,
      x-max: xmax,
      y-min: ymin,
      y-max: ymax,
      axis-style: none,
      {
        plot.add(
          sums,
          mark: "o",
          mark-size: 3,
          mark-style: (fill: c-purple, stroke: none),
          style: (stroke: 1pt + c-purple),
        )
      },
    )

    // 极限虚线
    line(
      (0, Y(limit)),
      (w, Y(limit)),
      stroke: (paint: c-gray, thickness: .8pt, dash: "dashed"),
    )
    content(
      (w - 6, Y(limit) + 2),
      text(size: 8.6pt, fill: c-gray, t([极限 $pi^2 \/ 6$], [limit $pi^2 \/ 6$])),
      anchor: "south-east",
    )

    // 坐标轴与刻度
    line((0, 0), (w + 7, 0), stroke: axis-stroke, mark: (end: "straight", scale: .5))
    line((0, 0), (0, h + 7), stroke: axis-stroke, mark: (end: "straight", scale: .5))
    content((w + 6, 0), text(size: 9pt, fill: muted, $n$), anchor: "north")
    content((5, h + 5), text(size: 9pt, fill: muted, $s_n$), anchor: "west")

    for k in range(1, 9) {
      line((X(k), 0), (X(k), -3), stroke: axis-stroke)
      content((X(k), -4.5), text(size: 8pt, fill: muted, $#k$), anchor: "north")
    }
    for v in (1.0, 1.5) {
      line((0, Y(v)), (-3, Y(v)), stroke: axis-stroke)
      content((-4.5, Y(v)), text(size: 8pt, fill: muted, str(v)), anchor: "east")
    }

    // 首末两点标注
    content((X(1) - 3, Y(1) - 2), text(size: 8.6pt, fill: c-purple, $s_1$), anchor: "north-east")
    content((X(8) + 3, Y(1.5274) + 1), text(size: 8.6pt, fill: c-purple, $s_8$), anchor: "south-west")  })

  #v(8pt)

  #card(
    [
      #head(t("两种收敛的量词顺序", "Two orders of quantifiers")) \
      #v(4pt)
      #grid(
        columns: (auto, 1fr),
        column-gutter: 8pt,
        row-gutter: 6pt,
        align: (right + horizon, left + horizon),
        text(size: 8.6pt, fill: muted, t("逐点", "pointwise")),
        text(size: 9pt, $forall x, forall epsilon > 0, exists N, forall n >= N, |f_n (x) - f(x)| < epsilon$),
        text(size: 8.6pt, fill: muted, t("一致", "uniform")),
        text(size: 9pt, $forall epsilon > 0, exists N, forall x, forall n >= N, |f_n (x) - f(x)| < epsilon$),
      )
      #v(5pt)
      #small(t(
        [两行只差 $forall x$ 与 $exists N$ 的先后：逐点收敛时 $N$ 可以依赖 $x$，一致收敛时同一个 $N$ 要对所有 $x$ 都够用。],
        [The two lines differ only in the order of $forall x$ and $exists N$: for pointwise convergence $N$ may depend on $x$, while for uniform convergence one $N$ must work for every $x$.],
      ))
    ],
    fill: f-purple,
    stroke: c-purple,
    width: 348pt,
  )
]
