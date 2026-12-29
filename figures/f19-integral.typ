// 曲线图依赖 @preview/cetz:0.5.2 与 @preview/cetz-plot:0.1.4（Typst 0.15.1 本地编译通过）。
#import "lib.typ": *
#import "@preview/cetz:0.5.2": canvas
#import "@preview/cetz-plot:0.1.4": plot

#show: fig.with(width: 402pt)

#align(center)[
  #grid(
    columns: (216pt, 156pt),
    column-gutter: 10pt,
    align: (center + horizon, top),

    canvas(length: 1pt, {
      import "@preview/cetz:0.5.2": draw
      import draw: *

      let w = 200
      let h = 132
      let xmax = 4
      let ymax = 2.3
      let X(x) = x / xmax * w
      let Y(y) = y / ymax * h
      let f(x) = 1.15 + 0.75 * calc.sin(1.1 * x + 0.3)
      let axis-stroke = .8pt + muted

      // 面积分割：左端点取高的五个矩形
      let a = 0.4
      let b = 3.6
      let steps = 5
      let dx = (b - a) / steps

      for i in range(steps) {
        let x0 = a + i * dx
        rect(
          (X(x0), 0),
          (rel: (X(dx), Y(f(x0)))),
          fill: f-blue,
          stroke: .6pt + c-blue,
        )
      }

      // 曲线
      plot.plot(
        size: (w, h),
        x-min: 0,
        x-max: xmax,
        y-min: 0,
        y-max: ymax,
        axis-style: none,
        {
          plot.add(domain: (0, 3.9), x => f(x), samples: 120, style: (stroke: 1.1pt + navy))
        },
      )

      // 坐标轴与刻度
      line((0, 0), (w + 7, 0), stroke: axis-stroke, mark: (end: "straight", scale: .5))
      line((0, 0), (0, h + 7), stroke: axis-stroke, mark: (end: "straight", scale: .5))
      content((w + 6, 0), text(size: 9pt, fill: muted, $x$), anchor: "north")
      content((5, h + 5), text(size: 9pt, fill: muted, $y$), anchor: "west")

      for k in (1, 2, 3) {
        line((X(k), 0), (X(k), -3), stroke: axis-stroke)
        content((X(k), -4.5), text(size: 8pt, fill: muted, $#k$), anchor: "north")
      }
      for k in (1, 2) {
        line((0, Y(k)), (-3, Y(k)), stroke: axis-stroke)
        content((-4.5, Y(k)), text(size: 8pt, fill: muted, $#k$), anchor: "east")
      }

      content((X(a), -14), text(size: 9pt, fill: c-blue, $a$), anchor: "north")
      content((X(b), -14), text(size: 9pt, fill: c-blue, $b$), anchor: "north")
    }),

    card(
      [
        #head(t("微积分基本定理", "Fundamental theorem")) \
        #v(4pt)
        #text(size: 9.5pt, $integral_a^b f'(x) dif x = f(b) - f(a)$)
        #v(4pt)
        #text(size: 9.5pt, $(dif)/(dif x) integral_a^x f(t) dif t = f(x)$)
        #v(5pt)
        #small(t(
          [第一式把积分算成端点之差，第二式说积分对上限求导回到被积函数。],
          [The first turns an integral into a difference of endpoint values; the second says differentiating with respect to the upper limit gives back the integrand.],
        ))
      ],
      fill: f-green,
      stroke: c-green,
    ),
  )
]
