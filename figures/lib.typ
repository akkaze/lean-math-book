// 全站插图的公共样式。用 --input lang=zh|en 切换图内文字。
#import "@preview/fletcher:0.5.8": diagram, node, edge

#let lang = sys.inputs.at("lang", default: "zh")
#let t(zh, en) = if lang == "en" { en } else { zh }

// 每张图用 `#show: fig.with(width: 430pt)` 应用页面与字体设置。
#let fig(width: 430pt, body) = {
  set page(width: width, height: auto, margin: 10pt, fill: none)
  // 通用字体：Noto（中英）+ DejaVu（代码，Typst 自带）；数学沿用 Typst 自带 New Computer Modern Math
  set text(size: 10pt, font: ("Noto Serif CJK SC", "DejaVu Serif"))
  show math.equation: set text(font: ("New Computer Modern Math", "Noto Serif CJK SC"))
  show raw: set text(font: ("DejaVu Sans Mono", "Noto Sans Mono CJK SC"), size: 8.8pt)
  set par(justify: false, leading: .68em)
  body
}

#let navy = rgb("#1f4e79")
#let blue = rgb("#2e74b5")
#let ink = rgb("#26313c")
#let muted = rgb("#5d6b7a")
#let hair = rgb("#c9d3de")

#let c-blue = rgb("#2563eb")
#let c-green = rgb("#15803d")
#let c-amber = rgb("#b45309")
#let c-red = rgb("#b91c1c")
#let c-purple = rgb("#6d28d9")
#let c-gray = rgb("#64748b")

#let f-blue = rgb("#eaf1f8")
#let f-green = rgb("#eaf6ee")
#let f-amber = rgb("#fdf4e3")
#let f-red = rgb("#fdeeec")
#let f-purple = rgb("#f3eefb")
#let f-gray = rgb("#f2f4f7")

#let card(body, fill: white, stroke: navy, width: 100%, inset: 7pt) = box(
  stroke: .8pt + stroke,
  fill: fill,
  radius: 4pt,
  inset: inset,
  width: width,
  body,
)

#let head(body, color: navy) = text(weight: "bold", fill: color, body)
#let small(body) = text(size: 8.6pt, fill: muted, body)
#let mono(body) = raw(body)
