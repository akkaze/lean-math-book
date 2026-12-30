// 欧几里得算法求 gcd(462, 1071)：三次带余除法，每次把数对换成「除数与余数」。
// 依赖 @preview/fletcher:0.5.8（Typst 0.15.1 本地编译通过）。
// 选型：这张图是「同一操作重复三次」的步骤链，用 fletcher 的网格让三列自动对齐、
// 竖直箭头由布局连接；比手摆 stack 稳，也比 tablex 更能表达「迭代往下走」的方向。
#import "lib.typ": *

#show: fig.with(width: 219pt)

#let hdr(body) = text(size: 8.6pt, fill: muted, body)
#let step(body) = text(size: 9.5pt, fill: c-gray, weight: "bold", body)
#let eqn(body) = box(width: 95pt, align(right, body))
#let pair(body) = text(fill: c-blue, body)

#let result = card(
  [
    #head(t("余数为 0，停下", "Remainder is 0, stop"), color: c-green) \
    #v(2pt)
    $ gcd(462, 1071) = 21 $
  ],
  fill: f-green,
  stroke: c-green,
  width: 168pt,
)

#align(center, stack(
  spacing: 11pt,
  diagram(
    spacing: (13pt, 15pt),
    node((0, 0), hdr(t("步骤", "Step"))),
    node((1, 0), hdr(t("带余除法", "Division"))),
    node((2, 0), hdr(t("新的数对", "New pair"))),

    node((0, 1), step("①")),
    node((1, 1), eqn($1071 = 2 times 462 + 147$)),
    node((2, 1), pair($(462, 147)$)),

    node((0, 2), step("②")),
    node((1, 2), eqn($462 = 3 times 147 + 21$)),
    node((2, 2), pair($(147, 21)$)),

    node((0, 3), step("③")),
    node((1, 3), eqn($147 = 7 times 21 + 0$)),
    node((2, 3), pair($(21, 0)$)),

    edge((1, 1), (1, 2), "->"),
    edge((1, 2), (1, 3), "->"),
  ),
  result,
))
