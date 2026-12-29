# 致谢与许可

<p class="lede">本书不是从零开始的原创。它的章节骨架、若干例题与习题顺序来自已有的公开教材，这里逐项说明来源，以免读者误以为这些设计是我个人的发明。</p>

## 内容来源

### Mathematics in Lean

- 作者：Jeremy Avigad、Patrick Massot 等
- 仓库：[leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) 中的 `Mathematics_in_Lean` 部分，以及 [leanprover-community/mathematics_in_lean](https://github.com/leanprover-community/mathematics_in_lean)
- 许可：Apache License 2.0

本书的四部分结构与主要例题（蕴含与全称、存在与否定、合取析取、序列收敛）改编自该书。凡直接沿用其命题表述或证明思路之处，均在正文中尽量注明。本书对原书做了三处调整：删去原书中社区入口与联系群一类与数学无关的内容；把工具链、表达式与类型这些 Lean 基础提到最前面；把群论等代数结构内容并入「代数结构与泛化」一章，保留其数学论证，只压缩篇幅。

### Lean 中文社区译本

- 仓库：[Lean-zh/math-in-lean-zh](https://github.com/Lean-zh/math-in-lean-zh)
- 用途：术语译法参考（如 `tactic` 译作「策略」、`goal` 译作「目标」、`term` 译作「项」）

中文术语的处理原则是：首次出现时给出英文原词，之后只用中文，避免中英混排造成的阅读割裂。


## 许可

- 改编自 *Mathematics in Lean* 的部分：遵循 **Apache License 2.0**，原始版权归原作者所有。
- 本书新增的正文与插图：以 **CC BY 4.0** 发布，转载时请注明来源与链接。
- 书中 Lean 代码示例：以 **Apache License 2.0** 发布，可自由用于你自己的项目。

Apache-2.0 的完整文本见 [apache.org/licenses/LICENSE-2.0](https://www.apache.org/licenses/LICENSE-2.0)；仓库根目录的 `NOTICE` 文件记录了改编声明。
