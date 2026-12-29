# lean-math-book 项目规则

本文件记录实现细节与约定。网站正文（尤其致谢页）只保留内容来源与许可，不写绘图工具、字体等技术细节。

## 插图

- 所有插图由 `figures/*.typ` 生成，公共样式在 `figures/lib.typ`，不要在正文里引用位图。
- 双语：每张图用 `#let t(zh, en)` 写两套文字，由 `--input lang=zh|en` 选择；任何中文字符都必须包在 `t(...)` 内，禁止在正文行里直接写死一种语言。
- 画法：有节点/箭头关系的图用 fletcher（`diagram` + `node` + `edge`）；需要坐标、曲线、函数图像、面积分割的图用 cetz（`canvas` + `plot`）。允许使用任意 Typst 包，但必须在本地编译通过并把包版本写进文件头。
- 微积分、分析类章节优先用曲线图（割线与切线、面积分割、部分和折线），不要用纯卡片堆叠代替。
- 写作同步配图：正文与图必须一起提交，先有图再写该节代码。新增章节至少配一张概括核心机制的图，图号用「图 8.1-1」形式并在正文里就近引用；不允许先留空图位、日后再补。
- 公式随文补：定义、命题、量词结构一律用 `$...$` 写出，不要只用中文描述；公式与该节正文同一次提交。
- 纸面—Lean 对照：每个证明小节给出「纸面证明」与「Lean 证明」的对照（并排小节或两列表格），逐句说明纸面推理对应哪条策略（`intro`、`apply`、`rw`、`exact` 等）；对照里的 Lean 代码必须能编译。
- 图内字体：`Noto Serif CJK SC`（中英正文）、`DejaVu Serif`（拉丁回退）、`DejaVu Sans Mono`（代码）；数学用 Typst 自带的 New Computer Modern Math，不要覆盖 `math.equation` 的字体。
- 页面宽度按内容收紧，不要用大页宽把图居中：渲染成 PNG 量测四边留白，左右控制在大约 6–10pt，上下约 8–10pt。fletcher 的 `spacing` 只需够放下箭头标签，不追求对称留白。
- 图注用语：优先自然语言加数学符号，不要堆反引号；确需标注代码时，图注里的行内代码按纯等宽灰字显示（无边框、无底色），不要出现红色小块或引号感。
- 渲染边界：原始 HTML 块（`<figcaption>`、`<p class="lede">`）里的 `$...$` 不会被 MathJax 处理，`**粗体**`/`*斜体*` 也不一定生效；`{: .lede }` 这种 attr_list 在本项目同样不生效。因此导语写成 H1 后的普通段落（CSS 用 `h1 + p` 选中），图注只用纯文本与 Unicode 符号，标题里不要放 `$...$` 或 `**`。
- 表格类内容容易溢出，必须渲染成 PNG 目检右边界。
- **生成的 SVG 提交入库**（`docs/zh/assets/figures/`、`docs/en/assets/figures/`）。GitHub Actions 没有这些字体，禁止在 CI 里重新生成插图。

## 构建

- 本地：`bash scripts/build.sh`（先 typst 编译两套 SVG，再 `mkdocs build --clean`）。
- CI：只运行 `mkdocs build --clean`，然后 `upload-pages-artifact` + `deploy-pages`。
- 改完插图必须重跑构建脚本，把 `figures/*.typ` 与生成的 SVG 一起提交。

## 双语内容

- 路径与文件名一一对应：`docs/zh/<dir>/<name>.md` ↔ `docs/en/<dir>/<name>.md`。
- 编号用「部分.章」：第一部分 1.1–1.2，第二部分 2.1，第三部分 3.1–3.3，第四部分 4.1–4.4，第五部分 5.1–5.2，第六部分 6.1–6.2，第七部分 7.1–7.2，第八部分 8.1–8.3，第九部分 9.1，第十部分 10.1，第十一部分 11.1，第十二部分 12.1，第十三部分 13.1（共十三部分、二十四章）；页内二级小节为 `3.1.1` 形式，图号为 `图 3.1-1` / `Figure 3.1-1`，正文跨章引用同步。
- 导航顺序：首页、八个部分、致谢与许可（放最后）。
- 代码块逐字一致，只翻译 `--` 注释；图号、表格结构、admonition 类型保持一致。
- 导航标题在 `mkdocs.yml` 的 `nav` 与 `nav_translations` 中同步维护。

## 样式

- 对齐 sphinx_rtd_theme：正文 Lato + Noto Sans CJK SC，15px / 1.6；标题 Roboto Slab + Noto Serif CJK SC（26 / 22 / 19px）；主色与链接 `#2980b9`；底色 `#fcfcfc`；文字 `#404040`；侧栏 300px、`#343131`；正文栏 800px；代码块 12px、`#f8f8f8`。
- Lato 与 Roboto Slab 自托管在 `docs/assets/fonts/`，经 `@font-face` 引入，不依赖 Google Fonts。

## 内容

- 不出现任何联系方式（邮箱、群、issue 邀请等）。
- 保留群论内容，作为类型类示例；Lean 基础放在第一部分（第 1–2 章）。
- 书中 Lean 代码需在该版本（Lean 4.36 / Mathlib 同版本）下通过检查。
