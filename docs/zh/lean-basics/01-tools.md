# 1.1 工具与第一个文件

<p class="lede">在写第一个证明之前，先把环境搭好。这一章的目标很小：装好 Lean，打开一个文件，让编辑器告诉你每一行的类型和结果。做到这一步，后面所有章节都只是往里加内容。</p>

## 1.1.1 你需要三样东西

Lean 不是一个装在系统里的「程序」，而是一套协作的三件套：

| 组成 | 作用 | 安装方式 |
| --- | --- | --- |
| Lean 编译器 | 检查文件、执行 `#eval`、生成错误信息 | 由 `elan` 管理 |
| 编辑器扩展 | 把编译器接进 VS Code，显示目标状态 | VS Code 扩展 `leanprover.lean4` |
| 一个项目目录 | 存放 `.lean` 文件与依赖声明 | `lake new` 生成 |

版本管理交给 `elan`：它像 `rustup`，让你在不同项目里用不同的 Lean 版本，而不会互相打架。

## 1.1.2 安装 Lean

在终端执行官方安装脚本：

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

安装完成后重开一个终端，确认版本：

```bash
lean --version
lake --version
```

`lean` 是编译器，`lake` 是 Lean 的构建工具兼包管理器（相当于 `cargo`）。两者都来自 `elan` 管理的工具链。

!!! tip "下载很慢怎么办"

    `elan` 默认从 GitHub 拉工具链。如果卡住，可以先设置代理环境变量再重试，或者直接下载对应版本的压缩包手动放进 `~/.elan/toolchains/`。国内镜像的可用性变化较快，这里不给具体地址，以免过期。

接着在 VS Code（或任何支持 LSP 的编辑器）里安装扩展 `leanprover.lean4`。装好后打开任意 `.lean` 文件，右下角会出现 Lean 的状态；把光标停在某个表达式上，会显示它的类型。

## 1.1.3 第一个文件

新建一个目录，用 `lake` 初始化：

```bash
lake new hello
cd hello
```

目录里会有一个以项目名命名的 `.lean` 文件。把它清空，写入下面四行：

```lean
#check 2 + 2
#eval 2 + 2
#check (fun x : Nat => x + 1)
#eval (2 + 3) * 4
```

保存文件，你应该在编辑器里看到两行类型、两个结果：

```text
2 + 2 : Nat
4
fun x => x + 1 : Nat → Nat
20
```

`#check` 问「这是什么类型」，`#eval` 问「把它算出来是多少」。这两个命令会陪你走完全书：它们是最便宜、也最有效的调试手段。

## 1.1.4 一个表达式是怎么算出来的

`#eval (2 + 3) * 4` 得到 `20`，因为 Lean 先算括号里的加法，再算乘法。任何表达式都可以画成一棵树：叶子是字面量，内部节点是运算，求值就是从叶子往根走。

<figure markdown="span">
  <img src="../assets/figures/f02-expr.svg" alt="表达式 (2 + 3) * 4 的语法树">
  <figcaption>图 1.1-1　表达式即语法树：先算叶子，再算根</figcaption>
</figure>

这张图解释了一个后面会反复用到的观点：**Lean 里的表达式没有「语句」的概念，只有「项」**。`2 + 3` 不是一条命令，而是一个值，它可以出现在任何需要 `Nat` 的地方。所谓「计算」，就是把这棵树不断化简，直到根节点是一个字面量。

由此可以写出第一个定义：

```lean
def square (n : Nat) : Nat := n * n

#eval square 7        -- 49
#check square         -- square : Nat → Nat
```

以及第一个定理：

```lean
example : square 3 = 9 := rfl
```

`rfl` 的意思是「两边化简后完全一样」。它能通过，是因为 `square 3` 会算成 `3 * 3`，再算成 `9`。把这条推理摊成两栏：

| 纸面推理 | Lean 策略 |
| --- | --- |
| $3 \times 3 = 9$，乘出来就知道 | 展开 `square` 的定义：`square 3` 化简成 `3 * 3`，再化简成 `9` |
| 两边化简后是同一个数，命题自然成立 | `rfl`——它只认这种定义相等 |

## 1.1.5 编辑—检查—反馈

写 Lean 的日常不是「一次性写对」，而是一个很短的循环：

<figure markdown="span">
  <img src="../assets/figures/f01-workflow.svg" alt="编辑、检查、反馈的循环">
  <figcaption>图 1.1-2　编辑—检查—反馈：每保存一次，Lean 就把整个文件重查一遍</figcaption>
</figure>

这个循环有三个值得注意的性质：

1. **检查是增量的**。编辑器只重查改动的部分，所以文件变大也不会明显变慢。
2. **错误位置精确到字符**。红波浪线通常指向真正出问题的最小片段，而不是整行。
3. **反馈不止有错误**。把光标放在 `by` 之后，信息面板会显示当前目标；这比读报错更有用。

## 1.1.6 读懂第一条报错

新手最容易卡住的地方不是不会写证明，而是看不懂报错。下面两条报错几乎每个人都会遇到：

```lean
-- 报错：failed to synthesize HAdd Nat Bool
#check 2 + true
```

```text
failed to synthesize instance
  HAdd Nat Bool ?m
```

它的意思是：`+` 需要两边类型相同（更准确地说，需要一个 `HAdd Nat Bool ?` 的实例），而 `Nat` 和 `Bool` 拼不到一起。**Lean 的加法不是万能的，它按类型分派**。

```lean
-- 报错：The rfl tactic failed. Possible reasons:
--        the goal is not a definitional equality.
example : 2 + 2 = 5 := rfl
```

`rfl` 只认「化简后完全相同」。`2 + 2` 化简成 `4`，而 `4` 不是 `5`，所以失败。这类错误说明：**你想用的手段和目标的强度不匹配**——要么目标写错了，要么该换一个更强的策略。

## 1.1.7 小结与练习

这一章没有数学，但建立了后面所有内容的前提：文件能编译、`#check` 能问类型、`#eval` 能算值、报错能读。

练习（都在一个空文件里完成，不需要 Mathlib）：

1. 定义 `cube (n : Nat) : Nat`，并证明 `cube 2 = 8`。
2. 用 `#check` 查看 `Nat.succ`、`Nat.add`、`Function.comp` 的类型，猜一猜它们做什么。
3. 故意写 `example : 3 * 3 = 10 := rfl`，读一遍报错，再用 `#eval` 验证正确答案。
4. 把 `#eval` 换成 `#reduce`，观察两者输出的差别，并想一想为什么会有差别。
