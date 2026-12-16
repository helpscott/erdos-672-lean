# Erdős 第 672 题的 Lean 证明

[English](README.md) · [定理入口](Erdos672.lean) · [中文导读](docs/erdos672-zh.pdf) · [英文导读](docs/erdos672-guide.pdf) · [复核记录](docs/verification.md)

取首项 $a$ 和公差 $d$ 为正整数，且 $\gcd(a,d)=1$。任取整数 $k\ge 4$、$\ell\ge 2$ 和自然数 $y$，都有

$$
\prod_{i=0}^{k-1}(a+id)\ne y^\ell.
$$

这就是本仓库证明的 [Erdős 第 672 题](https://www.erdosproblems.com/672)。首项、公差、项数和指数均无上界。四项的下限很重要。三项等差数列 $1,25,49$ 的首项与公差互素，乘积却恰好是 $35^2$。

**在先工作。** [dawncx0825](https://github.com/dawncx0825) 已经公开了同一命题的[数学解答](https://github.com/TheJustinSunPrize/awards/pull/5834)和 [Lean 证明](https://github.com/TheJustinSunPrize/awards/pull/5838)。这里公开的是另一份由 AI 协助完成的证明，不主张首证。所用的开源结果及改动见[来源说明](NOTICE.md)。

## 从哪里读起

先打开 [Erdos672.lean](Erdos672.lean)。主定理 `Erdos672.product_ne_power` 直接给出上面的乘积不等式。[Complete.lean](Next672/Complete.lean#L17) 同时给出了下标乘积和有限集合两种形式。

证明可以从最后一步倒着读。[equivalent_last](Next672/Remaining1.lean#L77) 把一般情形归结为长度四、指数三。要证明这个归结，需要先完成长数列的估计和短数列的分类。

| 问题 | 对应的 Lean 文件 |
| --- | --- |
| 如何把指数约化到素数 | [指数整除与长度界](Step672/Statement.lean) |
| 算术张量几何用在哪里 | [构造二维度量](Step672/Frame.lean)和[应用谱不等式](Step672/Lift.lean#L63) |
| 无穷多个长度与指数如何归约 | [第一轮归约](Next672/Residual.lean)和[改进后的范围](Next672/Remaining154.lean) |
| 如何排除较短数列 | [平方情形](Next672/Remaining1.lean#L52)和[奇指数情形](Next672/Remaining8.lean) |
| 四项乘积为什么不可能是立方 | [带 3 进条件的六次曲线引理](Next672/KRational.lean#L44)和[四项立方证明](Next672/KFour.lean#L102) |

两份 PDF 的页脚行号对应[单文件版本 Main.lean](https://github.com/helpscott/erdos-672-lean/releases/download/v1.0.0/Main.lean)。阅读仓库中的分模块版本时，可按页脚提供的模块名查找。两个版本的定理名称对照见[复核记录](docs/verification.md)。

## 怎样复核

建议在安装了 elan、Git 和 Python 3.10 或更高版本的 Linux 环境中，从仓库根目录执行以下命令。

~~~bash
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
nice -n 10 lake exe cache get
nice -n 10 lake env python3 -u scripts/verify.py --jobs 2
~~~

项目固定 Lean 4.35.0-rc2 和 mathlib 的具体版本。[复核脚本](scripts/verify.py)先核对源码摘要，在新目录中编译 1,038 个证明模块，再运行 [Audit.lean](Audit.lean) 中的 11 项公理检查。主定理的传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。部分有限证书的编译开销较大，内存紧张时可将并发数设为 `--jobs 1`。

## 主要代码来源

本项目使用了 [OpenAI 的谱不等式形式化](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI)，并改编了 [D. Michael Piscitelli 的四项平方结果](https://github.com/herakles-dev/erdos672-four-squares-lean/tree/68adec55180c6103ac5511a5c91c84b25a5044f9)。详见[来源与许可](NOTICE.md)。
