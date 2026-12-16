# Erdős problem 672 in Lean 4

[中文说明](README.zh-CN.md) · [Theorem](Erdos672.lean) · [Proof guide (English)](docs/erdos672-guide.pdf) · [证明导读（中文）](docs/erdos672-zh.pdf) · [Verification](docs/verification.md)

Let $a,d$ be positive integers with $\gcd(a,d)=1$. For every $k\geq 4$, every integer $\ell\geq 2$ and every $y\in\mathbb{N}$,

$$
\prod_{i=0}^{k-1}(a+id)\ne y^\ell.
$$

This repository gives a Lean proof of [Erdős problem 672](https://www.erdosproblems.com/672). There is no upper bound on the length, the exponent or the terms. The lower bound on the length matters. For example, $1,25,49$ form a primitive progression with product $35^2$.

**Prior work.** An earlier [mathematical submission](https://github.com/TheJustinSunPrize/awards/pull/5834) and [Lean submission](https://github.com/TheJustinSunPrize/awards/pull/5838) by [dawncx0825](https://github.com/dawncx0825) cover the same statement. This is a separate, AI-assisted development. No priority is claimed. See [sources, changes and credits](NOTICE.md).

## The statement in Lean

~~~lean
import Erdos672

#check Erdos672.product_ne_power
#print axioms Erdos672.product_ne_power
~~~

[The entry point](Erdos672.lean) applies [`Next672.erdos_672`](Next672/Complete.lean#L17). The same file gives a finite-set version. The arithmetic proof uses Lean and mathlib without importing a conjecture statement as a hypothesis.

## Reproduce the proof

Use Lean **4.35.0-rc2** and the pinned mathlib in [lake-manifest.json](lake-manifest.json). With [elan](https://github.com/leanprover/elan), Git and Python 3.10+ on Linux, run these commands from the repository root.

~~~bash
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
nice -n 10 lake exe cache get
nice -n 10 lake env python3 -u scripts/verify.py --jobs 2
~~~

The [verification script](scripts/verify.py) checks source hashes, compiles all 1,038 proof modules in a fresh directory and runs [11 axiom checks](Audit.lean). The final theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. Use `--jobs 1` to reduce peak memory. The proof includes sizable finite certificates. See the [reproduction notes](docs/verification.md) for the exact checks and the separately tested single-file version.

## A path through the proof

Start with [the last reduction](Next672/Remaining1.lean#L77). It proves that the entire assertion is equivalent to excluding a cube for four terms. The difficult direction uses the bounds and case eliminations below.

| Step | Where to look |
| --- | --- |
| Reduce to prime exponents and control long progressions | [Divisibility and range bounds](Step672/Statement.lean) |
| Apply a spectral inequality from arithmetic tensor geometry | [Geometric setup](Step672/Frame.lean) and [spectral inequality](Step672/Lift.lean#L63) |
| Reduce to a finite list of length–exponent pairs | [Initial list](Next672/Residual.lean) and [sharper ranges](Next672/Remaining154.lean) |
| Eliminate the remaining squares and odd powers | [Square cases](Next672/Remaining1.lean#L52) and [odd exponents](Next672/Remaining8.lean) |
| Handle the four-term cube | [The sextic with a 3-adic constraint](Next672/KRational.lean#L44) and [the final contradiction](Next672/KFour.lean#L102) |

The two PDF guides explain the argument. Their line numbers refer to the [single-file source](https://github.com/helpscott/erdos-672-lean/releases/download/v1.0.0/Main.lean). In this repository, use the module names in the footers to locate the corresponding files.

## Sources

This proof uses [OpenAI's formalization of the spectral inequality](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI) and an adaptation of [D. Michael Piscitelli's four-term square result](https://github.com/herakles-dev/erdos672-four-squares-lean/tree/68adec55180c6103ac5511a5c91c84b25a5044f9). Source revisions, licensing, the role of AI and the relationship to the earlier solution are documented in [NOTICE.md](NOTICE.md).
