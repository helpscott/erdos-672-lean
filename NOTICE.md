# Sources and acknowledgments

## Prior solution

[dawncx0825](https://github.com/dawncx0825) published an earlier solution of the same problem in [PR 5834](https://github.com/TheJustinSunPrize/awards/pull/5834) and [PR 5838](https://github.com/TheJustinSunPrize/awards/pull/5838) on December 15, 2026 UTC. The [pinned theorem](https://github.com/dawncx0825/JSP-000546/blob/dd98d13275dcf6375532dc907b1ec586c449e864/lean/JSP546/Erdos672.lean#L18-L31) covers all positive coprime first terms and differences, every length at least four and every exponent at least two. We do not claim priority.

The two developments share upstream inputs. This repository does not import the earlier solution. For example, the treatment of the four-term cube here uses a [3-adic condition on a sextic](Next672/KRational.lean#L44). The earlier author's [notes](https://github.com/dawncx0825/JSP-000546/blob/dd98d13275dcf6375532dc907b1ec586c449e864/lean/README.md) describe a different local argument.

## Upstream code

- [OpenAI, math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI), revision `d8a83e95f2784780115951f4e26343f0de305676`. The [OAI](OAI) directory contains the 810 modules needed by the proof. The [port record](docs/mathlib-port.json) lists the mathematical source edits to four modules for this mathlib version. They concern finite generation and a logarithm simplification. The original notices, including credits for material based on mathlib, are retained. See [LICENSE-OpenAI](LICENSE-OpenAI).
- [CubicDescent](Next672/CubicDescent.lean) adapts the argument from OpenAI's `QuarticCube/Progression`, removing a parity restriction. [Sparse](Next672/Sparse.lean) adapts `Cyclic/FiberGlobal`. [Rational](Next672/Rational.lean) and [Weak](Next672/Weak.lean) adapt parts of `Cyclic/Rational`. See the individual module headers for the changes.
- [D. Michael Piscitelli, four terms and a square](https://github.com/herakles-dev/erdos672-four-squares-lean/blob/68adec55180c6103ac5511a5c91c84b25a5044f9/Erdos672/NoFourSquaresInAP.lean), revision `68adec55180c6103ac5511a5c91c84b25a5044f9`, copyright 2026 D. Michael Piscitelli. [Euler.lean](Next672/Euler.lean) adapts the result with narrower imports and compatibility edits. See [LICENSE-Euler](LICENSE-Euler).
- The optional single-file reproduction archive includes a subset of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/672.lean#L27-L39), its license and the hashes of the exact sources it uses. The task-specific files are fetched from the pinned [tasks](https://github.com/conjectures-io/conjectures-tasks/tree/f5dab9b843c460bf946e0ec7b0e6ad2f2f739eb8) and [validator](https://github.com/conjectures-io/conjectures-validator/tree/122006919778163895802615208441b9333bbdd9) repositories.

The license files above accompany their respective upstream materials. They do not make a separate licensing declaration for all the new material in this repository.

## Research process

OpenAI Codex assisted with mathematical derivation, generation and checking of finite certificates, Lean programming, debugging, verification and writing the guides. The formal claims can be checked against the source by following [the reproduction steps](docs/verification.md). The PDF guides are explanatory accounts of the proof.
