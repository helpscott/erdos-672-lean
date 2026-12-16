# Reproducing the proof

## Arithmetic statement

The [entry point](../Erdos672.lean) gives the inequality for all natural bases and positive coprime first terms and differences, with length at least four and exponent at least two. It has no hypothesis about the validity of another conjecture. The two last implications are particularly short.

1. [Next672.equivalent_last](../Next672/Remaining1.lean#L77) reduces the assertion to `Step672.NoPower 4 3`.
2. [Next672.four_cube](../Next672/KFour.lean#L102) proves this last case. The conclusion follows in [Complete.lean](../Next672/Complete.lean#L17).

In [KRational.lean](../Next672/KRational.lean#L44), one of the key local arguments proves that

$$
Y^2=X^6-3X^3W^3+9W^6,\quad 3\nmid W,\quad X\equiv2W\pmod{3}
\quad\Longrightarrow\quad X=2W
$$

for integers $X,W,Y$. The local hypotheses are necessary in the stated argument. The [English](erdos672-guide.pdf) and [Chinese](erdos672-zh.pdf) guides explain how the four-term case leads to this equation.

## Build from the repository

The toolchain file selects Lean 4.35.0-rc2, commit `11acb17ec6b07a8f9e9173e6845197929540936b`. The Lake manifest pins mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55`. You need Git, elan and a Linux Python 3.10+ installation with its standard library. Network access is needed for the initial toolchain and dependency downloads.

~~~bash
git clone https://github.com/helpscott/erdos-672-lean.git
cd erdos-672-lean
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
nice -n 10 lake exe cache get
nice -n 10 lake env python3 -u scripts/verify.py --jobs 2
~~~

The script verifies [the input manifest](../sources.sha256) before starting. It builds the proof under a new `.replay-*` directory. It ignores this project's existing Lake objects, requires all local imports to be present, and saves the compiler output for each module under `logs/`. It uses one Lean thread per compiler process. For lower memory usage, specify `--jobs 1`. Large finite certificates can take appreciable time even when compiler output is quiet.

There are 810 modules under `OAI`, 25 in the `Step672` namespace, 202 under `Next672` and one entry module. [Audit.lean](../Audit.lean) then verifies the public signature and reports the transitive axioms of 11 declarations. The [recorded output](../verification/modular-audit.txt) shows the result. The driver rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. Some files retain comments explaining the history of the development. The axiom report is the check for unresolved proof obligations.

To run a second kernel replay, set `CHECK_DIR` to the directory printed by the script. The following command uses its compiled proof objects and the pinned mathlib dependencies.

~~~bash
nice -n 10 lake env env CHECK_DIR="$CHECK_DIR" bash -c '
  set -eu
  export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
  export LEAN_PATH="$CHECK_DIR/lib:$LEAN_PATH"
  leanchecker --fresh -v Erdos672
'
~~~

## Single-file cross-check

The [release](https://github.com/helpscott/erdos-672-lean/releases/tag/v1.0.0) also includes the exact `Main.lean` used for a separate check against [the pinned Formal Conjectures task](https://github.com/conjectures-io/conjectures-tasks/tree/f5dab9b843c460bf946e0ec7b0e6ad2f2f739eb8/versions/fc-v2-erdos672-erdos-672-64e9d39fce601832c3dc4aea-formalized). The PDF line numbers and [block index](source-map.tsv) refer to that file. The two forms share the mathematical argument. Namespace changes, inlining and a different assembly of the last reductions mean that the source text is different.

| Meaning | Modular project | Single-file proof |
| --- | --- | --- |
| Indexed progression | `Erdos672.product_ne_power` | `Bounty.Next672.complete_product` |
| Finite-set form | `Next672.erdos_672_explicit` | `Bounty.Next672.erdos_672_explicit` |
| Four-term cube | `Next672.four_cube` | `Bounty.Next672.four_cube` |
| Task interface | Independent of the task | `Bounty.target` |

The single-file version expects the official header and footer. Adding them moves each line down by five. Its final theorem starts on line 139329 of `Main.lean`, corresponding to line 139334 of `Solution.lean`. The task specifies `weak.google.answer=always_true`. Applying the forward implication to `trivial` yields the positive universal conclusion. The separate indexed statement makes the mathematical sign unambiguous.

For this check, unpack `recheck-672.zip` from the release and enter the resulting `recheck-672` directory. The command `bash verify.sh` fetches the pinned dependencies, checks hashes and prepares the proof from the enclosed archive. For an offline run use `bash verify.sh --offline` with `VALIDATOR_DIR` set to [the validator checkout](https://github.com/conjectures-io/conjectures-validator/tree/122006919778163895802615208441b9333bbdd9), `TASKS_DIR` set to [the task checkout](https://github.com/conjectures-io/conjectures-tasks/tree/f5dab9b843c460bf946e0ec7b0e6ad2f2f739eb8), and `LEAN_PATH` containing only the matching external dependencies. The reported build used the offline driver and preinstalled dependencies.

The official source problem and challenge include placeholders. The checker compares their **types** to the candidate and inspects the **proof dependencies** of the candidate separately. The independent build reconstructed 271 modules and then compiled the reference challenge in isolation. It found 363 diagnostics marked as warnings in the combined solution, no errors, and no dependency of the final theorem on `sorryAx`.

The [axiom report](../verification/single-file-axioms.json) contains all 13 checks for this version. [Comparator excerpts](../verification/comparator.txt) record the offline development run of the [Lean comparator](https://github.com/leanprover/comparator/tree/32bd61da1d68fbaa310234964e9b820b03a0f82f) with the supplied configuration. A separate replay of `Solution` with `leanchecker --fresh` exited successfully. These checks were performed outside the service's production sandbox.

| Object | SHA-256 |
| --- | --- |
| Original proof body | `95582c15adc5a7ed1581efcd9e66149ca5bfd111227b48975b53eefddf508c75` |
| Assembled solution | `e0327243f9414caa883eac5ea46f1d62ec845d94d35c79ed9bd37dff9c59e2c8` |
| Canonical task type | `c445617cb40577954b07647947103591146b81f79e29b214a02745fc58e09a1a` |
