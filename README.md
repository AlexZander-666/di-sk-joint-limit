# A joint limit for eight initial runs on di-sk trees

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology.
Xiaojuan Luo is the corresponding author. Bowen Zuo provided the ideas, decisions and methods. AI assisted with programming and preparation of the manuscript.

For each positive size, sample uniformly from all signed ordered binary trees with opposite signs along every right edge. Read all eight statistics on this single tree. The reading order is preorder, inorder, postorder and breadth first, each with left priority followed by right priority. Each statistic counts positive vertices before the first negative vertex, or all vertices if every sign is positive.

[Theorem.lean](Lean/Theorem.lean) gives the joint claim and proof. The public entry point is `P306.joint_limit : P306.JointClaim`. Read [Trees](Lean/Trees.lean) for the traversal words, [Counts](Lean/Counts.lean) for the finite population, [Mass](Lean/Mass.lean) and [Limit](Lean/Limit.lean) for the laws, and [TV](Lean/TV.lean) for the distance convention. [QueryEval](Lean/QueryEval.lean) implements the exact evaluation in the quadratic field. [Cert](Lean/Cert.lean) computes rational intervals. The Lean proof uses no external certificate. The Python program is a separate implementation with a cache of subqueries.

## Reproduction

Install the Lean toolchain specified in [lean-toolchain](Lean/lean-toolchain). Run the following commands in a fresh checkout with access to the pinned dependencies.

```sh
cd Lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose Theorem
cd ../examples
python3 -IB verify.py
python3 -IB large_test.py
python3 -IB atom.py 1 1 0 0 0 0 1 1 --epsilon 1/10000000
```

An asterisk in quotes leaves a coordinate unrestricted. In the JSON output the exact pair represents the constant coefficient and the coefficient of the square root of two. The interval endpoints are rational strings. For very large JSON integers use a reader supporting arbitrary precision, as in [large_test.py](examples/large_test.py). The recursive Lean evaluator does not memoize intermediate answers. The proof gives mathematical termination and makes no machine resource guarantee.

## Related work and license

The conventions follow [Dong et al., Definition 1.2 and Table 1](https://arxiv.org/abs/2612.42685v1), with one more in the tree index than in its vertex count. Earlier finite identities appear in [Fu, Lin and Wang, Theorem 11](https://doi.org/10.37236/10484) and [Liu, version 2](https://doi.org/10.5281/zenodo.25619516). The joint limit is an extension considered here.

The [Apache License 2.0](LICENSE) applies to the original Lean and Python source. External dependencies retain their own licenses. The manuscript is separate from the code license.

## Manuscript and proof record

Read the [paper](paper/joint-traversals.pdf) or [LaTeX source](paper/joint-traversals.tex). Copyright 2026 Bowen Zuo and Xiaojuan Luo. The manuscript is included and may be distributed as part of this project and its catalogue with the authors' permission. No grant number is associated with this work.

Theorem 1 concerns the joint law, the two bounds, and exact evaluation. [The audit](Lean/Audit.lean) imports the full proof, checks the expanded top-level type and records 612 declarations, including the restart identity for arbitrary events. The [run record](verification/run.json) binds the source commit to the [build](verification/build.log), [kernel replays](verification/kernel.log) and [types and axioms](verification/import.log). Project modules were compiled from scratch in the recorded order using cached dependencies at the locked revisions. For one replay per module after building, run this from the Lean directory.

```sh
python3 -c 'import json,subprocess
for module in json.load(open("../verification/run.json"))["local_replay_modules"]:
    subprocess.run(["lake","env","leanchecker","--verbose",module],check=True)'
```

The finite symmetries cited in the paper describe earlier work. The joint limit proof does not depend on them. The numerical examples and their regression logs are separate from the Lean theorem.
