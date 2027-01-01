# Lifting triangle labels

For [Conway's graph](../PROOF.md) let $c$ take values in an arbitrary abelian group and suppose the labels on every triangle sum to zero. The aim is to bound the exponent of these labelings via the adjacency identity, and to decide whether any nonzero [binary word](archive/binary_incidence.md) lifts to a triangle labeling modulo four. This tests whether a loss of rank in reduction persists at the next precision.

[`TriangleLifts.lean`](../lean/Conway99/TriangleLifts.lean) gives three statements in `Conway99.Cells` for every finite simple graph with `G.IsSRGWith 99 14 1 2`.

* `TriangleZero.exponent` gives $90c(x)=0$ at every vertex.
* `mod_four_kernel` identifies each solution modulo four with twice a unique binary word in `binaryCode G`, and conversely.
* `no_binary_lift` gives zero at every vertex under reduction from four to two.

Let $A$ act by summing over neighbors. The seven triangles at $x$ partition its neighbors into pairs, so $Ac=-7c$. Write $S=\sum_xc(x)$. Applying the [pair identity](../lean/Conway99/AdjacencyRigidity.lean) $A^2=12I-A+2J$ gives
```math
49c(x)=19c(x)+2S.
```
Thus $30c(x)=2S$ is constant. Sum this equality over a triangle through $x$ to get $90c(x)=0$. Modulo four this leaves only 0 and 2. Dividing those representatives by two identifies the equations with binary parity.

The motivation is the distinction between size and divisibility in [OpenAI's arithmetic tensor geometry](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L432-L514). Its shared-index tensor and approximation hypotheses are absent here. The proof uses the graph identity directly. Likewise the [determinant formula for forests](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L846-L865) gives no formula for a cyclic graph of constraints.

This rules out a strategy that requires lifting an existing nonzero parity word while preserving all triangle equations. It does not rule out such a word at the binary level, force a word to exist, or decide graph existence. Build with `lake build +Conway99.TriangleLifts`.
