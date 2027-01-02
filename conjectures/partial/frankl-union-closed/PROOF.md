# Frankl's union-closed sets conjecture

**Partial result.** The [locked statement](lean/Frankl/Statement.lean) asks whether every finite family of distinct sets closed under pairwise unions, with at least one nonempty member, has a point in at least half the members. See the [statement and source](docs/statement.md) and [literature review](docs/literature.md).

[Frankl.conjecture_iff](lean/Frankl/Reduction.lean) reduces this to ruling out a smallest finite counterexample. One can retain a witness to nonemptiness and a distinguishing coordinate for each pair of members, including when some members are infinite. For the resulting finite family $F$ we minimize the number of members, then the number of points used. All auxiliary families use the same ambient type as $F$. The parameters $r,n,t,c$ are natural numbers.

Write $`F\vee G=\{A\cup B:A\in F,\ B\in G\}`$ and let $d_F(x)$ count the members containing $x$.

## Two families with complementary degrees

These [three criteria](lean/Frankl/CrossCriterion.lean) each quantify over two nonempty finite union-closed families $F,G$ of finite sets on a common ground. Neither must contain the empty set. For the first two assume $p_F(x)+p_G(x)\le 1$ for every point, where $p_F=d_F/|F|$ and $p_G=d_G/|G|$.

* [Frankl.conjecture_iff_cross](lean/Frankl/AbsorbingPair.lean) gives equivalence to $|F\vee G|^2\ge |F||G|$.
* [Frankl.conjecture_iff_absorption](lean/Frankl/AbsorbingPair.lean) gives equivalence to $|F|\le |G|$ whenever also $F\vee G\subseteq G$.
* [Frankl.conjecture_iff_equal](lean/Frankl/EqualDegrees.lean) gives equivalence to the following purely integral statement. If $|F|=|G|=m$ and $d_F(x)+d_G(x)=m$ at every point of $\bigcup F\cup\bigcup G$, then there are at least $m$ distinct unions in $F\vee G$.

[Frankl.PairCriterion.cross](lean/Frankl/CrossBound.lean) applies the preceding inequality to just two entries. Conversely, split any finite counterexample at a point of **maximum** degree into the omitting family $F$ and the containing family $G$. Then $|G|<|F|$, $F\vee G\subseteq G$ and even $d_F(y)+d_G(y)\le |G|$ for each $y$. This proves the reduction to absorbing pairs.

## One shared bit

For an equal pair write $C=F\vee G$ and $m=|F|=|G|$. [Frankl.conjecture_iff_bit](lean/Frankl/SharedBit.lean) equates the locked statement with the existence, **for every equal pair**, of an injection

$$F\hookrightarrow C\times\{0,1\}.$$

There is no restriction on the relation between the input and the union. One bit is available for the entire row, including when a row is a word of length $n$ on disjoint grounds. [Frankl.EqualPair.power](lean/Frankl/SharedBit.lean) preserves the hypotheses. A strict loss $|C|<m$ would give $2|C|^n<m^n$ for some positive $n$. The cross unions of the powers belong to $C^n$, so that power could have no such injection.

## Remaining implication

The injection for arbitrary equal pairs is open. The two layer estimates control different parts of the family. They do not rule out simultaneous losses in both layers.

The [detailed arguments](docs/union_inequalities.md) give the reductions by deletion, projection, entropy and products, the proof of the equal-degree reduction and the limits of local encoding. See also the [counterexamples to stronger claims](docs/obstructions.md).

## Reproduction

From the repository root with its pinned Lean toolchain and dependencies, run

```sh
lake build Frankl
sh scripts/run.sh Frankl conjectures/partial/frankl-union-closed/lean/Frankl none
sh scripts/run.sh Frankl.CommonUnions conjectures/partial/frankl-union-closed/lean/Frankl/Whole none
```

The [main audit](lean/Frankl/Audit.lean) includes the equivalences and the examples. The [whole-word audit](lean/Frankl/Whole/Audit.lean) covers the matching and layer arguments. Each script invocation checks the axioms and replays the export with `lake check --from-export` in paranoid mode.
