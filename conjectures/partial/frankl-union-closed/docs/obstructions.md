# Tests of stronger claims

These are mathematical checks on proposed methods. They do not form part of the Lean proof or give a counterexample to Frankl's conjecture.

## Weighting by pairs

For $`F=\{\varnothing,\{x\},\{x,a\},\{x,b\},\{x,a,b\}\}`$ the numbers of pairs in each direction are $1,2,2$ respectively. The signed degrees $2d_F(i)-|F|$ are $3,-1,-1$. Weighting by the numbers of pairs gives sum $-1$. The point $x$ occurs in four of the five rows.

## A comparison using subtraction

Suppose $G$ is union-closed on $V$ and $D$ is a nonempty family of subsets stable under $Y\mapsto Y\setminus X$ for all $X\in G$. Write $p_i(G)=d_G(i)/|G|$. One proposed proof would find nonnegative point weights $w$ with

$$
\sum_i w_i p_i(G)\ge\log_2 |G|,\qquad
\sum_i w_i p_i(D)\le\log_2 |D|\quad\text{for every such }D.
$$

Taking $D$ to consist of complements of members of $G$ would imply Frankl's inequality. Here is why the proposal fails, even restricting $D$ to intersection-closed families.

Take $G$ to consist of the empty set and all subsets of a 31-point set containing a fixed point $x$. Partition the other 30 points into ten triples. For each triple $A$ take $`D_A=2^A\cup\{A\cup\{x\}\}`$. Each is stable under every required subtraction because any nonempty mask removes $x$. The inequality for $D_A$ says

$$5 w(A)+w_x\le 9\log_2 9.$$

Summing the ten inequalities and dividing by 10 gives $w_x+\tfrac12\sum_{j\ne x} w_j\le9\log_2 9<30$, using $9^9<2^{30}$. The left hand side for $G$ is $2^{30}/(2^{30}+1)$ times this expression, whereas $\log_2|G|>30$. In this example $x$ itself witnesses the conjecture. The proposed inequality permits the ten separate tests to charge the same coordinate repeatedly.

## A simultaneous obstruction in all projections

Let $e(F)=2\max_i d_F(i)-|F|$. The claim that some single projection has no larger $e$ already fails for the union closure of the cyclic translates of $`\{0,1,2,5,6\}`$ modulo 10, with $\varnothing$ adjoined. A direct count gives 42 rows with all columns of degree 29, and 37 projected rows with maximum degree 27. The excess rises from 16 to 17 in every direction.

A second example tests the stronger proposal of using the joint deletion criterion after projection to bring the excess back down. For $G$ obtained by projection put $g=\max_i d_G(i)$ and $h=e(G)-e(F)$. Deleting $h>0$ rows while lowering the maximum by $h$ would suffice. The sufficient condition in [joint_trim](../lean/Frankl/Obstruction.lean) need not hold in any direction.

Take six labels and use all 60 coordinates $(s,L)$ where $L$ is an unordered pair of labels missing $s$. For label $i$ define $`B_i=\{(s,L):i\in L\}`$ and $`A_i=\{(s,L):i\in L\cup\{s\}\}`$. Take all intersections of members of the six intervals $[B_i,A_i]$, including the empty intersection. Let $F$ consist of their complements.

Before taking complements, the single-label intervals contribute $6\cdot 2^{10}$ rows. Each label pair gives an interval with four compulsory and eight free coordinates. Each triple gives all subsets of the three coordinates whose labels are exactly that triple. Four labels have empty intersection of allowed coordinates. The one-label and two-label intervals are disjoint from one another and the triple intervals, as can be checked on the compulsory coordinates. Distinct triples share only the empty row. The total is

$$6\cdot 2^{10}+15\cdot 2^8+20\cdot7+2=10126.$$

Each coordinate is present before complementation in $2560+512+4+1=3077$ rows. Thus the original degree is 7049. By symmetry project off $`f=(a,\{b,c\})`$. This removes $512+2\cdot128+4=772$ duplicates, in the intervals indexed by $a,ab,ac,abc$ respectively. There are 9354 projected rows. The projected column counts after complementation are as follows.

| Degree | 6277 | 6533 | 6597 | 6789 | 6853 | 6917 | 6983 |
|---|---|---|---|---|---|---|---|
| Number of columns | 30 | 3 | 6 | 6 | 6 | 6 | 2 |

Thus $h=640$. At $t=189$, the set $T$ of points of projected degree greater than $g-h+t=6532$ is $`A_a\setminus\{f\}`$. Only 135 rows contain $T$. To count them before complementation keep only rows avoiding $T$. There are 64 choices in the interval indexed by $bc$, since two of its free coordinates are forbidden. There are seven nonempty rows from each of the ten triples avoiding $a$, and the empty row. Hence even the number of rows containing $T$ falls below $t$. This invalidates an unconditional use of the sufficient criterion. All original degrees here exceed half, so the example does not address the strict hypotheses of [Smallest.cut](../lean/Frankl/Cuts.lean).

## Intersections of several rows

For a family of distinct sets on a finite ground, write $d(I)$ and $e(I)$ for the numbers of rows containing and disjoint from $I$. Put

$$D_k=\sum_{X_1,\ldots,X_k\in F}\big(d(X_1\cap\cdots\cap X_k)-e(X_1\cap\cdots\cap X_k)\big).$$

For a union-closed family, $D_1\ge 0$ by adjoining the first row to each row disjoint from it. Nonnegativity for arbitrarily large $k$ for each fixed family would suffice to prove Frankl's conjecture. Indeed, identify equal nonempty columns and drop unused points. If every degree is below half, let $g$ be the largest degree and $v$ a point attaining it. At least $g^k-(n-1)(g-1)^k$ tuples intersect in $`\{v\}`$, where $n$ is the number of points. Each singleton contributes at most $-1$. At most $\binom{n}{2}(g-1)^k$ tuples intersect in two or more points. Their individual contributions are at most $|F|$. The empty intersection contributes zero.

The stronger assertion $D_k\ge 0$ for every family fails for each fixed $k\ge 3$. Take four labels and $t$ copies of each ordered pair $(r,s)$ of distinct labels. For each label $a$ take the entire interval of rows that contain every coordinate with $s=a$, omit all those with $r=a$, and are free on the rest. Take the union closure of these four intervals and adjoin the empty row.

There are ten intervals of width $6t$ covering the nonempty rows. Besides the original four, the six two-label unions have all coordinates with $s$ in the label pair compulsory and the rest free. This follows by taking the union of the lower and upper endpoints respectively. Unions using additional labels are already covered by these intervals. Different one-label intervals are disjoint, and each is disjoint from every two-label interval. For example, a two-label interval requires some coordinate whose first index is the one-label index. Two distinct two-label intervals intersect in at most $2^{3t}$ rows.

Count the signed contributions on ordered $(k+1)$-tuples with $I=X_1\cap\cdots\cap X_k$ and last row $Y$. A positive contribution requires $\varnothing\ne I\subseteq Y$. All rows must be nonempty. Assign one of the ten intervals to each position. If the first $k$ positions include all four one-label intervals, then $I$ is empty. Otherwise take a label $r$ whose one-label interval is absent. Choose $s\ne r$ outside the one or two labels of the last interval. In each copy of $(r,s)$, independent uniform choices from the assigned intervals have probability at least $2^{-(k+1)}$ to put this coordinate in $I$ and omit it from $Y$. Copies are independent. With $M=2^{6t}$ the total positive contribution is therefore at most

$$10^{k+1} M^{k+1} (1-2^{-(k+1)})^t.$$

For a lower bound on the negative contribution, fix a list of the first $k$ intervals using exactly three distinct one-label intervals and take the fourth for $Y$. Then $I\cap Y=\varnothing$. For $r$ the omitted label and any $s\ne r$, each copy of $(r,s)$ has probability at least $2^{-k}$ to be in $I$. These choices give at least $M^{k+1}(1-(1-2^{-k})^t)$ negative contributions. Hence $D_k<0$ for large $t$ depending on $k$. The family itself has each frequency tending to $13/20$ by counting the ten intervals and bounding their overlaps. This argument leaves open a bound for $k$ growing with the ground or the family.

## Charging only new points

For a point $v$, pair off the rows $`A,A\cup\{v\}`$ whenever possible, where $v\notin A$. Call an unpaired omission a deficit and an unpaired occurrence a credit. One way to prove the conjecture would be to choose weights $w_v\ge 0$ summing to one and pay each deficit $(X,v)$ of weight $w_v$ from credits $(Y,j)$ of capacity $w_j$. The following restriction fails even with divisible payments and arbitrary supersets. Require $`X\cup\{v\}\subseteq Y`$ and $j\in Y\setminus X$. [Long's charging proof for linear systems](https://hexagonmath.org/pdf/2612.01186v1#page=2) uses new points in minimal extensions under a sufficient condition on the generators.

Take a simple 4-regular graph with no triangles or quadrilaterals. For example take two copies of $\mathbb Z/13$ and join a left vertex $a$ to each right vertex $a+d$ for $`d\in\{0,1,3,9\}`$. The twelve nonzero ordered differences are distinct. Use the edges as points and take all unions of vertex stars, including the empty union.

Fix an edge $v=ab$. The two stars minus $v$ form disjoint triples $P,Q$. Keep every edge outside $`\{v\}\cup P\cup Q`$ present. With $v$ absent, every subset of $P\cup Q$ is possible. Take the stars at distance at least two from $`\{a,b\}`$, then the stars of the desired neighbours. No two of the six neighbours are adjacent, by the cycle restrictions. With $v$ present the possible subsets are exactly those containing $P$ or $Q$.

Thus there are $7^2=49$ deficits at $v$ in this section. Any allowed payment must stay in the section. The edge $v$ never gives an unpaired credit there. Only points of the unique complete triple can give credits, when the other triple is incomplete. Each of the six neighbours can therefore give at most seven credits. Summing over $v$, a point belongs to six such triples. The total capacity available is at most $42\sum_j w_j$, whereas the debt is $49\sum_v w_v$. This disproves the restriction. Payments using points already present, or applying a different pairing, are outside this calculation.

## Entropy after an independent intersection

Let $Y$ be uniform on a nonempty intersection-closed family $D$ and let $Z$ be an independent random member with every inclusion probability exactly $1/2$. Consider the proposed inequality

$$\mathbb E_y H(Z\cap y)\le \tfrac12\log_2 |D|.$$

Here and below entropy is in bits. This inequality fails. The following construction separates observing an arbitrary projection from counting the information added by successive coordinates.

Start with $`D_0=\{\varnothing,a,ab,ac,abc\}`$, writing strings for sets. Give $Z_0$ these five values with probabilities $(3,1,2,2,4)/12$. The inclusion probabilities are $3/4,1/2,1/2$. For the five choices of $y$ in order, the entropies of $Z_0\cap y$ are $0,h(1/4),3/2,3/2,3-h(1/4)$, where $h$ is binary entropy. Their mean $6/5$ exceeds $\tfrac12\log_2 5$.

For a balanced example take $n=300$ copies of $D_0$ on disjoint coordinates. In each copy replace $a$ by nine coordinates. For any row of the product and any set $`R\subseteq\{1,\ldots,9\}`$, encode each present $a$ by the copies indexed by $R$, using the **same** $R$ in all $n$ factors. Let $D$ be all encodings. Intersecting two such rows intersects the underlying rows and the index sets, so $D$ is intersection-closed and $|D|\le 2^9 5^n$.

Encode $n$ independent copies of $Z_0$ using a common independent uniform six-element set $T$ of indices. The resulting $Z$ has all marginals $1/2$. A nonempty $R$ encodes the entire product injectively. Two different nonempty choices of $R$ share only the empty encoded row. The choice $R=\varnothing$ gives extra rows when a leaf is present. The upper bound on the denominator includes them.

For each nonempty $R$, sum the entropies of the observations over its $5^n$ encoded rows. Conditioning the observation on $T$ gives a lower bound. If $T\cap R\ne\varnothing$, decoding gives exactly the original observation in every factor. Otherwise at most one bit per factor is lost. Averaged over the 511 nonempty choices of $R$, the probability of missing $T$ is $7/511=1/73$. The multiply counted empty row has entropy zero. Consequently

```math
\mathbb E_y H(Z\cap y)\ \ge\ \frac{511}{512}\,n\left(\frac65-\frac1{73}\right)>\frac92+\frac{7n}6 > \tfrac12\log_2 |D|,
```

using $5^3<2^7$. The estimate uses the upper bound for the denominator and only the rows with nonempty $R$ for the numerator. The inequality for observations does not follow from the balance and intersection hypotheses.

## Why the first family needs closure

The [projection inequality](../lean/Frankl/ProjectionEntropy.lean) would be false if intersection closure of $D$ were replaced by closure under the prescribed masks in $Z$, even for masks balanced on the entire ground.

Take a positive integer $k\ge 6$. Use $24k$ coordinates $W$ partitioned into $8k$ triples and two auxiliary blocks of $9k$ coordinates each. The masks in $Z$ take any subset of $W$ together with exactly one entire auxiliary block. Every coordinate occurs half the time, and the projected mask on $W$ has entropy $24k$ bits.

Include in $D$ every row with at least two points in each triple and arbitrary choices in both auxiliary blocks. Include also all rows missing an entire auxiliary block, with no restriction on $W$. Every intersection with a mask misses a block. But intersecting two first-kind rows with both blocks full can leave just one point in a triple.

There are $4^{8k}2^{18k}=2^{34k}$ first-kind rows, with average $18k$ points of $W$. The additional rows number at most $2\cdot 2^{33k}$. Thus for a uniform row $A$,

$$\mathbb E|A\cap W|\ge \frac{18k}{1+2^{1-k}} > 17k+\tfrac12\ge \tfrac12\log_2|D|.$$

Since $D\wedge Z\subseteq D$, the proposed extension would give the reverse inequality.

## Arbitrary probability weights in the determinant comparison

For an intersection-closed family $D$ write $C_P(Y)$ for the [sum of squared Möbius values divided by intersection masses](union_inequalities.md#a-determinant-bound-on-inclusion-intervals) using positive probability weights $P$. The theorem controls $\prod_Y P(Y)C_P(Y)$, with one factor per distinct row.

A possible converse would say that if all coordinates have probability strictly above half then

$$\sum_Y P(Y)\log(P(Y)C_P(Y))\ge 0.$$

This fails. Let $D$ be a full cube on $n>4$ points with top $V$, followed by two successive new tops $C$ and $T$, each adjoining one fresh point. Give $C,T$ masses $1/8,5/8$. Add mass $1/n$ at $V$ and distribute the remaining $\lambda=1/4-1/n$ over the original cube by independent bits of probability $p=1/4$. Every inclusion probability is at least $5/8$.

For $Y\subseteq V$, the lower interval is Boolean. Each intersection mass is at least its contribution from the product law, so $C_P(Y)\le \lambda^{-1}(p(1-p))^{-|Y|}$. For $Y\ne V$ this gives $P(Y)C_P(Y)\le(1-p)^{n-2|Y|}$. Summing their weighted logarithms gives at most $\lambda n(1-2p)\log(1-p)+O(np^n)$. This is negative of order $n$.

At $V$ the logarithm is at most $O(n)$ and the probability is $O(1/n)$. For either new top the only nonzero Möbius values are at that row and its predecessor. Thus $P(C)C_P(C)\le 1/6+n/8$ and $P(T)C_P(T)=6$. The entire sum is negative for large $n$. The extra mass on the two upper rows is essential to this construction. It does not give a violation for the uniform distribution.

## Products of balanced families

Even if two finite families $A,B$ are both balanced on every coordinate, the inequality $|A\wedge B|^2\ge |A||B|$ can fail. The operation takes all distinct pairwise intersections.

Use two sides of five groups each, with eight positions in each group. Take the whole cube as $A$. For a row of $B$ choose the first side or the second side. On that side include all but one position in each group, choosing the missing position independently. On the other side include just one position in each group, using the same index throughout those five groups.

Each coordinate occurs with probability $(7/8+1/8)/2$ for a uniform row. We have $|A|=2^{80}$ and $|B|=2\cdot8^6=2^{19}$. The intersections form the lower shadow of $B$, meaning all subsets of its members. For a fixed side and a fixed shared index there are at most $2^{40+5}$ such sets. Thus $|A\wedge B|^2\le 2^{98}<2^{99}=|A||B|$. Taking the intersection closure of $B$ leaves its lower shadow unchanged, but also changes its uniform law. The example uses a balanced $B$ without intersection closure.

## Mixtures preserved by deletions

Consider a family $D$ of masks and a random choice of a nonempty intersection-closed family $B$, with $B\wedge D\subseteq B$ for every choice. Even if every coordinate has probability above half when we first choose $B$ and then a uniform row in $B$, it need not follow that $\mathbb E\log |B|\ge\log|D|$.

Use 1000 positions and let $D$ consist of the full set and all subsets of size at most 100. Choose a uniformly random permutation, let $S$ be the first 730 positions and $T$ the first 290. Take for $B$ all subsets of $S$ of size at most 100 together with the whole interval $[T,S]$. Intersections preserve the family, and masking with a proper member of $D$ gives a set of size at most 100 in $S$.

Write $a=\sum_{j=0}^{100}\binom{730}{j}$. Then $a<2^{417}$ and $|D|>2^{464}$, by the binomial sums. For example $a\le \binom{730}{100}/(1-100/631)$ by the ratio of successive terms, and $|D|\ge\binom{1000}{100}$. We have $|B|=a+2^{440}<|D|$. The mean row size within the interval is $290+440/2=510$, hence the overall mean exceeds $510\cdot 2^{440}/(2^{440}+2^{417})>500$. All positions have the same frequency by permutation symmetry. This rules out the proposed size comparison under this averaging. The mixture does not have the constraint of equal total weight on each row of a given closed family.

## Testing only one point in a mixture

Take four points $`V=\{x,a,b,c\}`$. In the notation of the [product form](union_inequalities.md#a-quadratic-form-on-subfamilies), consider a law on blocks in the power set. Put probability $1/10$ on $`D=2^V\setminus\{\{x\}\}`$, probability $299/1000$ on each $`B_j=\{\{j\},\{j,x\}\}`$ for $j=a,b,c$, and probability $3/1000$ on $`C=\{V\}`$. These blocks are union-closed. Drawing a block and then a uniform row gives probability $7/150+897/2000+3/1000<1/2$ at $x$ and $8/150+299/1000+3/1000<1/2$ at each other point.

For a block $A$ varying at $x$ let $A_0,A_1$ be its two sections and $p=|A_1|/|A|$. The first variation for the split at $x$ requires
```math
\mathbb E_B \left[\log_2 |A\vee B|-(1-p)\log_2|A_0\vee B|-p\log_2|A_1\vee B|\right]\le \tfrac12 h(p),
```
where $h$ denotes binary entropy in bits.

For $A=B_j$ the bracket is $1/2$ for the three partners $B_k$ and for $D$, since adjoining $j$ to $D$ gives the full cube above $j$. For $C$ it is zero. For $A=D$ one has $p=7/15$ and the three values against $B_j,D,C$ are $p,-p\log_2 p,0$. The expected value is less than $h(p)/2$. Indeed $-\log_2 p<11/10$ by $(15/7)^{10}<2^{11}$, so the expectation is less than $1.007p$. Concavity gives $h(p)\ge (2/15)h(1/4)+13/15> 29/30$ using $h(1/4)>3/4$, and $1.007p<29/60$.

Thus every split at this one point passes its strict first-variation test. The other points do not have this property. This law does not give a uniform distribution on the rows of its support. It is not a feasible minimizer of the row-constrained problem.

## Maximal shattered sets and minimal hitting sets

A family shatters $W$ when its traces on $W$ are all subsets of $W$. For every $\varepsilon>0$ there is a separating union-closed family $F$ containing the empty set in which **every** inclusion-maximal shattered set has mean point frequency below $\varepsilon$. This also holds for every inclusion-minimal hitting set of the nonempty rows. The example has abundant points.

Here is a construction in complements. Choose $k\ge 3$ and take $k$ disjoint groups of $k^2$ points, each partitioned into $k$ blocks of size $k$ indexed by $j=1,\ldots,k$. Call their union $H$. Take a disjoint set $L$ of $k2^{k^3}$ labels, equally divided among the same $k$ indices. Define an intersection-closed family $D$ on $H\cup L$ by the following rows.

* With no labels use every subset of $H$.
* With all labels use any union of whole groups.
* With just one label of index $j$, choose independently in each group either the empty set or a set containing every point outside block $j$ in that group.

Intersections of rows with distinct single labels have no labels. With one fixed label the group choices are closed under intersections. Intersecting with a row containing all labels preserves or clears each group. This proves closure. The complements $F$ contain the empty set. Singletons of all points occur in $D$, so the columns are distinct.

There are $k2^{k^3}(1+2^k)^k$ rows with a single label. The other $2^{k^3}+2^k$ rows have fraction at most $2/k$. On a uniform row with a single label a point of $H$ is present with probability
```math
\frac{2^k}{1+2^k}\left(1-\frac{1}{2k}\right).
```
Thus its frequency in $F$ is at most $2/k+2^{-k}+1/(2k)$. The labels themselves are present in almost every row of $F$ as $k$ grows.

Shattering is unchanged by complementation. No three labels are shattered, since two of them cannot occur without the third in $D$. Any shattered set avoiding a group can be enlarged by one point from that group. For every witnessing row, that group can be set to empty or full without changing any other point. Consequently a maximal shattered set has size at least $k$ and contains at most two labels. Its mean frequency in $F$ is at most $2/k+2^{-k}+1/(2k)+2/k$, tending to zero.

Every minimal hitting set of the nonempty rows of $F$ has a private singleton trace for each of its points. Unions and the empty row supply all traces. Only the empty row has empty trace on this hitting set, so no additional point can be shattered together with it. This proves the second assertion.
