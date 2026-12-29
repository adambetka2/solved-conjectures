# Tests of stronger claims

These are mathematical checks on proposed methods. They do not form part of the Lean proof or give a counterexample to Frankl's conjecture.

## Weighting by pairs

For $F=\{\varnothing,\{x\},\{x,a\},\{x,b\},\{x,a,b\}\}$ the numbers of pairs in each direction are $1,2,2$ respectively. The signed degrees $2d_F(i)-|F|$ are $3,-1,-1$. Weighting by the numbers of pairs gives sum $-1$. The point $x$ occurs in four of the five rows.

## A comparison using subtraction

Suppose $G$ is union-closed on $V$ and $D$ is a nonempty family of subsets stable under $Y\mapsto Y\setminus X$ for all $X\in G$. Write $p_i(G)=d_G(i)/|G|$. One proposed proof would find nonnegative point weights $w$ with

$$\sum_i w_i p_i(G)\ge\log_2 |G|,\qquad
\sum_i w_i p_i(D)\le\log_2 |D|\quad\text{for every such }D.$$

Taking $D$ to consist of complements of members of $G$ would imply Frankl's inequality. Here is why the proposal fails, even restricting $D$ to intersection-closed families.

Take $G$ to consist of the empty set and all subsets of a 31-point set containing a fixed point $x$. Partition the other 30 points into ten triples. For each triple $A$ take $D_A=2^A\cup\{A\cup\{x\}\}$. Each is stable under every required subtraction because any nonempty mask removes $x$. The inequality for $D_A$ says

$$5 w(A)+w_x\le 9\log_2 9.$$

Summing the ten inequalities and dividing by 10 gives $w_x+\tfrac12\sum_{j\ne x} w_j\le9\log_2 9<30$, using $9^9<2^{30}$. The left hand side for $G$ is $2^{30}/(2^{30}+1)$ times this expression, whereas $\log_2|G|>30$. In this example $x$ itself witnesses the conjecture. The proposed inequality permits the ten separate tests to charge the same coordinate repeatedly.

## A simultaneous obstruction in all projections

Let $e(F)=2\max_i d_F(i)-|F|$. The claim that some single projection has no larger $e$ already fails for the union closure of the cyclic translates of $\{0,1,2,5,6\}$ modulo 10, with $\varnothing$ adjoined. A direct count gives 42 rows with all columns of degree 29, and 37 projected rows with maximum degree 27. The excess rises from 16 to 17 in every direction.

A second example tests the stronger proposal of using the joint deletion criterion after projection to bring the excess back down. For $G$ obtained by projection put $g=\max_i d_G(i)$ and $h=e(G)-e(F)$. Deleting $h>0$ rows while lowering the maximum by $h$ would suffice. The sufficient condition in [joint_trim](../lean/Frankl/Obstruction.lean) need not hold in any direction.

Take six labels and use all 60 coordinates $(s,L)$ where $L$ is an unordered pair of labels missing $s$. For label $i$ define $B_i=\{(s,L):i\in L\}$ and $A_i=\{(s,L):i\in L\cup\{s\}\}$. Take all intersections of members of the six intervals $[B_i,A_i]$, including the empty intersection. Let $F$ consist of their complements.

Before taking complements, the single-label intervals contribute $6\cdot 2^{10}$ rows. Each label pair gives an interval with four compulsory and eight free coordinates. Each triple gives all subsets of the three coordinates whose labels are exactly that triple. Four labels have empty intersection of allowed coordinates. The one-label and two-label intervals are disjoint from one another and the triple intervals, as can be checked on the compulsory coordinates. Distinct triples share only the empty row. The total is

$$6\cdot 2^{10}+15\cdot 2^8+20\cdot7+2=10126.$$

Each coordinate is present before complementation in $2560+512+4+1=3077$ rows. Thus the original degree is 7049. By symmetry project off $f=(a,\{b,c\})$. This removes $512+2\cdot128+4=772$ duplicates, in the intervals indexed by $a,ab,ac,abc$ respectively. There are 9354 projected rows. The projected column counts after complementation are as follows.

| Degree | 6277 | 6533 | 6597 | 6789 | 6853 | 6917 | 6983 |
|---|---|---|---|---|---|---|---|
| Number of columns | 30 | 3 | 6 | 6 | 6 | 6 | 2 |

Thus $h=640$. At $t=189$, the set $T$ of points of projected degree greater than $g-h+t=6532$ is $A_a\setminus\{f\}$. Only 135 rows contain $T$. To count them before complementation keep only rows avoiding $T$. There are 64 choices in the interval indexed by $bc$, since two of its free coordinates are forbidden. There are seven nonempty rows from each of the ten triples avoiding $a$, and the empty row. Hence even the number of rows containing $T$ falls below $t$. This invalidates an unconditional use of the sufficient criterion. All original degrees here exceed half, so the example does not address the strict hypotheses of [Smallest.cut](../lean/Frankl/Cuts.lean).
