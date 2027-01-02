# Labelings that are affine on squares

## Question

Let $f$ assign to each vertex an element of an abelian group so that $f_x+f_y=f_u+f_v$ around every circuit $x,u,y,v$. Constants qualify. Call other solutions nontrivial. They are abelian analogues of the [rank-one forms](product_forms.md), and a nontrivial solution would produce matrices equal on the diagonals of every square.

The existing graphs both have nontrivial solutions. For $K_3\square K_3$ any sum of a row function and a column function works. For the graph on 243 vertices the coordinates in $\mathbb F_3^5$ work.

**Conjecture.** If $G$ is strongly regular with parameters $(99,14,1,2)$ then every solution in every abelian group is constant.

This is not proved. The status of each step is given below.

## Primes, on paper

Fix an edge $xu$ with third vertex $z$ and sum over its twelve squares. With $S=Af$ this gives $S_u+11f_x=S_x+11f_u$, so $(A-11)f=c\mathbf1$. Multiply by $A+12$ and use $A^2+A-132=-120I+2J$. Then $120f$ is constant. A nontrivial solution therefore gives one with values in $\mathbb Z/p$ for some $`p\in\{2,3,5\}`$.

## Neighborhoods, on paper

For $y\sim u$ outside the triangle, the square $x,u,y,v$ gives $f_y-f_u=f_v-f_x$. So the multiset of differences from $u$ to its neighbors equals the one from $x$, apart from the two entries in the triangle $xuz$.

## Patterns that remain

A program listed the possible counts of neighbor differences and discarded those inconsistent with the rule above, the class sizes and edge counts. **This is guidance and not a proof.** It exhausts local count patterns, which [rule 4.8](../../../AGENTS.md) excludes as a route to a theorem. A deductive argument is needed for this step.

| Prime | Patterns left | Obstruction |
| --- | --- | --- |
| 5 | none | |
| 2 | classes 45 and 54 | Excluded in Lean by `sign_split_false`, given its local structure. |
| 2 | classes 49 and 50, splitting into cells 28, 21, 8, 42 | The quotient matrix has trace 22. Eigenvalues 14 and three from $`\{3,-4\}`$ never sum to 22. |
| 3 | three classes of 33, each vertex on one triangle in its class and six meeting all classes | Bruck and Ryser type argument below. |

## The case of three classes

Let $M$ be the $33\times33$ adjacency matrix between two classes and $R$ the adjacency matrix of the eleven disjoint triangles in the first class. Counting common neighbors gives
```math
MM^t=5I-R+J .
```
The determinant is a square, so there is no contradiction from it. Over $\mathbb Q$ the right side is equivalent to $\langle3\rangle^{11}\oplus\langle1\rangle^{11}\oplus A_{11}$, and $A_{11}\oplus\langle3\rangle\cong I_{12}$. If it were equivalent to $I_{33}$, Witt cancellation would give $\langle3\rangle^{10}\cong I_{10}$. Since $\langle3\rangle^4\cong I_4$ this reduces to $\langle3\rangle^2\cong I_2$, which fails because 3 is not a sum of two rational squares. A separate exact computation of Hasse invariants gives $-1$ at 2 and at 3, against $1$ for the identity. The number eleven matters: this is where the parameters of $G$ enter.

## Next step

Replace the program by a deduction, starting with $p=3$, where the target is that every triangle is monochromatic or meets all three classes.
