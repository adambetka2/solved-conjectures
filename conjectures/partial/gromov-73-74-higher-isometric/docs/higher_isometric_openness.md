# Higher-Order Isometric Maps and Intrinsic Quotient Fundamental Forms (Gromov Questions 73–74)

## 1. Exact Statement and Primary Source

Primary source: M. Gromov, *Geometric, Algebraic, and Analytic Descendants of Nash Isometric Embedding Theorems*, Bull. Amer. Math. Soc. (N.S.) **54** (2017), no. 2, 173–245, pp. 66–67 (`https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67`), **Higher Isometric Immersion Problem**, Questions 73–74.

For integers $n \ge 1$ and $m \ge 1$, let $s_{n,d} = \binom{n+d-1}{d}$ be the dimension of symmetric $d$-tensors on $\mathbb{R}^n$, and define the sharp $m$-th order threshold

$$Q(n, m) = \sum_{j=1}^m s_{n, 2j} = \sum_{j=1}^m \binom{n + 2j - 1}{2j}.$$

For a smooth map $f : \mathbb{R}^n \to \mathbb{R}^q$, consider:

1. **Fixed-coordinate $m$-th order metric operator $\Psi_m$**: for each $j \in \{1, \dots, m\}$ and symmetric $2j$-index $t \in \mathrm{Sym}^{2j}(\mathrm{Fin}\, n)$,
   $$\Psi_m(f)(x)_{(j, t)} = \frac{1}{(2j)!} \sum_{\sigma \in S_{2j}} \left\langle \partial_{t_{\sigma(0)}\cdots t_{\sigma(j-1)}} f(x),\; \partial_{t_{\sigma(j)}\cdots t_{\sigma(2j-1)}} f(x) \right\rangle.$$
2. **Intrinsic $m$-th order orthogonal-quotient fundamental form operator $\Omega_m$** (Gromov's $G^\circ = \mathrm{sym}^\oplus (D^{[m]} f)^*(H)$ on p. 67): for each $j \in \{1, \dots, m\}$, let $P_{j-1}(x)$ be the orthogonal projection in $\mathbb{R}^q$ onto the osculating subspace spanned by all partial derivatives $\partial^\alpha f(x)$ with $1 \le |\alpha| \le j - 1$, and set
   $$\Omega_m(f)(x)_{(j, t)} = \frac{1}{(2j)!} \sum_{\sigma \in S_{2j}} \left\langle (I - P_{j-1}(x))\partial_{t_{\sigma(0)}\cdots t_{\sigma(j-1)}} f(x),\; (I - P_{j-1}(x))\partial_{t_{\sigma(j)}\cdots t_{\sigma(2j-1)}} f(x) \right\rangle.$$

We lock and prove the following theorems for **every** $n \ge 1$ and **every** $m \ge 1$:

- **Theorem 1 (Exact quadraticity and sharp lower bound for $\Psi_m$ and $\Omega_m$)**:
  1. $\Psi_m(f + u) = \Psi_m(f) + D\Psi_m(f)[u] + \Psi_m(u)$ identically for all smooth $f, u$.
  2. If $q \le Q(n, m)$, then near any point $x_0 \in \mathbb{R}^n$, the linearization $D\Psi_m(f)$ at any smooth map $f$ has no linear differential right inverse with smooth coefficients.
  3. If $q \le Q(n, m)$, then near any point $x_0 \in \mathbb{R}^n$, the linearization $D\Omega_m(f)$ at any smooth $(m-1)$-free map $f$ has no linear differential right inverse with smooth coefficients (in particular resolving the previously open lower bound for $\Omega_2$).
- **Theorem 2 (All-points simultaneous openness of $\Psi_m$ and $\Omega_m$ on $\mathbb{R}^n$)**:
  If $q > Q(n, m)$, there exist a finite order $d$, a single smooth differential right inverse $M$ of $D\Psi_m$ on an open jet domain, and a strong-generic (open and dense in the strong Whitney $C^\infty$ topology) set $\mathcal{U} \subset C^\infty(\mathbb{R}^n, \mathbb{R}^q)$ of $m$-free maps such that for every $X \in \mathcal{U}$, all $d$-jets of $X$ lie in $M.\mathrm{domain}$, and BOTH $\Psi_m$ and $\Omega_m$ are uniformly compactly open at $X$ for all compact $K \subset \mathrm{int}\, L \subset \mathbb{R}^n$.
- **Theorem 3 (Periodic openness of $\Psi_m$ and $\Omega_m$ on the flat torus $T^n$)**:
  If $q > Q(n, m)$, there is a $C^\infty$-open and dense set $\mathcal{U}_{\mathrm{per}}$ of $\mathbb{Z}^n$-periodic $m$-free maps $\mathbb{R}^n \to \mathbb{R}^q$ such that BOTH $\Psi_m$ and $\Omega_m$ are locally open on periodic maps and periodic symmetric target fields near every $Y \in \mathcal{U}_{\mathrm{per}}$.

## 2. Why It Is Open and Prior-Work Check

A direct search across arXiv, Zenodo, HAL, Preprints.org, Semantic Scholar, OpenAlex, Hexagon, ProofAtlas, openai/math, 1337isnot1337/solved-conjectures, PrincipiaMathOrg/math-solutions, lefttosolve2/open-math-agents, and this repository confirms that no prior work establishes local, all-points, or periodic openness—or infinitesimal invertibility—for $\Psi_m$ or $\Omega_m$ for general order $m \ge 3$ at the sharp threshold $Q(n, m)$:

- Order $m = 1$: De Leo (2019) proved generic infinitesimal invertibility and openness for $q > s_{n,2}$.
- Order $m = 2$: `conjectures/partial/gromov-higher-order-pde` proved all-points openness for $\Psi_2$ and $\Omega_2$ and no differential right inverse for $\Psi_2$ (explicitly leaving the lower bound for $\Omega_2$ open), and `conjectures/partial/gromov-73-periodic-higher-metrics` proved periodic openness for $\Psi_2$.
- Arbitrary order $m \ge 1$: `conjectures/partial/gromov-74-higher-metric-dimension` determined the single-point finite-jet interior threshold $Q(n, m)$ and explicitly noted that realizing prescribed fields on a neighborhood or manifold remains open.

Global large-data existence and finite-regularity ($C^{r_k}$) versions of Gromov Q73–74 remain open beyond this $C^\infty$ local/all-points/periodic openness and differential-inverse threshold resolution.

## 3. Physical and Geometric Significance

The operator $\Omega_m$ assigns to an immersion $f : M^n \to \mathbb{R}^q$ its induced Riemannian metric ($j=1$), symmetrized squared second fundamental form ($j=2$), symmetrized squared third fundamental form / torsion ($j=3$), and all higher-order extrinsic fundamental forms up to order $m$. In continuum mechanics and mathematical physics, these higher-order strain and curvature-gradient tensors govern multipolar / Toupin–Mindlin strain-gradient elasticity, thin-shell bending and torsion energies, and extrinsic-curvature brane/membrane actions. Establishing the sharp threshold $q > Q(n, m)$ determines the exact ambient dimension at which arbitrary small smooth perturbations of all $m$ fundamental forms can be realized simultaneously with compact or periodic support.

## 4. Proof Strategy and Generalized Machinery

1. **Formal adjoint and universal seed for all $m \ge 1$**: Write the formal adjoint $F_r$ of $D\Psi_m$ via `wordDT` and `SymSlotP`. For any density $e$ with nonzero value at $0$, pick the highest active order $j$ and lexicographically maximal $t \in \mathrm{Sym}^{2j}$; pulsing at $\beta + t$ cancels all lower orders $j' < j$ and all lower derivatives of $e$, giving triangular surjectivity of the reverse map `revPsiM` for all $m \ge 1$. Applying `Gromov.Seed` / `PolyPencil` yields a nonzero multiplier in `idealPsiM m n q` for all $q > Q(n, m)$.
2. **Generating-function involution and polynomial elimination**: Expanding $F_r$ by the Leibniz rule writes $F_r = \sum_{d=1}^{2m} \langle X(r, \cdot)_d, A_d \rangle$ where $\tilde{A}_d = \frac{1}{d!} A_d = \sum_{j=1}^m \binom{j}{2j - d} D^{2j - d} \tilde{E}_j$. Its generating polynomial $G(x) = \sum_{j=1}^m \tilde{E}_j (x(x+D))^j$ is invariant under $x \mapsto -x - D$. Using an $N$-fold derivative + symmetry + degree-bound argument on $P(x) = \sum_{j=m+1-k}^m \alpha_j (x(x+1))^j$, the $k \times k$ binomial matrix $\binom{m+1-k+i}{2i+1-r}$ is nonsingular for every $1 \le k \le m$, yielding $m$ exact triangular divergence identities
   $$D^k A_{2m+1-k} = \sum_{r=0}^{k-1} c_{m,k,r} D^r A_{2m+1-2k+r}.$$
3. **General $k$-th symbol descent and high-jet free movement**: Prove by induction on $k$ that in any differential submodule $S$, $f^{N+1} g \in S$ implies $f^{N+k} \partial_{i_1\cdots i_k} g - (-1)^k \frac{(N+k)!}{N!} (\partial_{i_1} f \cdots \partial_{i_k} f) (f^N g) \in S$. Combine with a general `free_above_all` lemma (needing only 0-jet independence $1 \le a$, avoiding the higher-jet independence condition that fails for $n=2, m \ge 4$) and the coordinate-axis `rank_alternative` to prove that `idealPsiM m n q` avoids all sets $B$ with $|B| \le n$.
4. **Simultaneous $m$-freeness via product ideals**: Since $N(n, m) + n \le Q(n, m) + 1 \le q$ for all $n, m \ge 1$, the ideal $I_{\mathrm{free}}(m, n, q)$ of $N(n,m)\times N(n,m)$ minors of the $m$-jet matrix avoids all $|B| \le n$. Applying `Gromov.Curved.Poly.certificate_of` to $I_{\Psi_m} \cdot I_{\mathrm{free}}$ produces a single multiplier certifying both $D\Psi_m$-invertibility and $m$-freeness everywhere on a strong-generic set $\mathcal{U}$.
5. **Constructive Gram reconstruction and triangular transfer to $\Omega_m$**: Express every mixed inner product $\langle D^a f, D^b f \rangle$ ($1 \le |a|, |b| \le m$) explicitly as a constant-coefficient linear differential operator in $\Psi_1(f), \dots, \Psi_{\lfloor(|a|+|b|)/2\rfloor}(f)$, and plug into the orthogonal projection formula to express $\Omega_m(f)_j = \Psi_m(f)_j - \mathcal{C}_j(j^{2j-2}\Psi_{<j}(f))$. This strictly lower-triangular smooth differential transformation simultaneously yields (i) no differential right inverse for $D\Omega_m$ when $q \le Q(n, m)$, (ii) all-points openness of $\Omega_m$ on $\mathbb{R}^n$, and (iii) periodic openness of $\Psi_m$ and $\Omega_m$ on $T^n$.
