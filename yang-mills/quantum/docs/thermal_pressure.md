# Fixed-temperature matter pressure

**Analytical result in a two-stage weak-coupling regime; not Lean-verified.** Consider the actual compact periodic Wilson Hamiltonian with bounded dimensionless Wilson masses, including nondegenerate flavors and negative bare masses in a bounded interval. Fix dimensionless inverse temperature $T>0$. The thermodynamic limit is taken before the weak-coupling limit (or restrict to compatible boxes with $V\gg\log(1/g)$). Denote relative pressure by $q_H(T)=\log\operatorname{Tr}_{\rm phys}e^{-T(H-E_0)}$. Then the matter contribution to the relative pressure density tends, as $g\to0$, to the free Wilson pressure density at the same bounded bare masses:
$$
\left|\frac{q_{\rm coupled}(T)-q_{\rm pure}(T)}V-f^0_{\rm Wilson}(T,m)\right|
\le C_Tg^{2/(d+3)}+\text{boundary and tiling errors}.
$$
Here $d=3$ for QCD. The corresponding fixed-temperature exponent is $1/3$. Neither the physical-temperature limit $T=\beta/a\to\infty$ nor the critical-mass renormalization is established.

## Dressed physical comparison

Tile by spatial blocks of side $R$, use lexicographic root paths, and rotate the Fock variables by their gauge-covariant unitary transporters. The exact pointwise Fock unitary moves matter gauge transformations to the roots. Boundary hopping terms have total norm at most $CV/R$. For each tree edge $e$, let $n_e$ count sites whose root path uses it. Tree depth is at most $dR$, so $\sum_e n_e\le C R^{d+1}$ and $\sup n_e\le R^d$ per block. The norm of one differentiated Fock transporter is bounded by $Cn_e$, using the one-body trace norm before second quantization. It follows that the sum of squared dressing derivative norms is at most $CVR^{d+1}$.

For an internal link the dressed hopping word is the loop between adjacent root paths. Commuting the extra unit link past the later coordinate segments fills a strip of at most $dR$ plaquettes; its deviation from identity is bounded by the sum of their chords, with unitary conjugations harmless. Let $m_p$ be the number of such strips using $p$. Then $\sum m_p\le CVR,\ \sup m_p\le CR^d$, hence $\sum m_p^2\le CVR^{d+1}$. Cauchy–Schwarz bounds the dressed hopping deviation by
$$
CV/R+C(VR^{d+1}\sum_p\|\rho(U_p)-I\|^2)^{1/2}.
$$
Thus on states of bounded electric plus magnetic energy density the form discrepancy from the decoupled actual pure Hamiltonian plus free open-block fermions is bounded by
$$
C V(R^{-1}+g R^{(d+1)/2}+g^2 R^{d+1}).
$$
Equivalently their global forms bracket one another with gauge coefficients $1\pm\eta$ and additive error $V(C/R+Cg^2R^{d+1}/\eta)$. These inequalities do not require positivity of the coupled Euclidean determinant.

For the decoupled trace the dressed physical projector averages over all vertex gauges, with matter characters only at roots. The pure twisted gauge heat trace is nonnegative, so the modulus of the Fock character bounds this trace by the pure physical partition function times the unrestricted free block partitions. Conversely the tensor of pure physical states with individually block-color-singlet Fock states lies in the dressed physical space, giving the lower comparison. Neutral half-filled block sectors can be included if desired.

In the free block, the noncolor one-particle Wilson levels occur in $\pm\varepsilon$ pairs by the unitary spectral symmetry (zero levels occur with even multiplicity); negative levels can be filled in complete color multiplets. For one pair, $z=e^{-T\varepsilon}>0$, the color and neutral charge character after the offset is
$$
\det(I+ze^{i\phi}U)\det(I+z^{-1}e^{i\phi}U)e^{-iN\phi}
=z^{-N}|\det(I+ze^{i\phi}U)|^2 .
$$
Thus the free group-projected integrand is nonnegative. At $U=e^X$, small $\phi$, the ratio to its identity value is at least $\exp[-C(\|X\|^2+\phi^2)]$, uniformly $z$, since $2z/(1+z)^2\le1/2$. Choose a cap of radius $cR^{-d/2}$ in color and, if imposed, each neutral phase. With $O(R^d)$ pairs the product is bounded below by a constant and the Haar cap costs only a polynomial in $R$. Hence singlet/neutral projection loses at most $C\log R$ log-partition per block. The ground energy can be realized in the singlet neutral sector by filling whole negative multiplets and paired zero levels. Boundary effects for the unrestricted free pressure and energy are $O_T(1/R)$ per site.

For fixed $T$, the gauge electric and magnetic energy densities in the needed Gibbs states are bounded uniformly when $V\gg\log(1/g)$. One way to see the required thermal bound is positive gauge heat-kernel domination and axial plaquette integration, giving $q(T/2)\le C_T V+Dd|\log g|$. Golden–Thompson and the Haar gauge projection bound the trace by a one-slice spacetime integral with temporal links $k_x$, mixed heat arguments $U_e^{-1}k_xU_e k_y^{-1}$ and prefactor $C_T^V g^{-DdV}$. On the spacetime rectangle (temporal period one allowed), the axial sweep chooses $d(V-1)$ independent Haar plaquettes: eliminate nonwrapping first-direction links, choose transverse links away from the zero slice successively via mixed nonwrapping plaquettes, then direction-one wraps along a transverse tree via mixed wrapping plaquettes, and recurse on the zero slice. Every selected group variable appears once in its plaquette word; dropping other actions and integrating each selected factor costs $Cg^D$. Thus the volume logarithms cancel and only $Dd\log(1/g)$ remains. Bounded Fock terms and the twisted positive trace comparison preserve this bound in the matter sector. Then convexity of $q$ bounds relative mean energy by $2(q(T/2)-q(T))/T$; a fixed uniform ground-energy trial packet bounds the absolute energy density. The Gibbs variational principle with the dressed product states and actual Gibbs states now compares their log partitions to precision $O_T(V(R^{-1}+gR^{(d+1)/2}))$ when the latter power is at most one. The ground energies obey the same comparison by the variational principle. Subtract them and add the projection loss $O(V\log R/R^d)$. Optimizing $R\asymp g^{-2/(d+3)}$ gives the displayed difference, with a remainder block/tiling error. The argument keeps the actual pure pressure rather than replacing it by a Gaussian gauge theory.

This is a fixed-temperature terminal result. With the explicit temperature-dependent comparison the error may grow as $Tg^{2/(d+3)}$; it is insufficient to pass to $T=\beta/a$ along logarithmic running. A separate proof candidate for the pure-gauge terminal polynomial lower $q_{\rm pure}(T)\gtrsim V/T^d$ at fixed sufficiently large $T$ then sufficiently weak $g$ uses the conditional finite Dirichlet box weak-coupling expansion and coarse-link gauge-covector cancellation. It is not used to justify a uniform physical-temperature estimate here.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
