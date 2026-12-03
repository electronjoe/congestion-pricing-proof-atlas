# Structured Proof: Existence of Global Optimum (Section IV-A)

*Explanation of the proof structure (not machine-checked; see `Proofs/Existence.lean`).*

### $\langle 1 \rangle 1.$ Uniform lower bounds on flow-weighted costs
- Since each $D_{ij}$ and $D_j$ is strictly increasing on $(-\infty, \mu)$ with $\mu > 0$, each $g(r) = r D(r)$ is bounded below by $\min(0, \mu D(0))$ on $[0, \mu)$.

### $\langle 1 \rangle 2.$ Compactness of the sublevel set
- Fix any feasible point $x_0$ and let $M = F(x_0)$. For any feasible $x$ with $F(x) \le M$, every individual cost term $g_{ij}(x_{ij})$ and $g_j(\Lambda_j)$ is bounded above.
- Because $D_{ij}(r) \to +\infty$ as $r \uparrow \mu_{ij}$ and $D_j(r) \to +\infty$ as $r \uparrow \mu_j$, we have $g_{ij}(r) \to +\infty$ and $g_j(r) \to +\infty$, yielding strict interior upper bounds $u_{ij} < \mu_{ij}$ and $u_j < \mu_j$.
- Thus the sublevel-containing set $S$ is a closed subset of the compact box $\prod_{i,j} [0, u_{ij}]$, hence compact and nonempty ($x_0 \in S$).

### $\langle 1 \rangle 3.$ Extreme Value Theorem
- Since $F$ is continuous on $S$, compactness yields a minimizer $x^\star \in S$. Any feasible $y$ with $F(y) \le M$ lies in $S$ (so $F(x^\star) \le F(y)$), and any $y$ with $F(y) > M$ satisfies $F(x^\star) \le F(x_0) = M < F(y)$. $\blacksquare$
