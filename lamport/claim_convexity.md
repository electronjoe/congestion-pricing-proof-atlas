# Structured Proof: Convexity of Objective and Feasible Set (Section IV-A)

*Explanation of the proof structure (not machine-checked; see `Proofs/Convexity.lean`).*

### $\langle 1 \rangle 1.$ Separable objective decomposition (Eq. 9)
- Expand $\widetilde{D}_{ij}(\lambda) = D_{ij}(\lambda_{ij}) + D_j(\Lambda_j)$ and exchange the finite sums over $i$ and $j$ to obtain $F(\lambda) = \sum_{i,j} \lambda_{ij} D_{ij}(\lambda_{ij}) + \sum_j \Lambda_j D_j(\Lambda_j)$.

### $\langle 1 \rangle 2.$ Convexity of flow-weighted costs $g(x) = x D(x)$ on $[0, \mu)$
- Because $D$ is strictly increasing and convex on $(-\infty, \mu)$, for any $x, y \in [0, \mu)$ and $a, b \ge 0$ with $a + b = 1$:
  $$(ax + by)D(ax + by) \le (ax + by)(aD(x) + bD(y)) = a x D(x) + b y D(y) - ab(y - x)(D(y) - D(x)) \le a x D(x) + b y D(y).$$

### $\langle 1 \rangle 3.$ Convexity of feasible set and total objective $F$
- Linear equalities, nonnegativity, and strict upper bounds are preserved under convex combinations, so the open stability domain is convex.
- Composing convex $g_j$ with the affine map $\lambda \mapsto \Lambda_j$ and summing convex terms preserves convexity of $F$ on the feasible set. $\blacksquare$
