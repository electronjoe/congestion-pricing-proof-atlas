# Structured Proof: Centralized KKT and Wardrop Conditions (Section IV-B)

*Explanation of the proof structure (not machine-checked; see `Proofs/KKTConditions.lean`).*

### $\langle 1 \rangle 1.$ Equivalence of Centralized KKT and Wardrop equalization
- Given KKT multipliers $(\alpha_i, \beta_{ij})$ with $\beta_{ij} \ge 0$, $\beta_{ij}\lambda_{ij} = 0$, and $C_{ij}(\lambda_{ij}) + C_j(\Lambda_j) - \alpha_i - \beta_{ij} = 0$: if $\lambda_{ij} > 0$ then $\beta_{ij} = 0$, giving equality; if $\lambda_{ij} = 0$ then $\beta_{ij} \ge 0$, giving $\ge \alpha_i$.
- Conversely, given Wardrop multipliers $\alpha_i$, setting $\beta_{ij} = C_{ij}(\lambda_{ij}) + C_j(\Lambda_j) - \alpha_i$ satisfies dual feasibility, complementary slackness, and stationarity.

### $\langle 1 \rangle 2.$ Sufficiency (Wardrop $\implies$ Global Optimality)
- By `claim:convexity`, $F(\lambda) = \sum_{i,j} g_{ij}(\lambda_{ij}) + \sum_j g_j(\Lambda_j)$ with $g_{ij}, g_j$ convex and differentiable on $[0, \mu_{ij}), [0, \mu_j)$ with derivatives $C_{ij}, C_j$.
- Applying the first-order convexity inequality to each term and grouping by $(i, j)$ gives:
  $$F(y) - F(x) \ge \sum_{i,j} \bigl(C_{ij}(x_{ij}) + C_j(\Lambda_j(x)) - \alpha_i\bigr)(y_{ij} - x_{ij}) \ge 0.$$

### $\langle 1 \rangle 3.$ Necessity (Global Optimality $\implies$ Wardrop)
- For any active route $(i, j_1)$ with $x_{ij_1} > 0$ and any $j_2 \ne j_1$, transferring $\varepsilon > 0$ from $j_1$ to $j_2$ remains strictly inside the open stability domain ($\lambda_{ij_2} < \mu_{ij_2}$ and $\Lambda_{j_2} < \mu_{j_2}$) for sufficiently small $\varepsilon > 0$.
- Nonnegativity of the right derivative of $F(x(\varepsilon))$ at $\varepsilon = 0^+$ yields $C_{ij_1}(x_{ij_1}) + C_{j_1}(\Lambda_{j_1}) \le C_{ij_2}(x_{ij_2}) + C_{j_2}(\Lambda_{j_2})$, giving equalization across all active routes and $\ge \alpha_i$ on inactive routes. $\blacksquare$
