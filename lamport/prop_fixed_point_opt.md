# Structured Proof: Proposition 1 (Optimality of Feasible Fixed Points)

*Explanation of the proof structure (not machine-checked; see the Lean tab for the kernel-checked proof in `Proofs/FixedPointOpt.lean` and `Assembly.fixed_point_opt`).*

**Goal.** Given a feasible allocation $\lambda^\star$ and price vector $p^\star$ satisfying price consistency $p_j^\star = C_j(\Lambda_j^\star)$, prove:
1. Best-response optimality for every source $i$ under $p^\star$ is equivalent to the local KKT condition Eq. (14).
2. Either characterization implies $\lambda^\star$ is globally system-optimal for the centralized flow-weighted delay objective $F(\lambda)$, without assuming convergence of Algorithm 1.

---

### $\langle 1 \rangle 1.$ Local best-response optimality $\iff$ Local KKT condition Eq. (14)
- **$\langle 2 \rangle 1.$ Necessity ($\Rightarrow$).** Assume source $i$ minimizes $\sum_j (\lambda_{ij} D_{ij}(\lambda_{ij}) + p_j^\star \lambda_{ij})$ over its feasible simplex $\sum_j \lambda_{ij} = \lambda_i$, $0 \le \lambda_{ij} < \mu_{ij}$.
  - For any active server $j_1$ ($\lambda_{ij_1}^\star > 0$) and any server $j_2 \ne j_1$, transfer flow $\varepsilon \in (0, \min(\lambda_{ij_1}^\star, \mu_{ij_2} - \lambda_{ij_2}^\star))$ from $j_1$ to $j_2$.
  - This perturbation stays strictly inside source $i$'s open access-capacity domain, so right-differentiability at $\varepsilon = 0^+$ yields $C_{ij_1}(\lambda_{ij_1}^\star) + p_{j_1}^\star \le C_{ij_2}(\lambda_{ij_2}^\star) + p_{j_2}^\star$.
  - Since $\sum_j \lambda_{ij}^\star = \lambda_i > 0$, some route $j_0$ is active; setting $\alpha_i^\star = C_{ij_0}(\lambda_{ij_0}^\star) + p_{j_0}^\star$ gives equality on every active route and $\ge \alpha_i^\star$ on every inactive route.
- **$\langle 2 \rangle 2.$ Sufficiency ($\Leftarrow$).** Given $\alpha_i^\star$ satisfying Eq. (14) and any source-feasible $y_i$:
  - By convexity and differentiability of $g_{ij}(r) = r D_{ij}(r)$ (`claim:convexity`), first-order convexity bounds $g_{ij}(y_{ij}) - g_{ij}(\lambda_{ij}^\star) \ge C_{ij}(\lambda_{ij}^\star)(y_{ij} - \lambda_{ij}^\star)$.
  - Adding $p_j^\star(y_{ij} - \lambda_{ij}^\star)$, summing over $j$, and subtracting $\alpha_i^\star \sum_j (y_{ij} - \lambda_{ij}^\star) = 0$ leaves a sum of nonnegative terms, proving $\lambda_i^\star$ minimizes source $i$'s subproblem.

### $\langle 1 \rangle 2.$ Substitution of price consistency recovers centralized Wardrop / KKT conditions
- By price consistency (Eq. 13), $p_j^\star = D_j(\Lambda_j^\star) + \Lambda_j^\star D_j'(\Lambda_j^\star) = C_j(\Lambda_j^\star)$ for every server $j$.
- Substituting $p_j^\star = C_j(\Lambda_j^\star)$ into Eq. (14) yields the exact centralized Wardrop total marginal delay equalization condition of Section IV-B:
  $$C_{ij}(\lambda_{ij}^\star) + C_j(\Lambda_j^\star) \begin{cases} = \alpha_i^\star, & \lambda_{ij}^\star > 0, \\ \ge \alpha_i^\star, & \lambda_{ij}^\star = 0. \end{cases}$$

### $\langle 1 \rangle 3.$ Global system optimality via convexity and KKT sufficiency
- By Section IV-B (`claim:kkt_conditions`, which relies on convexity of $g_{ij}$ and $g_j$ from `claim:convexity`), any feasible allocation satisfying the centralized Wardrop / KKT conditions globally minimizes $F(\lambda)$ over all feasible allocations.
- No convergence hypothesis on Algorithm 1 is invoked at any step. $\blacksquare$
