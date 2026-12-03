# Structured Proof: Closed-Form M/M/1 Source Best Response (Section IV-D, Eq. 12)

*Explanation of the proof structure (not machine-checked; see `Proofs/MM1BestResponse.lean`).*

### $\langle 1 \rangle 1.$ Continuity, bounds, and monotonicity of $\lambda_{ij}^{\mathrm{br}}(\alpha; p)$
- Rewriting Eq. (12) as $\max\bigl(0, \mu_{ij} - \sqrt{\mu_{ij} / \max(1/\mu_{ij}, \alpha - p_j)}\bigr)$ shows continuity in $\alpha$, $0 \le \lambda_{ij}^{\mathrm{br}}(\alpha; p) < \mu_{ij}$, and monotonicity in $\alpha$.
- At $\alpha_0 = \min_j (p_j + 1/\mu_{ij})$, every term vanishes; for $\alpha > \alpha_0$, the minimizing server $j_0$ contributes strictly more as $\alpha$ grows, making $S(\alpha) = \sum_j \lambda_{ij}^{\mathrm{br}}(\alpha; p)$ strictly increasing on $[\alpha_0, \infty)$.

### $\langle 1 \rangle 2.$ Existence and uniqueness of the conservation multiplier $\alpha_i$
- Because $S(\alpha_0) = 0 < \lambda_i < \sum_j \mu_{ij}$ and $S(\alpha) \to \sum_j \mu_{ij}$ as $\alpha \to \infty$, the Intermediate Value Theorem yields $\alpha_i > \alpha_0$ with $S(\alpha_i) = \lambda_i$; strict monotonicity guarantees uniqueness.

### $\langle 1 \rangle 3.$ Global optimality for source $i$'s subproblem
- On inactive routes ($\alpha_i \le p_j + 1/\mu_{ij}$), $\lambda_{ij}^{\mathrm{br}} = 0$ and $C_{ij}(0) + p_j = 1/\mu_{ij} + p_j \ge \alpha_i$.
- On active routes ($\alpha_i > p_j + 1/\mu_{ij}$), $C_{ij}(\lambda_{ij}^{\mathrm{br}}) + p_j = \mu_{ij}/(\mu_{ij} - \lambda_{ij}^{\mathrm{br}})^2 + p_j = \alpha_i$.
- First-order convexity of $r \mapsto r / (\mu_{ij} - r)$ then establishes global optimality over source $i$'s feasible set. $\blacksquare$
