# Structured Proof: Feasibility Preservation of Algorithm 1 (Section IV-F)

*Explanation of the proof structure (not machine-checked; see `Proofs/AlgFeasibility.lean`).*

### $\langle 1 \rangle 1.$ Step-size bounds $s_t \in [0, 1]$ and $\eta_t s_t \in [0, 1]$
- For each server $j$, if $\Delta_j^{(t)} \le 0$ then $s_j^{(t)} = 1$; if $\Delta_j^{(t)} > 0$ then $\mu_j - \delta_s - \Lambda_j^{(t)} \ge 0$ and $\eta_t \Delta_j^{(t)} > 0$ give $s_j^{(t)} \in [0, 1]$.
- Hence $s_t = \min_j s_j^{(t)} \in [0, 1]$ and $\eta_t s_t \in [0, 1]$.

### $\langle 1 \rangle 2.$ Source conservation, nonnegativity, and access capacities
- Because $\lambda^{(t+1)} = (1 - \eta_t s_t)\lambda^{(t)} + \eta_t s_t \lambda^{\mathrm{br}}$ is a convex combination of source-feasible vectors, it preserves $\sum_j \lambda_{ij}^{(t+1)} = \lambda_i$, $\lambda_{ij}^{(t+1)} \ge 0$, and $\lambda_{ij}^{(t+1)} < \mu_{ij}$.

### $\langle 1 \rangle 3.$ Shared server capacity margin $\Lambda_j^{(t+1)} \le \mu_j - \delta_s < \mu_j$
- Summing over $i$ gives $\Lambda_j^{(t+1)} = \Lambda_j^{(t)} + \eta_t s_t \Delta_j^{(t)}$.
- If $\Delta_j^{(t)} \le 0$ then $\Lambda_j^{(t+1)} \le \Lambda_j^{(t)} \le \mu_j - \delta_s$; if $\Delta_j^{(t)} > 0$ then $s_t \le s_j^{(t)} \le (\mu_j - \delta_s - \Lambda_j^{(t)})/(\eta_t \Delta_j^{(t)})$ yields $\Lambda_j^{(t+1)} \le \mu_j - \delta_s < \mu_j$. $\blacksquare$
