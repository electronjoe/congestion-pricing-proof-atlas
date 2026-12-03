# Structured Proof: Feasibility Preservation of Algorithm 1 (Section IV-F)

*Explanation of the proof structure (not machine-checked; see `Proofs/AlgFeasibility.lean`).*

### $\langle 1 \rangle 1.$ Existence of a source best response and coupled Algorithm 1 trajectory
- For any source $i$ and price vector $p$, because $\lambda^{(0)}$ witnesses source feasibility and $g_{ij}(r) + p_j r \to +\infty$ as $r \uparrow \mu_{ij}$, compactness of the sublevel set yields a `SourceFeasible` minimizer $\lambda_i^{\mathrm{br}}(p)$ for Step 2.
- Iterating Steps 1–4 from $(\lambda^{(0)}, p^{(0)})$ therefore defines a coupled trajectory $(\lambda^{(t)}, p^{(t)}, \lambda^{\mathrm{br},(t)})_{t \in \mathbb{N}}$.

### $\langle 1 \rangle 2.$ One-step invariant transition (Steps 3–4)
- **$\langle 2 \rangle 1.$ Step-size bounds:** Whenever $\Lambda_j^{(t)} \le \mu_j - \delta_s$ and $\eta_t \in (0, 1]$, every $s_j^{(t)} \in [0, 1]$, so $s_t = \min_j s_j^{(t)} \in [0, 1]$ and $\eta_t s_t \in [0, 1]$.
- **$\langle 2 \rangle 2.$ Source constraints:** Because $\lambda^{(t+1)} = (1 - \eta_t s_t)\lambda^{(t)} + \eta_t s_t \lambda^{\mathrm{br},(t)}$ is a convex combination of source-feasible vectors, it preserves flow conservation, nonnegativity, and strict access capacities $\lambda_{ij}^{(t+1)} < \mu_{ij}$.
- **$\langle 2 \rangle 3.$ Shared server capacity margin:** $\Lambda_j^{(t+1)} = \Lambda_j^{(t)} + \eta_t s_t \Delta_j^{(t)}$. If $\Delta_j^{(t)} \le 0$ then $\Lambda_j^{(t+1)} \le \Lambda_j^{(t)} \le \mu_j - \delta_s$ (load does not increase); if $\Delta_j^{(t)} > 0$ then $s_t \le s_j^{(t)} \le (\mu_j - \delta_s - \Lambda_j^{(t)})/(\eta_t \Delta_j^{(t)})$ gives $\Lambda_j^{(t+1)} \le \mu_j - \delta_s < \mu_j$.

### $\langle 1 \rangle 3.$ All-iterates induction ($t = 0, 1, 2, \dots$)
- By induction on $t \in \mathbb{N}$ starting from $(\lambda^{(0)}, p^{(0)})$, every iterate $\lambda^{(t)}$ of every coupled Algorithm 1 trajectory remains feasible in $\mathcal{F}$ with $\Lambda_j^{(t)} \le \mu_j - \delta_s < \mu_j$ and $s_t \in [0, 1]$. $\blacksquare$
