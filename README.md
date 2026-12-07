> **Renamed to Proof Rosetta:** This project has moved to [**`electronjoe/congestion-pricing-proof-rosetta`**](https://github.com/electronjoe/congestion-pricing-proof-rosetta) and its live interactive site is now hosted at [**`https://electronjoe.github.io/congestion-pricing-proof-rosetta/`**](https://electronjoe.github.io/congestion-pricing-proof-rosetta/).  
> This repository is retained as a public archive copy so previously shared links continue to work; the old GitHub Pages URL automatically redirects to the new Proof Rosetta site.

# Joint Network-and-Server Congestion in Multi-Source Traffic Allocation — Proof Atlas

[![Verify Lean claims](https://github.com/electronjoe/congestion-pricing-proof-atlas/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/electronjoe/congestion-pricing-proof-atlas/actions/workflows/verify-lean.yml)

Lean 4 formalization and interactive Proof Atlas for **Tamoghna Sarkar and Bhaskar Krishnamachari**, *Joint Network-and-Server Congestion in Multi-Source Traffic Allocation: A Convex Formulation and Price-Based Decentralization (Extended Version)*, [`arXiv:2602.03246v2`](https://arxiv.org/abs/2602.03246v2) (3 Sep 2026).

- **Live Proof Atlas & Progress Dashboard:** https://electronjoe.github.io/congestion-pricing-proof-atlas/
- **Verification Manifest:** [`dist/VERIFICATION.md`](dist/VERIFICATION.md)

## Formalized Results (Section IV)

All 6 analytical results in Section IV are formalized in Lean 4 (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`) with separated `Statements/`, `Routine/`, `Proofs/`, `Examples/` (concrete 2-source, 2-server M/M/1 witnesses), and generated `Assembly.lean` + paranoid `Challenge.lean`/`Solution.lean` harness:

| Claim | Section | Headline | Status | Declaration |
| --- | --- | --- | --- | --- |
| `prop:fixed_point_opt` | Proposition 1 (IV-H) | Headline | Unconditionally closed (with witness) | `Assembly.fixed_point_opt` |
| `claim:convexity` | Section IV-A | Supporting | Unconditionally closed (with witness) | `Assembly.convexity` |
| `claim:existence` | Section IV-A | Supporting | Unconditionally closed (with witness) | `Assembly.existence` |
| `claim:kkt_conditions` | Section IV-B | Supporting | Unconditionally closed (with witness) | `Assembly.kkt_conditions` |
| `claim:mm1_br` | Section IV-D (Eq. 12) | Supporting | Unconditionally closed (with witness) | `Assembly.mm1_br` |
| `claim:alg_feasibility` | Section IV-F (Alg. 1) | Supporting | Unconditionally closed (with witness) | `Assembly.alg_feasibility` |

### Main Theorem (Proposition 1)
`CongestionPricing.Statements.FixedPointOptStatement` proves — **without assuming convergence of Algorithm 1** — that for any feasible, price-consistent pair $(\lambda^\star, p^\star)$:
1. Best-response optimality for every source $i$ under $p^\star$ is equivalent to the local KKT condition (Eq. 14), and
2. Either characterization implies $\lambda^\star$ is globally system-optimal for the flow-weighted end-to-end delay objective $F(\lambda)$.

### Documented Manuscript Notes
- `manuscript/tex/main.tex` line 511 comments out `\section{Distributed Pricing-Based Solution}`, causing subsections IV-C through IV-H to render under Section IV in the PDF and arXiv HTML (`#S4.SS8`).
- In Algorithm 1 Step 3, if a server sits on the numerical margin boundary $\Lambda_j^{(t)} = \mu_j - \delta_s$ with $\Delta_j^{(t)} > 0$, then $s_t = 0$ and the iterate stalls without necessarily satisfying $\lambda^{\mathrm{br}}(p^\star) = \lambda^\star$; Proposition 1 cleanly states fixed points directly via price consistency (Eq. 13) + local subproblem optimality / local KKT (Eq. 14).

## Local Reproduction

```bash
cd lean
lake exe cache get   # fetch precompiled Mathlib v4.33.1 oleans
lake build Statements Routine Proofs Examples Assembly Challenge Solution
lake env leanchecker --fresh Solution
```

To regenerate the static Proof Atlas explorer, dashboard, and verification manifest:

```bash
python3 tools/proof-atlas/scripts/atlas.py build .
python3 tools/proof-atlas/scripts/atlas.py manifest .
```

## AI-Use & Provenance Disclosure

This Lean 4 formalization, Proof Atlas scaffolding, and independent correspondence analyses were authored with AI assistance (Antigravity / Gemini) and verified mechanically by the Lean 4 kernel (`v4.33.1`) and GitHub Actions paranoid CI (`Challenge.lean`/`Solution.lean` + offline independent kernel checking).
