import Statements.Model

open scoped BigOperators

namespace CongestionPricing.Statements

/-- Section IV-A (`claim:convexity`):
    Decomposition of `F(λ)` into separable access and server flow-weighted cost terms,
    convexity of `g_{ij}` on `[0, μ_{ij})` and `g_j` on `[0, μ_j)`,
    convexity of the feasible region, and convexity of `F` on the feasible region. -/
def ConvexityStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (sys : CongestionSystem I J),
    (∀ x : I → J → ℝ,
      totalDelay sys x =
        (∑ i : I, ∑ j : J, accessCost sys i j (x i j)) +
        ∑ j : J, serverCost sys j (aggLoad x j)) ∧
    (∀ i j, ConvexOn ℝ (Set.Ico 0 (sys.accessCap i j)) (accessCost sys i j)) ∧
    (∀ j, ConvexOn ℝ (Set.Ico 0 (sys.serverCap j)) (serverCost sys j)) ∧
    Convex ℝ {x : I → J → ℝ | Feasible sys x} ∧
    ConvexOn ℝ {x : I → J → ℝ | Feasible sys x} (totalDelay sys)

/-- Section IV-A (`claim:existence`):
    When the open stability domain is nonempty and the delay functions diverge at capacity,
    the centralized optimization problem admits a global optimal solution. -/
def ExistenceStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (sys : CongestionSystem I J),
    (∃ x₀ : I → J → ℝ, Feasible sys x₀) →
    ∃ x_star : I → J → ℝ, IsGloballyOptimal sys x_star

/-- Section IV-B (`claim:kkt_conditions`):
    For any feasible allocation, global optimality is equivalent to the centralized KKT
    conditions, which in turn are equivalent to Wardrop-type total marginal delay equalization. -/
def KKTConditionsStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (sys : CongestionSystem I J) (x : I → J → ℝ),
    Feasible sys x →
    (IsGloballyOptimal sys x ↔ CentralizedKKT sys x) ∧
    (CentralizedKKT sys x ↔ WardropCondition sys x)

/-- Section IV-D (`claim:mm1_br`):
    Under M/M/1 access delays `D_{ij}(r) = 1 / (μ_{ij} - r)` with `0 < λ_i < ∑_j μ_{ij}`,
    there is a unique multiplier `α > min_j (p_j + 1 / μ_{ij})` conserving flow `λ_i`,
    and the closed-form response `mm1BestResponse μ_i p α` is feasible and globally optimal
    for source `i`'s convex subproblem. -/
def MM1BestResponseStatement : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (lam_i : ℝ) (μ_i p : J → ℝ),
    0 < lam_i →
    (∀ j : J, 0 < μ_i j) →
    lam_i < ∑ j : J, μ_i j →
    ∃! α : ℝ,
      Finset.univ.inf' Finset.univ_nonempty (fun j => p j + 1 / μ_i j) < α ∧
      (∑ j : J, mm1BestResponse μ_i p α j = lam_i) ∧
      (∀ j : J, 0 ≤ mm1BestResponse μ_i p α j) ∧
      (∀ j : J, mm1BestResponse μ_i p α j < μ_i j) ∧
      (∀ yi : J → ℝ,
        (∑ j : J, yi j = lam_i) → (∀ j : J, 0 ≤ yi j) → (∀ j : J, yi j < μ_i j) →
        ∑ j : J, (mm1BestResponse μ_i p α j * mm1Delay (μ_i j) (mm1BestResponse μ_i p α j) +
            p j * mm1BestResponse μ_i p α j) ≤
          ∑ j : J, (yi j * mm1Delay (μ_i j) (yi j) + p j * yi j))

/-- Section IV-F (`claim:alg_feasibility`):
    Starting from a feasible initialization `(x₀, p₀)` with server margins `Λ_j^{(0)} ≤ μ_j - δ_s`,
    stepsizes `η_t, γ_t ∈ (0, 1]`, and margin `δ_s > 0`:
    (1) a coupled Algorithm 1 trajectory `(x, p, x_br)` satisfying Steps 1–4 exists, and
    (2) for every such trajectory and every iteration `t : ℕ`, the common step satisfies
    `0 ≤ s_t ≤ 1`, `x t` preserves source conservation, nonnegativity, strict access capacities,
    and server capacity margins `Λ_j^{(t)} ≤ μ_j - δ_s < μ_j`, and whenever `Δ_j^{(t)} ≤ 0`
    the aggregate load at server `j` does not increase (`Λ_j^{(t+1)} ≤ Λ_j^{(t)}`). -/
def AlgFeasibilityStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (sys : CongestionSystem I J) (δ_s : ℝ) (η γ : ℕ → ℝ) (x₀ : I → J → ℝ) (p₀ : J → ℝ),
    0 < δ_s →
    (∀ t : ℕ, 0 < η t ∧ η t ≤ 1) →
    (∀ t : ℕ, 0 < γ t ∧ γ t ≤ 1) →
    Feasible sys x₀ →
    (∀ j : J, aggLoad x₀ j ≤ sys.serverCap j - δ_s) →
    (∃ (x : ℕ → I → J → ℝ) (p : ℕ → J → ℝ) (x_br : ℕ → I → J → ℝ),
      IsAlgTrajectory sys δ_s η γ x₀ p₀ x p x_br) ∧
    (∀ (x : ℕ → I → J → ℝ) (p : ℕ → J → ℝ) (x_br : ℕ → I → J → ℝ),
      IsAlgTrajectory sys δ_s η γ x₀ p₀ x p x_br →
      ∀ t : ℕ,
        let s := algCommonStep sys.serverCap δ_s (η t) (x t) (x_br t)
        0 ≤ s ∧ s ≤ 1 ∧ Feasible sys (x t) ∧
        (∀ j : J, aggLoad (x t) j ≤ sys.serverCap j - δ_s) ∧
        (∀ j : J, aggLoad (x_br t) j - aggLoad (x t) j ≤ 0 →
          aggLoad (x (t + 1)) j ≤ aggLoad (x t) j))

/-- Section IV-H (`prop:fixed_point_opt`, Proposition 1 — Optimality of feasible fixed points):
    The best-response and local-KKT characterizations of a feasible, price-consistent fixed point
    are equivalent, and any such fixed point `(λ⋆, p⋆)` is a globally system-optimal routing
    solution of the centralized flow-weighted delay problem—without assuming convergence. -/
def FixedPointOptStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) (p : J → ℝ),
    (FixedPointBestResponse sys x p ↔ FixedPointKKT sys x p) ∧
    (FixedPointKKT sys x p → IsGloballyOptimal sys x) ∧
    (FixedPointBestResponse sys x p → IsGloballyOptimal sys x)

end CongestionPricing.Statements
