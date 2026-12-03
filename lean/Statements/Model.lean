import Prelude

open scoped BigOperators

namespace CongestionPricing

/-- Delay-function regularity assumptions from Section III-B of arXiv:2602.03246v2:
    continuous, twice-differentiable, strictly increasing, and convex over `x < μ`,
    diverging to `+∞` as `x ↑ μ`. -/
structure DelayAssumptions (μ : ℝ) (D : ℝ → ℝ) : Prop where
  cap_pos : 0 < μ
  continuousOn : ContinuousOn D (Set.Iio μ)
  differentiableOn : DifferentiableOn ℝ D (Set.Iio μ)
  deriv_differentiableOn : DifferentiableOn ℝ (deriv D) (Set.Iio μ)
  strictMonoOn : StrictMonoOn D (Set.Iio μ)
  convexOn : ConvexOn ℝ (Set.Iio μ) D
  tendsto_atTop : Filter.Tendsto D (nhdsWithin μ (Set.Iio μ)) Filter.atTop

/-- Multi-source, multi-server congestion pricing system (Section III-A & III-B). -/
structure CongestionSystem (I J : Type) [Fintype I] [Fintype J] where
  srcRate : I → ℝ
  accessCap : I → J → ℝ
  serverCap : J → ℝ
  accessDelay : I → J → ℝ → ℝ
  serverDelay : J → ℝ → ℝ
  srcRate_pos : ∀ i, 0 < srcRate i
  accessDelay_valid : ∀ i j, DelayAssumptions (accessCap i j) (accessDelay i j)
  serverDelay_valid : ∀ j, DelayAssumptions (serverCap j) (serverDelay j)

/-- Aggregate arrival rate at service node `j`: `Λ_j = ∑_{i ∈ I} λ_{ij}`. -/
def aggLoad {I J : Type} [Fintype I] (x : I → J → ℝ) (j : J) : ℝ :=
  ∑ i : I, x i j

/-- End-to-end delay on route `(i, j)`: `D̃_{ij}(λ) = D_{ij}(λ_{ij}) + D_j(Λ_j)` (Eq. 3). -/
def e2eDelay {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) (i : I) (j : J) : ℝ :=
  sys.accessDelay i j (x i j) + sys.serverDelay j (aggLoad x j)

/-- Flow-weighted end-to-end delay objective `F(λ)` (Eq. 4). -/
def totalDelay {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, x i j * e2eDelay sys x i j

/-- Access-path flow-weighted cost `g_{ij}(r) = r D_{ij}(r)` (Section IV-A). -/
def accessCost {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (i : I) (j : J) (r : ℝ) : ℝ :=
  r * sys.accessDelay i j r

/-- Service-node flow-weighted cost `g_j(r) = r D_j(r)` (Section IV-A). -/
def serverCost {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (j : J) (r : ℝ) : ℝ :=
  r * sys.serverDelay j r

/-- Marginal access cost `C_{ij}(r) = D_{ij}(r) + r D'_{ij}(r)` (Eq. 11). -/
noncomputable def marginalAccessCost {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (i : I) (j : J) (r : ℝ) : ℝ :=
  sys.accessDelay i j r + r * deriv (sys.accessDelay i j) r

/-- Marginal service-node congestion cost `C_j(r) = D_j(r) + r D'_j(r)` (Eq. 12). -/
noncomputable def marginalServerCost {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (j : J) (r : ℝ) : ℝ :=
  sys.serverDelay j r + r * deriv (sys.serverDelay j) r

/-- Source-level feasibility constraints for source `i` (Eq. 11 / Section III-A). -/
def SourceFeasible {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (i : I) (xi : J → ℝ) : Prop :=
  (∑ j : J, xi j = sys.srcRate i) ∧
  (∀ j : J, 0 ≤ xi j) ∧
  (∀ j : J, xi j < sys.accessCap i j)

/-- System-level feasibility on the open stability domain (Eqs. 5–8). -/
def Feasible {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) : Prop :=
  (∀ i : I, SourceFeasible sys i (x i)) ∧
  (∀ j : J, aggLoad x j < sys.serverCap j)

/-- Global system optimality for the centralized flow-weighted delay problem (Eq. 4). -/
def IsGloballyOptimal {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) : Prop :=
  Feasible sys x ∧ ∀ y : I → J → ℝ, Feasible sys y → totalDelay sys x ≤ totalDelay sys y

/-- Centralized KKT stationarity, dual feasibility, and complementary slackness (Section IV-B). -/
def CentralizedKKT {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) : Prop :=
  ∃ (α : I → ℝ) (β : I → J → ℝ),
    (∀ i j, 0 ≤ β i j) ∧
    (∀ i j, β i j * x i j = 0) ∧
    (∀ i j, marginalAccessCost sys i j (x i j) +
      marginalServerCost sys j (aggLoad x j) - α i - β i j = 0)

/-- Wardrop-type total marginal delay equalization (Eq. 14 in Section IV-B). -/
def WardropCondition {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) : Prop :=
  ∃ α : I → ℝ, ∀ i j,
    (0 < x i j →
      marginalAccessCost sys i j (x i j) + marginalServerCost sys j (aggLoad x j) = α i) ∧
    (x i j = 0 →
      α i ≤ marginalAccessCost sys i j (x i j) + marginalServerCost sys j (aggLoad x j))

/-- Separable source-`i` subproblem objective under advertised server prices `p` (Section IV-D). -/
def sourceObj {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (p : J → ℝ) (i : I) (xi : J → ℝ) : ℝ :=
  ∑ j : J, (xi j * sys.accessDelay i j (xi j) + p j * xi j)

/-- Source `i` is optimal for its local convex subproblem under prices `p`. -/
def IsSourceBestResponse {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (p : J → ℝ) (i : I) (xi : J → ℝ) : Prop :=
  SourceFeasible sys i xi ∧
  ∀ yi : J → ℝ, SourceFeasible sys i yi → sourceObj sys p i xi ≤ sourceObj sys p i yi

/-- Price consistency condition (Eq. 13 in Section IV-H): `p_j = C_j(Λ_j)`. -/
def PriceConsistent {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) (p : J → ℝ) : Prop :=
  ∀ j : J, p j = marginalServerCost sys j (aggLoad x j)

/-- Local source KKT condition under prices `p` (Eq. 14 in Section IV-H). -/
def LocalKKT {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) (p : J → ℝ) : Prop :=
  ∀ i : I, ∃ αi : ℝ, ∀ j : J,
    (0 < x i j → marginalAccessCost sys i j (x i j) + p j = αi) ∧
    (x i j = 0 → αi ≤ marginalAccessCost sys i j (x i j) + p j)

/-- Feasible, price-consistent best-response fixed point of Algorithm 1 (Section IV-H). -/
def FixedPointBestResponse {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) (p : J → ℝ) : Prop :=
  Feasible sys x ∧ PriceConsistent sys x p ∧ ∀ i : I, IsSourceBestResponse sys p i (x i)

/-- Feasible, price-consistent local-KKT fixed point of Algorithm 1 (Section IV-H, Eqs. 13–14). -/
def FixedPointKKT {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) (p : J → ℝ) : Prop :=
  Feasible sys x ∧ PriceConsistent sys x p ∧ LocalKKT sys x p

/-- Canonical M/M/1 delay function `D(r) = 1 / (μ - r)` (Eqs. 1–2). -/
noncomputable def mm1Delay (μ r : ℝ) : ℝ :=
  1 / (μ - r)

/-- Closed-form M/M/1 source best response `λ_{ij}^{br}(α; p)` (Eq. 12 in Section IV-D). -/
noncomputable def mm1BestResponse {J : Type} (μ_i p : J → ℝ) (α : ℝ) (j : J) : ℝ :=
  if α ≤ p j + 1 / μ_i j then 0 else μ_i j - Real.sqrt (μ_i j / (α - p j))

/-- Per-server feasibility step bound `s_j^{(t)}` in Algorithm 1, Step 3. -/
noncomputable def algServerStepBound (μ_j δ_s Λ_j η Δ_j : ℝ) : ℝ :=
  if Δ_j ≤ 0 then 1 else min 1 ((μ_j - δ_s - Λ_j) / (η * Δ_j))

/-- Common feasibility step `s_t = min_j s_j^{(t)}` in Algorithm 1, Step 4. -/
noncomputable def algCommonStep {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (serverCap : J → ℝ) (δ_s η : ℝ) (x x_br : I → J → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun j => algServerStepBound (serverCap j) δ_s (aggLoad x j) η (aggLoad x_br j - aggLoad x j))

/-- Damped best-response routing update in Algorithm 1, Step 4. -/
def algNextRouting {I J : Type} (η s : ℝ) (x x_br : I → J → ℝ) (i : I) (j : J) : ℝ :=
  (1 - η * s) * x i j + (η * s) * x_br i j

/-- Coupled Algorithm 1 trajectory predicate (Steps 1–4) starting from `(x₀, p₀)`. -/
def IsAlgTrajectory {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (sys : CongestionSystem I J) (δ_s : ℝ) (η γ : ℕ → ℝ)
    (x₀ : I → J → ℝ) (p₀ : J → ℝ)
    (x : ℕ → I → J → ℝ) (p : ℕ → J → ℝ) (x_br : ℕ → I → J → ℝ) : Prop :=
  x 0 = x₀ ∧ p 0 = p₀ ∧
  ∀ t : ℕ,
    (∀ j : J, p (t + 1) j = (1 - γ t) * p t j + γ t * marginalServerCost sys j (aggLoad (x t) j)) ∧
    (∀ i : I, IsSourceBestResponse sys (p (t + 1)) i (x_br t i)) ∧
    (x (t + 1) = algNextRouting (η t)
      (algCommonStep sys.serverCap δ_s (η t) (x t) (x_br t)) (x t) (x_br t))

end CongestionPricing
