import Statements

open Filter Topology
open scoped BigOperators

namespace CongestionPricing.Examples

open CongestionPricing

/-- Canonical M/M/1 delay `D(r) = 1 / (μ - r)` satisfies all Section III-B `DelayAssumptions`
    for any capacity `μ > 0`. -/
lemma mm1_delayAssumptions {μ : ℝ} (hμ : 0 < μ) : DelayAssumptions μ (mm1Delay μ) := by
  have hdiff_sub : ∀ x < μ, HasDerivAt (fun r => 1 / (μ - r)) (1 / (μ - x) ^ 2) x := by
    intro x hx
    have hne : μ - x ≠ 0 := by linarith
    have hsub : HasDerivAt (fun r => μ - r) (-1) x := by
      simpa using (hasDerivAt_const x μ).fun_sub (hasDerivAt_id x)
    have hinv : HasDerivAt (fun r => (μ - r)⁻¹) (-(-1) / (μ - x) ^ 2) x := hsub.fun_inv hne
    have hfun : (fun r => (μ - r)⁻¹) = (fun r => 1 / (μ - r)) := by
      funext r; simp [one_div]
    rw [hfun, neg_neg] at hinv
    exact hinv
  have hderiv_eq : ∀ x ∈ Set.Iio μ, deriv (mm1Delay μ) x = 1 / (μ - x) ^ 2 :=
    fun x hx => (hdiff_sub x hx).deriv
  refine ⟨hμ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) ?_
    intro x hx; linarith [Set.mem_Iio.1 hx]
  · intro x hx
    exact (hdiff_sub x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    have heq_nhds : deriv (mm1Delay μ) =ᶠ[nhds x] fun r => 1 / (μ - r) ^ 2 := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with r hr
      exact hderiv_eq r hr
    have hsub : HasDerivAt (fun r => (μ - r) ^ 2) ((-1) * (μ - x) + (μ - x) * (-1)) x := by
      have h1 : HasDerivAt (fun r => μ - r) (-1) x := by
        simpa using (hasDerivAt_const x μ).fun_sub (hasDerivAt_id x)
      have h2 := h1.fun_mul h1
      have hfun : (fun r => (μ - r) * (μ - r)) = (fun r => (μ - r) ^ 2) := by
        funext r; ring
      rw [hfun] at h2
      exact h2
    have hne : (μ - x) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [Set.mem_Iio.1 hx])
    have hinv : DifferentiableAt ℝ (fun r => 1 / (μ - r) ^ 2) x := by
      have h3 := hsub.fun_inv hne
      have hfun : (fun r => ((μ - r) ^ 2)⁻¹) = (fun r => 1 / (μ - r) ^ 2) := by
        funext r; simp [one_div]
      rw [hfun] at h3
      exact h3.differentiableAt
    exact (hinv.congr_of_eventuallyEq heq_nhds).differentiableWithinAt
  · intro x hx y hy hxy
    unfold mm1Delay
    exact one_div_lt_one_div_of_lt (by linarith [Set.mem_Iio.1 hy]) (by linarith)
  · refine ⟨convex_Iio μ, ?_⟩
    intro x hx y hy a b ha hb hab
    unfold mm1Delay
    have hx' : 0 < μ - x := by linarith [Set.mem_Iio.1 hx]
    have hy' : 0 < μ - y := by linarith [Set.mem_Iio.1 hy]
    have ha' : a = 1 - b := by linarith
    have hm : μ - (a * x + b * y) = a * (μ - x) + b * (μ - y) := by rw [ha']; ring
    have hpos : 0 < a * (μ - x) + b * (μ - y) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    simp only [smul_eq_mul]
    rw [hm, div_le_iff₀ hpos]
    have hkey :
        (a * (1 / (μ - x)) + b * (1 / (μ - y))) * (a * (μ - x) + b * (μ - y)) - 1 =
          a * b * ((μ - x) - (μ - y)) ^ 2 / ((μ - x) * (μ - y)) := by
      have hx0 : μ - x ≠ 0 := ne_of_gt hx'
      have hy0 : μ - y ≠ 0 := ne_of_gt hy'
      field_simp; rw [ha']; ring
    have hrhs : 0 ≤ a * b * ((μ - x) - (μ - y)) ^ 2 / ((μ - x) * (μ - y)) := by positivity
    linarith
  · unfold mm1Delay
    have hsub : Tendsto (fun x : ℝ => μ - x) (nhdsWithin μ (Set.Iio μ)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : ContinuousWithinAt (fun x : ℝ => μ - x) (Set.Iio μ) μ :=
          (continuous_const.sub continuous_id).continuousWithinAt
        simpa [ContinuousWithinAt, sub_self] using h
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 (Set.mem_Iio.1 hx)
    have hinv : Tendsto (fun t : ℝ => t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := tendsto_inv_nhdsGT_zero
    have hcomp := hinv.comp hsub
    have hfun : (fun r : ℝ => 1 / (μ - r)) = (fun t : ℝ => t⁻¹) ∘ (fun x : ℝ => μ - x) := by
      funext r; simp [one_div]
    rw [hfun]
    exact hcomp

/-- Concrete nontrivial 2-source, 2-server symmetric M/M/1 system:
    `λ_i = 1`, `μ_{ij} = 2`, `μ_j = 2`, `D_{ij}(r) = D_j(r) = 1 / (2 - r)`. -/
noncomputable def symmMM1System : CongestionSystem (Fin 2) (Fin 2) where
  srcRate := fun _ => 1
  accessCap := fun _ _ => 2
  serverCap := fun _ => 2
  accessDelay := fun _ _ => mm1Delay 2
  serverDelay := fun _ => mm1Delay 2
  srcRate_pos := fun _ => by norm_num
  accessDelay_valid := fun _ _ => mm1_delayAssumptions (by norm_num)
  serverDelay_valid := fun _ => mm1_delayAssumptions (by norm_num)

/-- Symmetric split `λ_{ij} = 1/2` across the 2×2 M/M/1 system. -/
noncomputable def symmRouting : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2

/-- Consistent server price vector `p_j = C_j(1) = 2 / (2 - 1)^2 = 2`. -/
def symmPrice : Fin 2 → ℝ := fun _ => 2

lemma symmRouting_sourceFeasible (i : Fin 2) : SourceFeasible symmMM1System i (symmRouting i) := by
  refine ⟨?_, fun _ => by norm_num [symmRouting], fun _ => by norm_num [symmRouting, symmMM1System]⟩
  simp [symmRouting, symmMM1System]

lemma symmRouting_aggLoad (j : Fin 2) : aggLoad symmRouting j = 1 := by
  simp [aggLoad, symmRouting]

lemma symmRouting_feasible : Feasible symmMM1System symmRouting :=
  ⟨symmRouting_sourceFeasible, fun j => by rw [symmRouting_aggLoad j]; norm_num [symmMM1System]⟩

lemma deriv_mm1Delay {μ r : ℝ} (hr : r < μ) : deriv (mm1Delay μ) r = 1 / (μ - r) ^ 2 := by
  have hne : μ - r ≠ 0 := by linarith
  have hsub : HasDerivAt (fun x => μ - x) (-1) r := by
    simpa using (hasDerivAt_const r μ).fun_sub (hasDerivAt_id r)
  have hinv : HasDerivAt (fun x => (μ - x)⁻¹) (-(-1) / (μ - r) ^ 2) r := hsub.fun_inv hne
  have hfun : (fun x => (μ - x)⁻¹) = mm1Delay μ := by funext x; simp [mm1Delay, one_div]
  rw [hfun, neg_neg] at hinv
  exact hinv.deriv

lemma symm_priceConsistent : PriceConsistent symmMM1System symmRouting symmPrice := by
  intro j
  unfold marginalServerCost symmPrice
  rw [symmRouting_aggLoad j]
  change (2 : ℝ) = mm1Delay 2 1 + 1 * deriv (mm1Delay 2) 1
  rw [deriv_mm1Delay (by norm_num : (1 : ℝ) < 2)]
  unfold mm1Delay
  norm_num

lemma symm_localKKT : LocalKKT symmMM1System symmRouting symmPrice := by
  intro i
  refine ⟨26 / 9, fun j => ⟨fun _ => ?_, fun h0 => by norm_num [symmRouting] at h0⟩⟩
  unfold marginalAccessCost symmPrice
  change mm1Delay 2 (1 / 2) + (1 / 2) * deriv (mm1Delay 2) (1 / 2) + 2 = 26 / 9
  rw [deriv_mm1Delay (by norm_num : (1 / 2 : ℝ) < 2)]
  unfold mm1Delay
  norm_num

lemma symm_bestResponse (i : Fin 2) : IsSourceBestResponse symmMM1System symmPrice i (symmRouting i) := by
  refine ⟨symmRouting_sourceFeasible i, fun yi hyi => ?_⟩
  rcases hyi with ⟨hsum, hy0, hy2⟩
  simp only [sourceObj, symmMM1System, symmPrice, symmRouting, mm1Delay, Fin.sum_univ_two] at hsum ⊢
  have h0_lt : yi 0 < 2 := hy2 0
  have h1_lt : yi 1 < 2 := hy2 1
  have h1_eq : yi 1 = 1 - yi 0 := by linarith
  rw [h1_eq]
  have hd1 : 0 < 2 - yi 0 := by linarith
  have hd2 : 0 < 2 - (1 - yi 0) := by linarith [hy0 0]
  have hdiff :
      (yi 0 * (1 / (2 - yi 0)) + 2 * yi 0 + ((1 - yi 0) * (1 / (2 - (1 - yi 0))) + 2 * (1 - yi 0))) -
      (1 / 2 * (1 / (2 - 1 / 2)) + 2 * (1 / 2) + (1 / 2 * (1 / (2 - 1 / 2)) + 2 * (1 / 2))) =
      2 / 3 * (2 * yi 0 - 1) ^ 2 / ((2 - yi 0) * (2 - (1 - yi 0))) := by
    have hne1 : 2 - yi 0 ≠ 0 := ne_of_gt hd1
    have hne2 : 2 - (1 - yi 0) ≠ 0 := ne_of_gt hd2
    field_simp
    ring
  have hrhs : 0 ≤ 2 / 3 * (2 * yi 0 - 1) ^ 2 / ((2 - yi 0) * (2 - (1 - yi 0))) := by positivity
  linarith

/-- Witness for `ConvexityStatement`. -/
theorem witness_convexity :
    (∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : CongestionSystem I J) (_ : I → J → ℝ), True) ∧
    (∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : CongestionSystem I J) (_ : I) (_ : J), True) ∧
    (∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : CongestionSystem I J) (_ : J), True) :=
  ⟨⟨Fin 2, Fin 2, inferInstance, inferInstance, symmMM1System, symmRouting, trivial⟩,
   ⟨Fin 2, Fin 2, inferInstance, inferInstance, symmMM1System, 0, 0, trivial⟩,
   ⟨Fin 2, Fin 2, inferInstance, inferInstance, symmMM1System, 0, trivial⟩⟩

/-- Witness for `ExistenceStatement`. -/
theorem witness_existence :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (sys : CongestionSystem I J) (x₀ : I → J → ℝ),
      Feasible sys x₀ :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, symmMM1System, symmRouting, symmRouting_feasible⟩

/-- Witness for `KKTConditionsStatement`. -/
theorem witness_kkt_conditions :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (sys : CongestionSystem I J) (x : I → J → ℝ),
      Feasible sys x :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, symmMM1System, symmRouting, symmRouting_feasible⟩

/-- Witness for `MM1BestResponseStatement`. -/
theorem witness_mm1_br :
    ∃ (J : Type) (_ : Fintype J) (lam_i : ℝ) (μ_i : J → ℝ) (_ : J → ℝ),
      Nonempty J ∧ 0 < lam_i ∧ (∀ j : J, 0 < μ_i j) ∧ lam_i < ∑ j : J, μ_i j :=
  ⟨Fin 2, inferInstance, 1, fun _ => 2, fun _ => 2, inferInstance, by norm_num,
   fun _ => by norm_num, by simp; norm_num⟩

/-- Stationary 2×2 M/M/1 trajectory witnessing `IsAlgTrajectory`. -/
lemma symm_algTrajectory :
    IsAlgTrajectory symmMM1System (1 / 2) (fun _ => 1 / 2) (fun _ => 1 / 2)
      symmRouting symmPrice (fun _ => symmRouting) (fun _ => symmPrice) (fun _ => symmRouting) := by
  refine ⟨rfl, rfl, fun _ => ⟨fun j => ?_, symm_bestResponse, ?_⟩⟩
  · have hp := symm_priceConsistent j
    rw [← hp]
    dsimp only [symmPrice]
    ring
  · funext i j
    unfold algNextRouting
    ring

/-- Witness for `AlgFeasibilityStatement`. -/
theorem witness_alg_feasibility :
    (∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty J)
      (sys : CongestionSystem I J) (δ_s : ℝ) (η γ : ℕ → ℝ) (x₀ : I → J → ℝ) (p₀ : J → ℝ)
      (x : ℕ → I → J → ℝ) (p : ℕ → J → ℝ) (x_br : ℕ → I → J → ℝ) (_ : ℕ) (_ : J),
      0 < δ_s ∧ (∀ t : ℕ, 0 < η t ∧ η t ≤ 1) ∧ (∀ t : ℕ, 0 < γ t ∧ γ t ≤ 1) ∧
        Feasible sys x₀ ∧ (∀ j : J, aggLoad x₀ j ≤ sys.serverCap j - δ_s) ∧
        IsAlgTrajectory sys δ_s η γ x₀ p₀ x p x_br) ∧
    (∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty J)
      (sys : CongestionSystem I J) (δ_s : ℝ) (η γ : ℕ → ℝ) (x₀ : I → J → ℝ) (p₀ : J → ℝ)
      (x : ℕ → I → J → ℝ) (p : ℕ → J → ℝ) (x_br : ℕ → I → J → ℝ) (t : ℕ) (j : J),
      0 < δ_s ∧ (∀ t : ℕ, 0 < η t ∧ η t ≤ 1) ∧ (∀ t : ℕ, 0 < γ t ∧ γ t ≤ 1) ∧
        Feasible sys x₀ ∧ (∀ j : J, aggLoad x₀ j ≤ sys.serverCap j - δ_s) ∧
        IsAlgTrajectory sys δ_s η γ x₀ p₀ x p x_br ∧
        aggLoad (x_br t) j - aggLoad (x t) j ≤ 0) :=
  ⟨⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, symmMM1System, 1 / 2,
    fun _ => 1 / 2, fun _ => 1 / 2, symmRouting, symmPrice,
    fun _ => symmRouting, fun _ => symmPrice, fun _ => symmRouting, 0, 0,
    by norm_num, fun _ => by norm_num, fun _ => by norm_num, symmRouting_feasible,
    fun j => by rw [symmRouting_aggLoad j]; norm_num [symmMM1System], symm_algTrajectory⟩,
   ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, symmMM1System, 1 / 2,
    fun _ => 1 / 2, fun _ => 1 / 2, symmRouting, symmPrice,
    fun _ => symmRouting, fun _ => symmPrice, fun _ => symmRouting, 0, 0,
    by norm_num, fun _ => by norm_num, fun _ => by norm_num, symmRouting_feasible,
    fun j => by rw [symmRouting_aggLoad j]; norm_num [symmMM1System], symm_algTrajectory,
    by simp⟩⟩

/-- Witness for `FixedPointOptStatement` (Proposition 1):
    explicit 2-source, 2-server symmetric M/M/1 fixed point satisfying both `FixedPointKKT`
    and `FixedPointBestResponse`. -/
theorem witness_fixed_point_opt :
    (∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (sys : CongestionSystem I J)
      (x : I → J → ℝ) (p : J → ℝ), FixedPointKKT sys x p) ∧
    (∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (sys : CongestionSystem I J)
      (x : I → J → ℝ) (p : J → ℝ), FixedPointBestResponse sys x p) :=
  ⟨⟨Fin 2, Fin 2, inferInstance, inferInstance, symmMM1System, symmRouting, symmPrice,
     symmRouting_feasible, symm_priceConsistent, symm_localKKT⟩,
   ⟨Fin 2, Fin 2, inferInstance, inferInstance, symmMM1System, symmRouting, symmPrice,
     symmRouting_feasible, symm_priceConsistent, symm_bestResponse⟩⟩

end CongestionPricing.Examples
