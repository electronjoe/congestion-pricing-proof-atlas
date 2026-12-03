import Prelude

open Filter Topology

namespace CongestionPricing.Routine

/-- If `D` is strictly increasing and convex on `(-∞, μ)` with `0 < μ`, then
    `g(x) = x * D(x)` is convex on `[0, μ)`. -/
theorem convexOn_mul_self_of_strictMono_convex
    {μ : ℝ} {D : ℝ → ℝ}
    (hmono : StrictMonoOn D (Set.Iio μ))
    (hconv : ConvexOn ℝ (Set.Iio μ) D) :
    ConvexOn ℝ (Set.Ico 0 μ) (fun x => x * D x) := by
  refine ⟨convex_Ico 0 μ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx_iio : x ∈ Set.Iio μ := hx.2
  have hy_iio : y ∈ Set.Iio μ := hy.2
  have hxy_nonneg : 0 ≤ a * x + b * y := by nlinarith [hx.1, hy.1]
  have hD : D (a * x + b * y) ≤ a * D x + b * D y := by
    simpa [smul_eq_mul] using hconv.2 hx_iio hy_iio ha hb hab
  have h1 : (a * x + b * y) * D (a * x + b * y) ≤ (a * x + b * y) * (a * D x + b * D y) :=
    mul_le_mul_of_nonneg_left hD hxy_nonneg
  have hmono_prod : 0 ≤ (y - x) * (D y - D x) := by
    rcases lt_trichotomy x y with hlt | heq | hgt
    · have hDlt := hmono hx_iio hy_iio hlt
      nlinarith
    · subst heq; simp
    · have hDgt := hmono hy_iio hx_iio hgt
      nlinarith
  have hid :
      (a * x + b * y) * (a * D x + b * D y) - (a * (x * D x) + b * (y * D y)) =
        -(a * b * ((y - x) * (D y - D x))) := by
    have ha' : a = 1 - b := by linarith
    subst ha'
    ring
  have h2 : (a * x + b * y) * (a * D x + b * D y) ≤ a * (x * D x) + b * (y * D y) := by
    have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
    have hprod_nonneg : 0 ≤ a * b * ((y - x) * (D y - D x)) := mul_nonneg hab_nonneg hmono_prod
    linarith
  simpa [smul_eq_mul] using le_trans h1 h2

/-- Derivative of `r ↦ r * D(r)` on the open domain `Set.Iio μ`. -/
theorem hasDerivAt_mul_self
    {μ : ℝ} {D : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ D (Set.Iio μ))
    {x : ℝ} (hx : x < μ) :
    HasDerivAt (fun r => r * D r) (D x + x * deriv D x) x := by
  have hD : HasDerivAt D (deriv D x) x :=
    (hdiff.differentiableAt (isOpen_Iio.mem_nhds hx)).hasDerivAt
  have h := (hasDerivAt_id x).fun_mul hD
  simpa [one_mul] using h

/-- First-order convexity inequality: for a convex function `g` on a convex set `s`,
    if `g` has derivative `g'` at `x ∈ s` and `y ∈ s`, then `g' * (y - x) ≤ g y - g x`. -/
theorem convexOn_first_order
    {s : Set ℝ} {g : ℝ → ℝ} {x y g' : ℝ}
    (hconv : ConvexOn ℝ s g) (hx : x ∈ s) (hy : y ∈ s)
    (hderiv : HasDerivAt g g' x) :
    g' * (y - x) ≤ g y - g x := by
  let φ : ℝ → ℝ := fun t => g (x + t * (y - x))
  have hφ_deriv : HasDerivAt φ (g' * (y - x)) 0 := by
    have hinner : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (y - x))
      simpa using h1
    have hderiv0 : HasDerivAt g g' (x + (0 : ℝ) * (y - x)) := by simpa using hderiv
    exact hderiv0.comp (0 : ℝ) hinner
  have hslope : Tendsto (fun t : ℝ => (φ t - φ 0) / t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (g' * (y - x))) := by
    have h := hφ_deriv.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (φ t - φ 0) / t ≤ g y - g x := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hmem] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have hpt : (1 - t) * x + t * y = x + t * (y - x) := by ring
    have hcv := hconv.2 hx hy ht1 (le_of_lt ht0) (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul] at hcv
    rw [hpt] at hcv
    have hdiff : φ t - φ 0 ≤ t * (g y - g x) := by
      simp only [φ, zero_mul, add_zero]
      linarith
    exact (div_le_iff₀ ht0).2 (by linarith)
  exact le_of_tendsto hslope hle

/-- If `h` has derivative `d` at `0` and `0` is a right-side local minimum (`h 0 ≤ h ε`
    for `ε ∈ (0, δ)`), then `0 ≤ d`. -/
theorem nonneg_deriv_of_local_min_right
    {h : ℝ → ℝ} {d δ : ℝ} (hδ : 0 < δ)
    (hderiv : HasDerivAt h d 0)
    (hmin : ∀ ε, 0 < ε → ε < δ → h 0 ≤ h ε) :
    0 ≤ d := by
  have hslope : Tendsto (fun t : ℝ => (h t - h 0) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
    have h' := hderiv.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h'
  have hge : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) ≤ (h t - h 0) / t := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact div_nonneg (sub_nonneg.2 (hmin t ht.1 ht.2)) (le_of_lt ht.1)
  exact ge_of_tendsto hslope hge

/-- For `0 < μ` and `D(x) → +∞` as `x ↑ μ`, the flow-weighted cost `x * D(x)` also
    diverges to `+∞` as `x ↑ μ`. -/
theorem mul_tendsto_atTop_of_tendsto_atTop
    {μ : ℝ} {D : ℝ → ℝ} (hμ : 0 < μ)
    (hdiv : Tendsto D (nhdsWithin μ (Set.Iio μ)) atTop) :
    Tendsto (fun x => x * D x) (nhdsWithin μ (Set.Iio μ)) atTop := by
  have hid : Tendsto (fun x : ℝ => x) (nhdsWithin μ (Set.Iio μ)) (nhds μ) :=
    continuous_id.continuousWithinAt
  exact Filter.Tendsto.pos_mul_atTop hμ hid hdiv

/-- For a strictly increasing function `D` on `(-∞, μ)` with `0 < μ`, `x * D(x)` is
    uniformly bounded below on `[0, μ)`. -/
theorem mul_bddBelow_on_Ico
    {μ : ℝ} {D : ℝ → ℝ} (hμ : 0 < μ)
    (hmono : StrictMonoOn D (Set.Iio μ)) :
    ∃ B : ℝ, ∀ x ∈ Set.Ico 0 μ, B ≤ x * D x := by
  refine ⟨min 0 (μ * D 0), ?_⟩
  intro x hx
  have hD0 : D 0 ≤ D x := by
    rcases eq_or_lt_of_le hx.1 with rfl | hpos
    · exact le_rfl
    · exact le_of_lt (hmono (Set.mem_Iio.2 hμ) hx.2 hpos)
  have hxD : x * D 0 ≤ x * D x := mul_le_mul_of_nonneg_left hD0 hx.1
  by_cases hsign : 0 ≤ D 0
  · have : 0 ≤ x * D 0 := mul_nonneg hx.1 hsign
    exact le_trans (min_le_left _ _) (le_trans this hxD)
  · push Not at hsign
    have : μ * D 0 ≤ x * D 0 := by nlinarith [hx.2]
    exact le_trans (min_le_right _ _) (le_trans this hxD)

/-- Derivative of M/M/1 delay `x ↦ 1 / (μ - x)` at `r < μ`. -/
theorem mm1_hasDerivAt {μ r : ℝ} (hr : r < μ) :
    HasDerivAt (fun x => 1 / (μ - x)) (1 / (μ - r) ^ 2) r := by
  have hne : μ - r ≠ 0 := by linarith
  have hsub : HasDerivAt (fun x => μ - x) (-1) r := by
    simpa using (hasDerivAt_const r μ).fun_sub (hasDerivAt_id r)
  have hinv : HasDerivAt (fun x => (μ - x)⁻¹) (-(-1) / (μ - r) ^ 2) r := hsub.fun_inv hne
  have hfun : (fun x => (μ - x)⁻¹) = (fun x => 1 / (μ - x)) := by
    funext x; simp [one_div]
  rw [hfun, neg_neg] at hinv
  exact hinv

/-- Marginal M/M/1 cost identity: `1/(μ-r) + r * (1/(μ-r)^2) = μ/(μ-r)^2`. -/
theorem mm1_marginal_eq {μ r : ℝ} (hr : r < μ) :
    1 / (μ - r) + r * (1 / (μ - r) ^ 2) = μ / (μ - r) ^ 2 := by
  have hne : μ - r ≠ 0 := by linarith
  field_simp
  ring

/-- Derivative of M/M/1 flow-weighted cost `x ↦ x * (1 / (μ - x))` at `r < μ`. -/
theorem mm1_cost_hasDerivAt {μ r : ℝ} (hr : r < μ) :
    HasDerivAt (fun x => x * (1 / (μ - x))) (μ / (μ - r) ^ 2) r := by
  have h := (hasDerivAt_id r).fun_mul (mm1_hasDerivAt hr)
  rw [one_mul, id, mm1_marginal_eq hr] at h
  exact h

/-- M/M/1 delay `x ↦ 1 / (μ - x)` is strictly increasing on `(-∞, μ)`. -/
theorem mm1_strictMonoOn (μ : ℝ) : StrictMonoOn (fun x => 1 / (μ - x)) (Set.Iio μ) := by
  intro x hx y hy hxy
  have hx' : 0 < μ - x := by linarith [Set.mem_Iio.1 hx]
  have hy' : 0 < μ - y := by linarith [Set.mem_Iio.1 hy]
  exact one_div_lt_one_div_of_lt hy' (by linarith)

/-- M/M/1 delay `x ↦ 1 / (μ - x)` is convex on `(-∞, μ)`. -/
theorem mm1_convexOn (μ : ℝ) : ConvexOn ℝ (Set.Iio μ) (fun x => 1 / (μ - x)) := by
  refine ⟨convex_Iio μ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 < μ - x := by linarith [Set.mem_Iio.1 hx]
  have hy' : 0 < μ - y := by linarith [Set.mem_Iio.1 hy]
  have ha' : a = 1 - b := by linarith
  have hm : μ - (a * x + b * y) = a * (μ - x) + b * (μ - y) := by
    rw [ha']; ring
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
    field_simp
    rw [ha']
    ring
  have hrhs : 0 ≤ a * b * ((μ - x) - (μ - y)) ^ 2 / ((μ - x) * (μ - y)) := by
    positivity
  linarith

/-- M/M/1 flow-weighted cost `x ↦ x * (1 / (μ - x))` is convex on `[0, μ)`. -/
theorem mm1_cost_convexOn (μ : ℝ) :
    ConvexOn ℝ (Set.Ico 0 μ) (fun x => x * (1 / (μ - x))) :=
  convexOn_mul_self_of_strictMono_convex (mm1_strictMonoOn μ) (mm1_convexOn μ)

end CongestionPricing.Routine
