import Statements
import Routine

open Filter Topology
open scoped BigOperators

namespace CongestionPricing.Proofs

open CongestionPricing CongestionPricing.Statements CongestionPricing.Routine

/-- Auxiliary upper bound for a diverging scalar cost on `[0, μ)`. -/
private lemma exists_interior_bound
    {μ U : ℝ} {g : ℝ → ℝ} (hμ : 0 < μ)
    (hdiv : Tendsto g (nhdsWithin μ (Set.Iio μ)) atTop) :
    ∃ u : ℝ, 0 ≤ u ∧ u < μ ∧ ∀ r, 0 ≤ r → r < μ → g r ≤ U → r ≤ u := by
  have hmem : {r : ℝ | U + 1 ≤ g r} ∈ nhdsWithin μ (Set.Iio μ) :=
    hdiv.eventually (Filter.eventually_ge_atTop (U + 1))
  rw [Metric.mem_nhdsWithin_iff] at hmem
  rcases hmem with ⟨δ, hδ, hsub⟩
  refine ⟨max 0 (μ - δ / 2), le_max_left _ _, max_lt hμ (by linarith), fun r _ hr_lt hgr => ?_⟩
  by_contra hgt
  push Not at hgt
  have hr_gt : μ - δ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hgt
  have hdist : dist r μ < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hge : U + 1 ≤ g r := hsub ⟨hdist, hr_lt⟩
  linarith

/-- Existence of a `SourceFeasible` best-response minimizer for source `i` under any price
    vector `p` whenever source `i`'s feasibility domain is nonempty. -/
lemma exists_sourceBestResponse {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (p : J → ℝ) (i : I)
    (hfeas : ∃ xi₀ : J → ℝ, SourceFeasible sys i xi₀) :
    ∃ xi_star : J → ℝ, IsSourceBestResponse sys p i xi_star := by
  rcases hfeas with ⟨xi₀, hxi₀⟩
  have hB : ∀ j : J, ∃ B : ℝ, ∀ r ∈ Set.Ico 0 (sys.accessCap i j),
      B ≤ r * sys.accessDelay i j r + p j * r := by
    intro j
    rcases mul_bddBelow_on_Ico (sys.accessDelay_valid i j).cap_pos
        (sys.accessDelay_valid i j).strictMonoOn with ⟨Ba, hBa⟩
    refine ⟨Ba + min 0 (p j * sys.accessCap i j), fun r hr => ?_⟩
    have h1 := hBa r hr
    have h2 : min 0 (p j * sys.accessCap i j) ≤ p j * r := by
      by_cases hp : 0 ≤ p j
      · exact le_trans (min_le_left _ _) (mul_nonneg hp hr.1)
      · push Not at hp
        exact le_trans (min_le_right _ _) (by nlinarith [hr.2])
    linarith
  choose B hB_le using hB
  let M : ℝ := sourceObj sys p i xi₀
  let Btot : ℝ := ∑ j : J, B j
  have hu_ex : ∀ j : J, ∃ u : ℝ, 0 ≤ u ∧ u < sys.accessCap i j ∧
      ∀ r, 0 ≤ r → r < sys.accessCap i j →
        r * sys.accessDelay i j r + p j * r ≤ M - Btot + B j → r ≤ u := by
    intro j
    have hdiv_g : Tendsto (fun r => r * sys.accessDelay i j r)
        (nhdsWithin (sys.accessCap i j) (Set.Iio (sys.accessCap i j))) atTop :=
      mul_tendsto_atTop_of_tendsto_atTop (sys.accessDelay_valid i j).cap_pos
        (sys.accessDelay_valid i j).tendsto_atTop
    have hlin : Tendsto (fun r => p j * r)
        (nhdsWithin (sys.accessCap i j) (Set.Iio (sys.accessCap i j)))
        (nhds (p j * sys.accessCap i j)) :=
      (continuous_const.mul continuous_id).continuousWithinAt
    have hdiv : Tendsto (fun r => r * sys.accessDelay i j r + p j * r)
        (nhdsWithin (sys.accessCap i j) (Set.Iio (sys.accessCap i j))) atTop :=
      Filter.Tendsto.atTop_add hdiv_g hlin
    exact exists_interior_bound (sys.accessDelay_valid i j).cap_pos hdiv
  choose u hu0 hu_lt hu_imp using hu_ex
  let S : Set (J → ℝ) :=
    {yi | (∑ j : J, yi j = sys.srcRate i) ∧ ∀ j : J, 0 ≤ yi j ∧ yi j ≤ u j}
  have hsublevel : ∀ yi, SourceFeasible sys i yi → sourceObj sys p i yi ≤ M → yi ∈ S := by
    intro yi hyi hle
    have hall : ∀ j, B j ≤ yi j * sys.accessDelay i j (yi j) + p j * yi j :=
      fun j => hB_le j (yi j) ⟨hyi.2.1 j, hyi.2.2 j⟩
    refine ⟨hyi.1, fun j => ⟨hyi.2.1 j, ?_⟩⟩
    apply hu_imp j (yi j) (hyi.2.1 j) (hyi.2.2 j)
    have hterm :
        (yi j * sys.accessDelay i j (yi j) + p j * yi j) - B j ≤
        sourceObj sys p i yi - Btot := by
      unfold sourceObj
      dsimp only [Btot]
      rw [← Finset.sum_sub_distrib]
      exact Finset.single_le_sum (fun j' _ => sub_nonneg.2 (hall j')) (Finset.mem_univ j)
    linarith
  have hS_feas : ∀ yi ∈ S, SourceFeasible sys i yi :=
    fun yi hyi => ⟨hyi.1, fun j => (hyi.2 j).1, fun j => lt_of_le_of_lt (hyi.2 j).2 (hu_lt j)⟩
  let box : Set (J → ℝ) := Set.univ.pi fun j => Set.Icc 0 (u j)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun j => isCompact_Icc
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {yi : J → ℝ | ∑ j : J, yi j = sys.srcRate i} :=
      isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
    have h2 : IsClosed {yi : J → ℝ | ∀ j : J, 0 ≤ yi j ∧ yi j ≤ u j} := by
      have heq : {yi : J → ℝ | ∀ j : J, 0 ≤ yi j ∧ yi j ≤ u j} =
          ⋂ j : J, {yi : J → ℝ | 0 ≤ yi j ∧ yi j ≤ u j} := by ext yi; simp
      rw [heq]
      exact isClosed_iInter fun j =>
        (isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (continuous_apply j) continuous_const)
    exact h1.inter h2
  have hS_compact : IsCompact S := hbox_compact.of_isClosed_subset hS_closed (fun yi hyi j _ => hyi.2 j)
  have hcont : ContinuousOn (sourceObj sys p i) S := by
    unfold sourceObj
    refine continuousOn_finsetSum _ fun j _ => ContinuousOn.add ?_ ?_
    · have hc : ContinuousOn (fun yi : J → ℝ => yi j) S := (continuous_apply j).continuousOn
      have hm : Set.MapsTo (fun yi : J → ℝ => yi j) S (Set.Iio (sys.accessCap i j)) :=
        fun yi hyi => lt_of_le_of_lt (hyi.2 j).2 (hu_lt j)
      exact hc.mul ((sys.accessDelay_valid i j).continuousOn.comp hc hm)
    · exact continuousOn_const.mul (continuous_apply j).continuousOn
  have hxi₀S : xi₀ ∈ S := hsublevel xi₀ hxi₀ le_rfl
  rcases hS_compact.exists_isMinOn ⟨xi₀, hxi₀S⟩ hcont with ⟨xi_star, hxi_starS, hmin⟩
  refine ⟨xi_star, hS_feas xi_star hxi_starS, fun yi hyi => ?_⟩
  by_cases hle : sourceObj sys p i yi ≤ M
  · exact hmin (hsublevel yi hyi hle)
  · push Not at hle
    exact le_trans (hmin hxi₀S) (le_of_lt hle)

/-- One-step feasibility and margin preservation for Steps 3–4 of Algorithm 1. -/
lemma alg_one_step_feasible {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (sys : CongestionSystem I J) (δ_s η : ℝ) (x x_br : I → J → ℝ)
    (hδ : 0 < δ_s) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hx : Feasible sys x)
    (hmargin : ∀ j : J, aggLoad x j ≤ sys.serverCap j - δ_s)
    (hbr : ∀ i : I, SourceFeasible sys i (x_br i)) :
    let s := algCommonStep sys.serverCap δ_s η x x_br
    let x_next := algNextRouting η s x x_br
    0 ≤ s ∧ s ≤ 1 ∧ Feasible sys x_next ∧
      (∀ j : J, aggLoad x_next j ≤ sys.serverCap j - δ_s) ∧
      (∀ j : J, aggLoad x_br j - aggLoad x j ≤ 0 → aggLoad x_next j ≤ aggLoad x j) := by
  dsimp only
  set s := algCommonStep sys.serverCap δ_s η x x_br
  have hsj_nonneg : ∀ j : J,
      0 ≤ algServerStepBound (sys.serverCap j) δ_s (aggLoad x j) η
        (aggLoad x_br j - aggLoad x j) := by
    intro j
    unfold algServerStepBound
    split_ifs with hΔ
    · norm_num
    · push Not at hΔ
      refine le_min (by norm_num) ?_
      exact div_nonneg (by linarith [hmargin j]) (mul_nonneg (le_of_lt hη0) (le_of_lt hΔ))
  have hsj_le_one : ∀ j : J,
      algServerStepBound (sys.serverCap j) δ_s (aggLoad x j) η
        (aggLoad x_br j - aggLoad x j) ≤ 1 := by
    intro j
    unfold algServerStepBound
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hs0 : 0 ≤ s := Finset.le_inf' Finset.univ_nonempty _ fun j _ => hsj_nonneg j
  have hs1 : s ≤ 1 := by
    obtain ⟨j₀⟩ := ‹Nonempty J›
    exact le_trans (Finset.inf'_le _ (Finset.mem_univ j₀)) (hsj_le_one j₀)
  have hηs0 : 0 ≤ η * s := mul_nonneg (le_of_lt hη0) hs0
  have hηs1 : η * s ≤ 1 := by nlinarith
  have h1m : 0 ≤ 1 - η * s := by linarith
  have hnext_agg : ∀ j : J,
      aggLoad (algNextRouting η s x x_br) j =
        aggLoad x j + (η * s) * (aggLoad x_br j - aggLoad x j) := by
    intro j
    unfold aggLoad algNextRouting
    have hrew : ∀ i : I,
        (1 - η * s) * x i j + η * s * x_br i j = x i j + η * s * (x_br i j - x i j) := by
      intro i; ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hnoninc : ∀ j : J, aggLoad x_br j - aggLoad x j ≤ 0 →
      aggLoad (algNextRouting η s x x_br) j ≤ aggLoad x j := by
    intro j hΔ
    rw [hnext_agg j]
    have : η * s * (aggLoad x_br j - aggLoad x j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hηs0 hΔ
    linarith
  have hnext_margin : ∀ j : J,
      aggLoad (algNextRouting η s x x_br) j ≤ sys.serverCap j - δ_s := by
    intro j
    set Δj := aggLoad x_br j - aggLoad x j
    by_cases hΔ : Δj ≤ 0
    · exact le_trans (hnoninc j hΔ) (hmargin j)
    · push Not at hΔ
      rw [hnext_agg j]
      have hs_le : s ≤ (sys.serverCap j - δ_s - aggLoad x j) / (η * Δj) := by
        have hinf : s ≤ algServerStepBound (sys.serverCap j) δ_s (aggLoad x j) η Δj :=
          Finset.inf'_le _ (Finset.mem_univ j)
        unfold algServerStepBound at hinf
        rw [if_neg (not_le.2 hΔ)] at hinf
        exact le_trans hinf (min_le_right _ _)
      have hpos : 0 < η * Δj := mul_pos hη0 hΔ
      have hmul : s * (η * Δj) ≤ sys.serverCap j - δ_s - aggLoad x j :=
        (le_div_iff₀ hpos).1 hs_le
      linarith
  refine ⟨hs0, hs1, ⟨fun i => ?_, fun j => by linarith [hnext_margin j]⟩, hnext_margin, hnoninc⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold algNextRouting
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hx.1 i).1, (hbr i).1]
    ring
  · intro j
    unfold algNextRouting
    exact add_nonneg (mul_nonneg h1m ((hx.1 i).2.1 j)) (mul_nonneg hηs0 ((hbr i).2.1 j))
  · intro j
    unfold algNextRouting
    have hlt1 : x i j < sys.accessCap i j := (hx.1 i).2.2 j
    have hlt2 : x_br i j < sys.accessCap i j := (hbr i).2.2 j
    have hmax : max (x i j) (x_br i j) < sys.accessCap i j := max_lt hlt1 hlt2
    nlinarith [le_max_left (x i j) (x_br i j), le_max_right (x i j) (x_br i j)]

/-- Section IV-F (`claim:alg_feasibility`):
    Existence of a coupled Algorithm 1 trajectory and all-`t` inductive feasibility
    and margin preservation across every iteration `t : ℕ`. -/
theorem alg_feasibility_proved : AlgFeasibilityStatement := by
  intro I J _ _ _ sys δ_s η γ x₀ p₀ hδ hη hγ hx₀ hmargin₀
  -- Choose a best-response map for any price vector `p` using `hx₀` to witness source feasibility.
  have hbr_all : ∀ (p : J → ℝ) (i : I), ∃ xi : J → ℝ, IsSourceBestResponse sys p i xi :=
    fun p i => exists_sourceBestResponse sys p i ⟨x₀ i, hx₀.1 i⟩
  choose brOf hbrOf using hbr_all
  -- Define coupled `(x, p)` recursively by Steps 1–4.
  let step : ℕ → (I → J → ℝ) × (J → ℝ) → (I → J → ℝ) × (J → ℝ) := fun t st =>
    let p_next : J → ℝ := fun j =>
      (1 - γ t) * st.2 j + γ t * marginalServerCost sys j (aggLoad st.1 j)
    let x_br_t : I → J → ℝ := fun i => brOf p_next i
    let s_t : ℝ := algCommonStep sys.serverCap δ_s (η t) st.1 x_br_t
    (algNextRouting (η t) s_t st.1 x_br_t, p_next)
  let traj : ℕ → (I → J → ℝ) × (J → ℝ) := Nat.rec (x₀, p₀) step
  let x_seq : ℕ → I → J → ℝ := fun t => (traj t).1
  let p_seq : ℕ → J → ℝ := fun t => (traj t).2
  let x_br_seq : ℕ → I → J → ℝ := fun t i => brOf (p_seq (t + 1)) i
  refine ⟨⟨x_seq, p_seq, x_br_seq, rfl, rfl, fun t => ?_⟩, ?_⟩
  · refine ⟨fun j => rfl, fun i => hbrOf (p_seq (t + 1)) i, rfl⟩
  · intro x p x_br ⟨hx_init, _, hstep⟩
    have hinv : ∀ t : ℕ, Feasible sys (x t) ∧ ∀ j : J, aggLoad (x t) j ≤ sys.serverCap j - δ_s := by
      intro t
      induction t with
      | zero =>
        rw [hx_init]
        exact ⟨hx₀, hmargin₀⟩
      | succ k ih =>
        rcases hstep k with ⟨_, hbr_k, hx_next⟩
        have hone := alg_one_step_feasible sys δ_s (η k) (x k) (x_br k)
          hδ (hη k).1 (hη k).2 ih.1 ih.2 (fun i => (hbr_k i).1)
        rw [hx_next]
        exact ⟨hone.2.2.1, hone.2.2.2.1⟩
    intro t
    rcases hstep t with ⟨_, hbr_t, hx_next⟩
    have hone := alg_one_step_feasible sys δ_s (η t) (x t) (x_br t)
      hδ (hη t).1 (hη t).2 (hinv t).1 (hinv t).2 (fun i => (hbr_t i).1)
    refine ⟨hone.1, hone.2.1, (hinv t).1, (hinv t).2, fun j hΔ => ?_⟩
    rw [hx_next]
    exact hone.2.2.2.2 j hΔ

end CongestionPricing.Proofs
